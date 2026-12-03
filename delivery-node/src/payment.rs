//! The payment's ciphertext `C`: the wallet's envelope under the suites draft's ERC-5564
//! profile, `suite_id || kem_ct || view_tag || sealed_note`, the bytes the payment would
//! otherwise have announced as `ephemeralPubKey || metadata`. The delivery draft treats `C` as
//! opaque; this module is the payment protocol's side of Section 6, step 5: the receiver
//! derives the stealth address from `C` and runs the wallet's scan on it.

use crate::scheme::aead_open;
use k256::ProjectivePoint;
use pqsap_wallet::spend::{address_of, note_key, one_time_address, tweak_base, tweak_from_base, Address, TAG_LABEL};
use pqsap_wallet::suite::{spend_pub, Envelope};
use pqsap_wallet::suites::{by_id, SUITES};
use pqsap_wallet::wallet::{Payment, SuiteKeys, Wallet};

/// `C` split back into the announcement's two fields, if its first byte names a known suite
/// and it is long enough for that suite's ciphertext and a view tag.
pub fn fields(c: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    let s = by_id(*c.first()?)?;
    let cut = 1 + s.ct_len();
    (c.len() > cut).then(|| (c[..cut].to_vec(), c[cut..].to_vec()))
}

/// Every one-time address `C` could pay for a holder of `keys` with spending keys `spends`:
/// one decapsulation per viewing key of `C`'s suite, then one address per spending scheme.
fn candidates(keys: &[SuiteKeys], spends: &[(u8, ProjectivePoint)], env: &Envelope) -> Vec<([u8; 32], u8, ProjectivePoint)> {
    let Some(s) = by_id(env.suite) else { return vec![] };
    let mut out = vec![];
    for k in keys.iter().filter(|k| k.id == env.suite) {
        let Some(ss) = s.decaps_only(&k.sk, &env.ct) else { continue };
        let Some(tweak) = tweak_from_base(&tweak_base(&ss)) else { continue };
        for (id, p) in spends {
            out.push((ss, *id, *p + ProjectivePoint::GENERATOR * tweak));
        }
    }
    out
}

/// Section 6, step 5, for a stealth-address payment: the receiver derives the stealth address
/// from `C` and scans it as an announcement with that address; the wallet's scan checks the
/// view tag, the address and the recipient's key, and opens the note.
pub fn process(wallet: &Wallet, c: &[u8]) -> Option<Payment> {
    let r = wallet.receiver.as_ref()?;
    let (eph, meta) = fields(c)?;
    let env = Envelope::from_announcement(SUITES, &eph, &meta)?;
    let spends: Vec<(u8, ProjectivePoint)> = r.spends.iter().map(|(id, sk)| (*id, spend_pub(sk))).collect();
    candidates(&r.keys, &spends, &env)
        .into_iter()
        .filter_map(|(_, id, p)| one_time_address(id, &p))
        .find_map(|a| wallet.scan(&a, &eph, &meta))
}

/// What an adversary holding the receiver's viewing keys (after a break) reads from `C`, with
/// the spending public keys from the registry: the address paid and the note.
#[derive(Clone, Debug, PartialEq)]
pub struct Read {
    pub stealth: Address,
    pub note: Option<Vec<u8>>,
}

pub fn read_with_view_keys(keys: &[SuiteKeys], spends: &[(u8, ProjectivePoint)], c: &[u8]) -> Option<Read> {
    let (eph, meta) = fields(c)?;
    let env = Envelope::from_announcement(SUITES, &eph, &meta)?;
    candidates(keys, spends, &env).into_iter().find_map(|(ss, id, p)| {
        if pqsap_wallet::kem::digest(&[TAG_LABEL, &ss].concat())[0] != env.tag {
            return None;
        }
        let stealth = one_time_address(id, &p)?;
        let note = aead_open(&note_key(&ss), &env.sealed, &env.ad(&address_of(&p)));
        Some(Read { stealth, note })
    })
}
