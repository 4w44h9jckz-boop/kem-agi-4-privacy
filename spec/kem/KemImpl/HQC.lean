import KemImpl.HQC.Code

/-!
# HQC-KEM in the constant-time language

Key generation, encapsulation and decapsulation for each parameter set, built from
`KemImpl.HQC.Basic`, `KemImpl.HQC.Code` and `KemImpl.Keccak`.

Inputs and outputs are byte arrays, one byte per cell:
* `keygen`: `seed` (the 32 random bytes of `seed_KEM`) → `pk`, `sk`;
* `encaps`: `pk`, `m` (`k/8` random bytes), `salt` (16 random bytes) → `ct`, `ss`;
* `decaps`: `sk`, `ct` → `ss`.

All SHAKE256 and SHA-3 calls share the Keccak prefix `k_` (they run one after another).

## Constant time

The policies make public only loop counters and the declassified flag `dn`: the keys, the
ciphertext, the message and every intermediate value are secret. Encapsulation passes `check`
with no `declassify`, so `ConstantTime` holds. Key generation and decapsulation draw `y` (and in
key generation `x`) with `SampleFixedWeightVect$`, rejection sampling on secret XOF output. The
programs process candidates in batches of 136 without branching on them and declassify one bit
per batch, `dn`: whether the supports are full. With `ω ≤ 131` one batch suffices for `y` unless
more than 5 of 136 candidates are rejected; key generation needs two batches for HQC-3 and HQC-5.
Publishing `dn` is harmless: rejections (a candidate above `⌊2^24/n⌋·n`, or a repeat, which at
step `i` happens with probability `i/n` whatever the earlier positions) are independent of the
positions accepted, so the number of batches is independent of `x` and `y` when the XOF output is
uniform. The statement is `ct_sound`: equal traces up to the first `dn` that differs.

No program multiplies secret values (the samplers multiply by shifts and additions), so all of
them also pass `check` under `LeakModel.mulVar`. The theorems are in `KemImpl.HQC.Theorems`.
-/

namespace KemImpl.HQC
open CT
open KemSpec.HQC (Params)

/-- Absorb `seed ‖ dom` (32 bytes of `src` at `off`, then one byte) into the SHAKE256 state
`k_S`. -/
def xofInit (src : Arr) (off : Nat) (dom : Nat) : Stmt := block [
  copy "hin" 0 src off 32,
  st "hin" 32 (nat dom),
  KemImpl.Keccak.absorb "k_" "k_S" 136 0x1F "hin" 0 33]

/-- `HQC-PKE.Encrypt`: the key `ek` from `ekA` at offset 0, `m` in `msgA`, `θ` in `thA` at
`thOff`. Leaves `u` in words `uw` and `v` in words `vw`. -/
def encrypt (P : Params) (ekA msgA thA : Arr) (thOff : Nat) : Stmt :=
  let Wv := P.n1n2 / 64
  let w := P.omegaR
  block [
    -- h from seed_ek; s from the key (bits from n up dropped)
    xofInit ekA 0 1,
    KemImpl.Keccak.squeeze "k_" "k_S" 136 "hb" 0 P.nBytes,
    bytesToWords "hw" "hb" 0 P.nBytes,
    maskTop P.n "hw",
    bytesToWords "sw" ekA 32 P.nBytes,
    maskTop P.n "sw",
    -- r2, e, r1 from XOF(θ)
    copy "hin" 0 thA thOff 32,
    st "hin" 32 1,
    KemImpl.Keccak.sponge "k_" 136 0x1F "hin" 0 33 "tb" 0 (12 * w),
    sampleFixedWeight P.n w "tb" 0 "r2",
    sampleFixedWeight P.n w "tb" (4 * w) "re",
    sampleFixedWeight P.n w "tb" (8 * w) "r1",
    -- u = r1 + h · r2
    mulSparse P.n w "r2" "hw" "uw",
    xorSupport P.n w "r1" "uw",
    -- v = C.Encode(m) + Truncate(s · r2 + e)
    mulSparse P.n w "r2" "sw" "tw",
    xorSupport P.n w "re" "tw",
    codeEncode P msgA "vw",
    forR "wi" 0 (nat Wv) (block [
      ld "wx" "vw" (v "wi"),
      ld "wy" "tw" (v "wi"),
      st "vw" (v "wi") (v "wx" ^^^ v "wy")])]

/-- `ct := u ‖ v ‖ salt` from the words `uw`, `vw` and `salt` in `saltA` at `saltOff`. -/
def ctOut (P : Params) (ctA : Arr) (saltA : Arr) (saltOff : Nat) : Stmt := block [
  wordsToBytes ctA 0 "uw" P.nBytes,
  wordsToBytes ctA P.nBytes "vw" P.n1n2Bytes,
  copy ctA (P.nBytes + P.n1n2Bytes) saltA saltOff 16]

/-- `HQC-KEM.Keygen` from `seed_KEM` in `seed`. -/
def keygen (P : Params) : Stmt :=
  let pk := P.pkBytes
  block [
    -- seed_PKE ‖ σ from XOF(seed_KEM)
    xofInit "seed" 0 1,
    KemImpl.Keccak.squeeze "k_" "k_S" 136 "xo" 0 (32 + P.kBytes),
    -- (seed_dk, seed_ek) = I(seed_PKE)
    copy "hin" 0 "xo" 0 32,
    st "hin" 32 2,
    KemImpl.Keccak.sha3_512 "k_" "hin" 0 33 "sd" 0,
    -- y, x from XOF(seed_dk)
    xofInit "sd" 0 1,
    sampleFixedWeightRej P.n P.omega [("sy", "ny"), ("sx", "nx")],
    -- h from XOF(seed_ek); s = x + h · y
    xofInit "sd" 32 1,
    KemImpl.Keccak.squeeze "k_" "k_S" 136 "hb" 0 P.nBytes,
    bytesToWords "hw" "hb" 0 P.nBytes,
    maskTop P.n "hw",
    mulSparse P.n P.omega "sy" "hw" "sw",
    xorSupport P.n P.omega "sx" "sw",
    -- ek = seed_ek ‖ s;  dk = ek ‖ seed_dk ‖ σ ‖ seed_KEM
    copy "pk" 0 "sd" 32 32,
    wordsToBytes "pk" 32 "sw" P.nBytes,
    copy "sk" 0 "pk" 0 pk,
    copy "sk" pk "sd" 0 32,
    copy "sk" (pk + 32) "xo" 32 P.kBytes,
    copy "sk" (pk + 32 + P.kBytes) "seed" 0 32]

/-- `HQC-KEM.Encaps` with `m` in `m` and `salt` in `salt`. -/
def encaps (P : Params) : Stmt :=
  let K := P.kBytes
  block [
    -- H(ek)
    copy "hin" 0 "pk" 0 P.pkBytes,
    st "hin" (nat P.pkBytes) 1,
    KemImpl.Keccak.sha3_256 "k_" "hin" 0 (P.pkBytes + 1) "hek" 0,
    -- (K, θ) = G(H(ek) ‖ m ‖ salt)
    copy "hin" 0 "hek" 0 32,
    copy "hin" 32 "m" 0 K,
    copy "hin" (32 + K) "salt" 0 16,
    st "hin" (nat (48 + K)) 0,
    KemImpl.Keccak.sha3_512 "k_" "hin" 0 (49 + K) "kt" 0,
    encrypt P "pk" "m" "kt" 32,
    ctOut P "ct" "salt" 0,
    copy "ss" 0 "kt" 0 32]

/-- `HQC-KEM.Decaps` -/
def decaps (P : Params) : Stmt :=
  let K := P.kBytes
  let pk := P.pkBytes
  let ctLen := P.ctBytes
  let Wv := P.n1n2 / 64
  let saltOff := P.nBytes + P.n1n2Bytes
  block [
    -- HQC-PKE.Decrypt: y from XOF(seed_dk); m' = C.Decode(v − Truncate(u · y))
    xofInit "sk" pk 1,
    sampleFixedWeightRej P.n P.omega [("sy", "ny")],
    bytesToWords "uw" "ct" 0 P.nBytes,
    maskTop P.n "uw",
    bytesToWords "vw" "ct" P.nBytes P.n1n2Bytes,
    mulSparse P.n P.omega "sy" "uw" "tw",
    forR "wi" 0 (nat Wv) (block [
      ld "wx" "vw" (v "wi"),
      ld "wy" "tw" (v "wi"),
      st "vw" (v "wi") (v "wx" ^^^ v "wy")]),
    codeDecode P "vw" "mp",
    -- H(ek)
    copy "hin" 0 "sk" 0 pk,
    st "hin" (nat pk) 1,
    KemImpl.Keccak.sha3_256 "k_" "hin" 0 (pk + 1) "hek" 0,
    -- (K', θ') = G(H(ek) ‖ m' ‖ salt)
    copy "hin" 0 "hek" 0 32,
    copy "hin" 32 "mp" 0 K,
    copy "hin" (32 + K) "ct" saltOff 16,
    st "hin" (nat (48 + K)) 0,
    KemImpl.Keccak.sha3_512 "k_" "hin" 0 (49 + K) "kt" 0,
    -- c' = Encrypt(ek, m', θ')
    encrypt P "sk" "mp" "kt" 32,
    ctOut P "c2" "ct" saltOff,
    -- K̄ = J(H(ek) ‖ σ ‖ c)
    copy "hin" 0 "hek" 0 32,
    copy "hin" 32 "sk" (pk + 32) K,
    copy "hin" (32 + K) "ct" 0 ctLen,
    st "hin" (nat (32 + K + ctLen)) 3,
    KemImpl.Keccak.sha3_256 "k_" "hin" 0 (33 + K + ctLen) "ss" 0,
    -- K' if c' = c, else K̄
    memEq "q_" "eq" "ct" "c2" ctLen,
    cmovArr "q_" (v "eq") "ss" "kt" 32]

/-! ## Policies -/

/-- The loop counters of the programs above (public by construction: `check` verifies that they
only ever hold public values). -/
def counters : List Var :=
  ["wi", "mt", "mi", "fi", "fj", "rj", "rt", "si", "sj", "ei", "ec", "di", "dx", "dc", "hi", "yi",
   "bm", "bi", "cj", "ci", "zi", "zj", "q_i", "k_z", "k_blk", "k_j", "k_ob", "k_f_ir"]

/-- Key generation and decapsulation: counters and the declassified batch flag. -/
def policyRej : Policy := ⟨"dn" :: counters, []⟩
/-- Encapsulation: counters only. -/
def policy : Policy := ⟨counters, []⟩

end KemImpl.HQC
