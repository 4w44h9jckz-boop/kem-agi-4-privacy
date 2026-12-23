import KemImpl.XWingPrepared

/-!
# X-Wing's X25519 half and combiner, for a caller that decapsulates ML-KEM-768 elsewhere

`decapsPreparedProg` is ML-KEM-768's decapsulation on the prepared key, then X25519 of the
key's `sk_X` and the ciphertext's X25519 part, then the combiner. `combineProg` is the last two
steps alone, with ML-KEM-768's shared secret `WssM` an input: a caller that decapsulates the
ML-KEM-768 part of the ciphertext with other code gets X25519 and the combiner from these
programs. The wallet's scan does so with note 000003 of anthropics/crypto-notes for ML-KEM-768
(`wallet/src/suites/fastpq.rs`).

| program | inputs | outputs |
|---|---|---|
| `combineProg` | `WskX` (32), `WpkXs` (32), `WssM` (32), `ct` (1120) | `ss` (32) |

Its statements are those of `decapsPreparedProg` after `decapsAS`, with the same names, so
`WskX` and `WpkXs` are the prepared key's arrays.

## Policy

Public are `ct` and its copy `WctX`, the temporary `Wqx` of the public copy, the loop counters
and the ladder's counters, as in `decapsPreparedPolicy`. Secret are `WskX`, `WpkXs`, `WssM`,
`ss` and everything else. The program has no `declassify`, so its theorem is
`ConstantTime.of_check`'s.

Not proved here: that `combineProg`, run on the prepared key's `WskX` and `WpkXs` with `WssM`
the ML-KEM-768 shared secret of `ct`, returns what `decapsPreparedProg` returns. The crate's
tests compare the two.
-/

namespace KemImpl.XWing

open CT KemImpl.MLKEM KemSpec.MLKEM

/-- `decapsPreparedProg` without the ML-KEM-768 decapsulation: the public copy of the X25519 part
of `ct`, X25519, and the combiner on the given `WssM`. -/
def combineProg : Stmt := block [
  copyS "Wq" ⟨"WctX", 0⟩ ⟨"ct", 1088⟩ 32,                      -- public copy
  KemImpl.X25519.x25519 "Xd_" "WskX" "WctX" "WssX",
  combinerS "WssM" "WssX" "WctX" "WpkXs" "ss"]

def combinePolicy : Policy :=
  ⟨dedup (loopVars combineProg ++ xCounters ["Xd_"] ++ ["Wqx"]), ["ct", "WctX"]⟩

theorem xwing_combine_ct : ConstantTime .std combinePolicy combineProg :=
  .of_check (by decide +kernel) (by decide +kernel)

end KemImpl.XWing
