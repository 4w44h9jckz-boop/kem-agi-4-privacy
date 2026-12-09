import KemImpl.Keccak
import KemSpec.Kopis.TurboShake

/-!
# TurboSHAKE in the constant-time language

Keccak-p[1600, 12] is rounds 12 to 23 of `KemImpl.Keccak.round`, which loads its round constant
from a table indexed by the (public) round counter. Absorbing and squeezing are written as
loops whose bounds are fixed when the program is built, so one copy of the permutation serves
the absorb phase and one the squeeze phase.

All sponges share the temporaries `K…` and the counters `tz`, `tb`, `tj`, `to`, `Kir`; a sponge
is never nested inside another, so this sharing is safe.
-/

namespace KemImpl.Kopis.TS
open CT KemImpl.Keccak

/-- The prefix of every sponge temporary. -/
def kp : String := "K"

/-- Keccak-p[1600, 12] on the 25 lanes of array `S`. -/
def keccakP12 (S : Arr) : Stmt :=
  let rc := kp ++ "RC"
  block <|
    (rcTable.zipIdx.map fun (w, i) => st rc (.const i.toUInt64) (.const w)) ++
    (List.range 25).map (fun i => ld (lane kp i) S (.const i.toUInt64)) ++
    [forR (kp ++ "ir") 12 24 (round kp rc (kp ++ "ir"))] ++
    (List.range 25).map (fun i => st S (.const i.toUInt64) (v (lane kp i)))

/-- `TurboSHAKE(M, L, D)` with rate `rate`: `M` is `inLen` bytes of `inA` from `inOff`; the
`outLen` output bytes go to `outA` from `outOff`. -/
def sponge (rate : Nat) (d : UInt8) (inA : Arr) (inOff : Exp) (inLen : Nat)
    (outA : Arr) (outOff : Exp) (outLen : Nat) : Stmt :=
  let S := kp ++ "S"
  let full := inLen / rate
  let rest := inLen % rate
  let nOut := (outLen + rate - 1) / rate
  block [
    forR "tz" 0 25 (st S (v "tz") 0),
    -- absorb the full blocks
    forR "tb" 0 (.const full.toUInt64) (block [
      forR "tj" 0 (.const rate.toUInt64) (block [
        ld "Kx" inA (inOff + v "tb" * .const rate.toUInt64 + v "tj"),
        xorByte kp S (v "tj") (v "Kx")]),
      keccakP12 S]),
    -- the last, partial block with the domain byte and the final 0x80
    forR "tj" 0 (.const rest.toUInt64) (block [
      ld "Kx" inA (inOff + .const (full * rate).toUInt64 + v "tj"),
      xorByte kp S (v "tj") (v "Kx")]),
    xorByte kp S (.const rest.toUInt64) (.const d.toUInt64),
    xorByte kp S (.const (rate - 1).toUInt64) 0x80,
    -- squeeze: permute, then copy the bytes of this block that are below `outLen`
    forR "to" 0 (.const nOut.toUInt64) (block [
      keccakP12 S,
      forR "tj" 0 (.const rate.toUInt64)
        (ifNZ (ltBit (v "to" * .const rate.toUInt64 + v "tj") (.const outLen.toUInt64))
          (block [
            ld "Kl" S (v "tj" >>> 3),
            st outA (outOff + v "to" * .const rate.toUInt64 + v "tj")
              ((v "Kl" >>> ((v "tj" &&& 7) <<< 3)) &&& 0xFF)])
          .skip)])]

def turboShake128 (d : UInt8) (inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp)
    (outLen : Nat) : Stmt := sponge 168 d inA inOff inLen outA outOff outLen

def turboShake256 (d : UInt8) (inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp)
    (outLen : Nat) : Stmt := sponge 136 d inA inOff inLen outA outOff outLen

end KemImpl.Kopis.TS
