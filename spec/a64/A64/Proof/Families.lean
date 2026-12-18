import A64.Proof.Main
import KemImpl.MLKEM

/-!
# A family's theorem as a theorem about its machine code

`emit_ct_layout` takes any `ConstantTime .std` theorem of `spec/kem`, so each family's theorem
becomes a theorem about the code `compile` gives for its program, in the layout `emit-a64`
uses. Here it is for ML-KEM-768's decapsulation; the other programs follow the same line with
their own theorem. The hypotheses that remain are the caller's (`Frame.WF`, `Inv`, `Enc`), the
capacities `caps`, and that `compile` succeeded, which `emit-a64` checks when it writes the code.
-/

namespace A64.Proof

open Arm64 AsmCore CT

/-- Two calls of ML-KEM-768's decapsulation code whose inputs agree on `ek` and `ct` (the
policy of `mlkem768_decaps_ct`: `dk` is secret) have constant-time equivalent traces, if the
first run's stores fit the capacities. -/
theorem mlkem768_decaps_machine_ct {F : Frame} (hF : F.WF) (prog : Program)
    {caps : List (Arr × Nat)}
    (hL : F.L = layout (KemImpl.MLKEM.decapsProg KemSpec.MLKEM.mlkem768) caps)
    (hC : compile F.L (KemImpl.MLKEM.decapsProg KemSpec.MLKEM.mlkem768) = .ok F.C)
    {s1 s2 : Arm64.State} {σ1 σ2 : CT.State}
    (hlow : LowEq (KemImpl.MLKEM.decapsPolicy KemSpec.MLKEM.mlkem768) σ1 σ2)
    (hfits : Fits F.L (KemImpl.MLKEM.decapsProg KemSpec.MLKEM.mlkem768) σ1)
    (hI1 : Inv F s1) (hI2 : Inv F s2) (hpc1 : s1.pc = F.cb) (hpc2 : s2.pc = F.cb)
    (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem)
    (s1' s2' : Arm64.State) (t1 t2 : List Effect)
    (r1 : StepsTrace prog s1 s1' t1) (h1 : s1'.status ≠ .Running)
    (r2 : StepsTrace prog s2 s2' t2) (h2 : s2'.status ≠ .Running) :
    ctTraceEquiv t1 t2 :=
  emit_ct_layout hF prog KemImpl.MLKEM.mlkem768_decaps_ct hL hC hlow hfits hI1 hI2 hpc1 hpc2
    hE1 hE2 s1' s2' t1 t2 r1 h1 r2 h2

end A64.Proof
