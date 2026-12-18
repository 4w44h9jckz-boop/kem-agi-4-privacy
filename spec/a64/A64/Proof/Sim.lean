import A64.Proof.Machine
import A64.Proof.Block
import A64.Proof.IR

/-!
# Two runs of the emitted code against two runs of the IR

`simE` and `simS` run the code of an expression and of a statement twice, from two machine
states that hold two IR states whose IR traces are equal, and give the two machine runs one
trace. Each also says what the code computes: an expression's value in its register, a
statement's final IR state in the block. A statement either reaches the end of its code with
`Inv` intact, or, if a store of the run goes past its array's capacity, stops at `brk #1`; with
equal IR traces both runs do the same.
-/

namespace A64.Proof

open Arm64 AsmCore CT

theorem simE {F : Frame} (hF : F.WF) (prog : Program) {e : Exp} {d p : Nat}
    {code : Array Instr} (hc : compileE F.L d e = .ok code) (hsub : Sub F.C p code)
    {s1 s2 : Arm64.State} {σ1 σ2 : CT.State} (hI1 : Inv F s1) (hI2 : Inv F s2)
    (hpc1 : s1.pc = F.pcAt p) (hpc2 : s2.pc = F.pcAt p)
    (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem)
    (hobs : (evalE .std σ1 e).2 = (evalE .std σ2 e).2) :
    ∃ s1' s2' tr, Run prog s1 s1' tr ∧ Run prog s2 s2' tr ∧ NoVarTime tr ∧
      Inv F s1' ∧ Inv F s2' ∧ s1'.pc = F.pcAt (p + code.size) ∧
      s2'.pc = F.pcAt (p + code.size) ∧ s1'.mem = s1.mem ∧ s2'.mem = s2.mem ∧
      R s1' (d + 1) = (eval σ1 e).toBitVec ∧ R s2' (d + 1) = (eval σ2 e).toBitVec ∧
      ∀ j, 1 ≤ j → j ≤ d → R s1' j = R s1 j ∧ R s2' j = R s2 j := by
  sorry

theorem simS {F : Frame} (hF : F.WF) (prog : Program) {s : Stmt} {depth p : Nat}
    {code : Array Instr} (hc : compileS F.L depth s = .ok code) (hsub : Sub F.C p code)
    (hdepth : F.L.hidden + 3 * (depth + loopDepth s) ≤ F.L.nslots)
    {s1 s2 : Arm64.State} {σ1 σ2 : CT.State} (hI1 : Inv F s1) (hI2 : Inv F s2)
    (hpc1 : s1.pc = F.pcAt p) (hpc2 : s2.pc = F.pcAt p)
    (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem)
    (hobs : (exec .std s σ1).2 = (exec .std s σ2).2) :
    ∃ s1' s2' tr, Run prog s1 s1' tr ∧ Run prog s2 s2' tr ∧
      ((Fits F.L s σ1 ∧ Fits F.L s σ2 ∧ NoVarTime tr ∧ Inv F s1' ∧ Inv F s2' ∧
        s1'.pc = F.pcAt (p + code.size) ∧ s2'.pc = F.pcAt (p + code.size) ∧
        Enc F (run s σ1) s1'.mem ∧ Enc F (run s σ2) s2'.mem ∧
        ∀ k, F.L.hidden ≤ k → k < F.L.hidden + 3 * depth →
          s1'.mem.read64 (F.slot k) = s1.mem.read64 (F.slot k) ∧
          s2'.mem.read64 (F.slot k) = s2.mem.read64 (F.slot k)) ∨
       (¬ Fits F.L s σ1 ∧ ¬ Fits F.L s σ2 ∧
        s1'.status = .Exited 101#64 ∧ s2'.status = .Exited 101#64)) := by
  sorry

end A64.Proof
