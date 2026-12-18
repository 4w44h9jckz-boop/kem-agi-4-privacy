import A64.Proof.Basic

/-!
# Traces of the IR: equal traces split into equal pieces

The two-run simulation walks two IR runs with equal traces. These lemmas take an equality of
whole traces apart: the trace of an expression has a length that does not depend on the state,
and no trace of a statement is a strict prefix of another trace of the same statement
(`exec_prefix`).
-/

namespace A64.Proof

open CT

theorem evalE_obs_length (lk : LeakModel) (σ1 σ2 : CT.State) (e : Exp) :
    (evalE lk σ1 e).2.length = (evalE lk σ2 e).2.length := by
  sorry

theorem exec_prefix (lk : LeakModel) (s : Stmt) (σ1 σ2 : CT.State) (r1 r2 : List Obs)
    (h : (exec lk s σ1).2 ++ r1 = (exec lk s σ2).2 ++ r2) :
    (exec lk s σ1).2 = (exec lk s σ2).2 := by
  sorry

theorem evalE_obs_bin {lk : LeakModel} {σ1 σ2 : CT.State} {op : BinOp} {a b : Exp}
    (h : (evalE lk σ1 (.bin op a b)).2 = (evalE lk σ2 (.bin op a b)).2) :
    (evalE lk σ1 a).2 = (evalE lk σ2 a).2 ∧ (evalE lk σ1 b).2 = (evalE lk σ2 b).2 ∧
      (lk.leaks op = true → eval σ1 a = eval σ2 a ∧ eval σ1 b = eval σ2 b) := by
  sorry

theorem exec_obs_seq {lk : LeakModel} {σ1 σ2 : CT.State} {s t : Stmt}
    (h : (exec lk (.seq s t) σ1).2 = (exec lk (.seq s t) σ2).2) :
    (exec lk s σ1).2 = (exec lk s σ2).2 ∧ (exec lk t (run s σ1)).2 = (exec lk t (run s σ2)).2 := by
  sorry

theorem exec_obs_ite {lk : LeakModel} {σ1 σ2 : CT.State} {c : Exp} {s t : Stmt}
    (h : (exec lk (.ite c s t) σ1).2 = (exec lk (.ite c s t) σ2).2) :
    (evalE lk σ1 c).2 = (evalE lk σ2 c).2 ∧ (eval σ1 c ≠ 0 ↔ eval σ2 c ≠ 0) ∧
      (eval σ1 c ≠ 0 → (exec lk s σ1).2 = (exec lk s σ2).2) ∧
      (eval σ1 c = 0 → (exec lk t σ1).2 = (exec lk t σ2).2) := by
  sorry

theorem exec_obs_assign {lk : LeakModel} {σ1 σ2 : CT.State} {v : Var} {e : Exp}
    (h : (exec lk (.assign v e) σ1).2 = (exec lk (.assign v e) σ2).2) :
    (evalE lk σ1 e).2 = (evalE lk σ2 e).2 := by
  sorry

theorem exec_obs_declassify {lk : LeakModel} {σ1 σ2 : CT.State} {v : Var} {e : Exp}
    (h : (exec lk (.declassify v e) σ1).2 = (exec lk (.declassify v e) σ2).2) :
    (evalE lk σ1 e).2 = (evalE lk σ2 e).2 := by
  sorry

theorem exec_obs_load {lk : LeakModel} {σ1 σ2 : CT.State} {v : Var} {a : Arr} {i : Exp}
    (h : (exec lk (.load v a i) σ1).2 = (exec lk (.load v a i) σ2).2) :
    (evalE lk σ1 i).2 = (evalE lk σ2 i).2 ∧ eval σ1 i = eval σ2 i := by
  sorry

theorem exec_obs_store {lk : LeakModel} {σ1 σ2 : CT.State} {a : Arr} {i e : Exp}
    (h : (exec lk (.store a i e) σ1).2 = (exec lk (.store a i e) σ2).2) :
    (evalE lk σ1 i).2 = (evalE lk σ2 i).2 ∧ (evalE lk σ1 e).2 = (evalE lk σ2 e).2 ∧
      eval σ1 i = eval σ2 i := by
  sorry

theorem exec_obs_loop {lk : LeakModel} {σ1 σ2 : CT.State} {i : Var} {lo hi : Exp} {b : Stmt}
    (h : (exec lk (.loop i lo hi b) σ1).2 = (exec lk (.loop i lo hi b) σ2).2) :
    (evalE lk σ1 lo).2 = (evalE lk σ2 lo).2 ∧ (evalE lk σ1 hi).2 = (evalE lk σ2 hi).2 ∧
      eval σ1 lo = eval σ2 lo ∧ eval σ1 hi = eval σ2 hi ∧
      (execLoop (exec lk b) i (eval σ1 lo) (iters (eval σ1 lo) (eval σ1 hi)) 0 σ1).2 =
        (execLoop (exec lk b) i (eval σ1 lo) (iters (eval σ1 lo) (eval σ1 hi)) 0 σ2).2 := by
  sorry

theorem execLoop_obs_succ {lk : LeakModel} {σ1 σ2 : CT.State} {i : Var} {lo : Word}
    {b : Stmt} {n k : Nat}
    (h : (execLoop (exec lk b) i lo (n + 1) k σ1).2 = (execLoop (exec lk b) i lo (n + 1) k σ2).2) :
    (exec lk b (σ1.set i (lo + k.toUInt64))).2 = (exec lk b (σ2.set i (lo + k.toUInt64))).2 ∧
      (execLoop (exec lk b) i lo n (k + 1) (run b (σ1.set i (lo + k.toUInt64)))).2 =
        (execLoop (exec lk b) i lo n (k + 1) (run b (σ2.set i (lo + k.toUInt64)))).2 := by
  sorry

theorem execWhile_obs_succ {lk : LeakModel} {σ1 σ2 : CT.State} {c : Exp} {b : Stmt} {n : Nat}
    (h : (execWhile lk c (exec lk b) (n + 1) σ1).2 = (execWhile lk c (exec lk b) (n + 1) σ2).2) :
    (evalE lk σ1 c).2 = (evalE lk σ2 c).2 ∧ (eval σ1 c ≠ 0 ↔ eval σ2 c ≠ 0) ∧
      (eval σ1 c ≠ 0 → (exec lk b σ1).2 = (exec lk b σ2).2 ∧
        (execWhile lk c (exec lk b) n (run b σ1)).2 =
          (execWhile lk c (exec lk b) n (run b σ2)).2) := by
  sorry

end A64.Proof
