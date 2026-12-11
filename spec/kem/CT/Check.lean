import CT.Lang

/-!
# The constant-time checker and its soundness

A `Policy` names the variables and arrays an attacker may know (the *public* ones: public keys,
ciphertexts, loop counters, lengths). Everything else is secret. `check` is a type checker in
the style of Jasmin's: branch conditions, loop bounds and memory indices must be public, the
operands of variable-time operations must be public, and secret values may not flow into public
variables or arrays except through `declassify`.

`ct_sound` proves that a program which passes `check` leaks nothing but its public inputs and
the values it declassifies: from two starting states that agree on the public variables and
arrays, the two traces are equal, or they are equal up to a `declassify` whose values differ.
`ct_sound_noDeclass` is the plain statement for programs with no `declassify`: equal traces.
-/

namespace CT

structure Policy where
  pubVars : List Var
  pubArrs : List Arr

namespace Policy
def pv (p : Policy) (x : Var) : Bool := p.pubVars.contains x
def pa (p : Policy) (a : Arr) : Bool := p.pubArrs.contains a
end Policy

/-- Every variable in `e` is public. -/
def expPub (p : Policy) : Exp → Bool
  | .const _ => true
  | .var x => p.pv x
  | .bin _ a b => expPub p a && expPub p b
  | .un _ a => expPub p a

/-- Every variable-time operation in `e` has public operands. -/
def expOK (lk : LeakModel) (p : Policy) : Exp → Bool
  | .const _ => true
  | .var _ => true
  | .bin op a b => expOK lk p a && expOK lk p b && (!lk.leaks op || (expPub p a && expPub p b))
  | .un _ a => expOK lk p a

def check (lk : LeakModel) (p : Policy) : Stmt → Bool
  | .skip => true
  | .assign x e => expOK lk p e && (!p.pv x || expPub p e)
  | .load x a i => expOK lk p i && expPub p i && (!p.pv x || p.pa a)
  | .store a i e => expOK lk p i && expPub p i && expOK lk p e && (!p.pa a || expPub p e)
  | .seq s t => check lk p s && check lk p t
  | .ite c s t => expOK lk p c && expPub p c && check lk p s && check lk p t
  | .loop i lo hi b =>
    p.pv i && expOK lk p lo && expPub p lo && expOK lk p hi && expPub p hi && check lk p b
  | .whl c _ b => expOK lk p c && expPub p c && check lk p b
  | .declassify _ e => expOK lk p e

/-- Two states an attacker cannot tell apart before the program runs. -/
def LowEq (p : Policy) (σ₁ σ₂ : State) : Prop :=
  (∀ x, p.pv x = true → σ₁.get x = σ₂.get x) ∧ (∀ a, p.pa a = true → σ₁.arr a = σ₂.arr a)

/-- The traces agree until a `declassify` that publishes different values. -/
def Diverge (t₁ t₂ : List Obs) : Prop :=
  ∃ pre a b r₁ r₂, a ≠ b ∧ t₁ = pre ++ Obs.declass a :: r₁ ∧ t₂ = pre ++ Obs.declass b :: r₂

/-- What `ct_sound` concludes about two runs. -/
def Related (p : Policy) (r₁ r₂ : State × List Obs) : Prop :=
  (r₁.2 = r₂.2 ∧ LowEq p r₁.1 r₂.1) ∨ Diverge r₁.2 r₂.2

/-! ## Expressions -/

theorem evalE_pub (lk : LeakModel) (p : Policy) {σ₁ σ₂ : State} (h : LowEq p σ₁ σ₂) :
    ∀ e, expPub p e = true → (evalE lk σ₁ e).1 = (evalE lk σ₂ e).1 := by
  intro e
  induction e with
  | const => intro; rfl
  | var x => intro hx; exact h.1 x hx
  | bin op a b iha ihb =>
    intro he
    simp only [expPub, Bool.and_eq_true] at he
    simp [evalE, iha he.1, ihb he.2]
  | un op a ih => intro he; simp [evalE, ih he]

theorem evalE_leak (lk : LeakModel) (p : Policy) {σ₁ σ₂ : State} (h : LowEq p σ₁ σ₂) :
    ∀ e, expOK lk p e = true → (evalE lk σ₁ e).2 = (evalE lk σ₂ e).2 := by
  intro e
  induction e with
  | const => intro; rfl
  | var => intro; rfl
  | bin op a b iha ihb =>
    intro he
    simp only [expOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at he
    obtain ⟨⟨ha, hb⟩, hl⟩ := he
    simp only [evalE, iha ha, ihb hb]
    rcases hl with hl | ⟨hpa, hpb⟩
    · simp [hl]
    · rw [evalE_pub lk p h a hpa, evalE_pub lk p h b hpb]
  | un op a ih => intro he; simp [evalE, ih he]

/-! ## Lemmas about states and traces -/

theorem LowEq.set {p : Policy} {σ₁ σ₂ : State} (h : LowEq p σ₁ σ₂) (x : Var) (w₁ w₂ : Word)
    (hw : p.pv x = true → w₁ = w₂) : LowEq p (σ₁.set x w₁) (σ₂.set x w₂) := by
  constructor
  · intro y hy
    simp only [State.get_set]
    split
    · subst_vars; exact hw hy
    · exact h.1 y hy
  · intro a ha
    simp only [State.arr_set]
    exact h.2 a ha

theorem LowEq.store {p : Policy} {σ₁ σ₂ : State} (h : LowEq p σ₁ σ₂) (a : Arr) (i : Word)
    (w₁ w₂ : Word) (hw : p.pa a = true → w₁ = w₂) :
    LowEq p (σ₁.store a i w₁) (σ₂.store a i w₂) := by
  constructor
  · intro y hy
    simp only [State.get_store]
    exact h.1 y hy
  · intro b hb
    simp only [State.arr_store]
    split
    · subst_vars; rw [h.2 _ hb, hw hb]
    · exact h.2 b hb

theorem Diverge.append {t₁ t₂ : List Obs} (h : Diverge t₁ t₂) (u₁ u₂ : List Obs) :
    Diverge (t₁ ++ u₁) (t₂ ++ u₂) := by
  obtain ⟨pre, a, b, r₁, r₂, hab, h₁, h₂⟩ := h
  exact ⟨pre, a, b, r₁ ++ u₁, r₂ ++ u₂, hab, by simp [h₁], by simp [h₂]⟩

theorem Diverge.prepend {t₁ t₂ : List Obs} (h : Diverge t₁ t₂) (c : List Obs) :
    Diverge (c ++ t₁) (c ++ t₂) := by
  obtain ⟨pre, a, b, r₁, r₂, hab, h₁, h₂⟩ := h
  exact ⟨c ++ pre, a, b, r₁, r₂, hab, by simp [h₁], by simp [h₂]⟩

theorem Related.prepend {p : Policy} {r₁ r₂ : State × List Obs} (h : Related p r₁ r₂)
    (c : List Obs) : Related p (r₁.1, c ++ r₁.2) (r₂.1, c ++ r₂.2) := by
  rcases h with ⟨ht, hl⟩ | hd
  · exact Or.inl ⟨by simp [ht], hl⟩
  · exact Or.inr (hd.prepend c)

/-- Running `f` after two related runs gives related runs, if `f` maps low-equivalent states
to related runs. -/
theorem Related.bind {p : Policy} {r₁ r₂ : State × List Obs} (h : Related p r₁ r₂)
    (f : State → State × List Obs) (hf : ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → Related p (f σ₁) (f σ₂)) :
    Related p ((f r₁.1).1, r₁.2 ++ (f r₁.1).2) ((f r₂.1).1, r₂.2 ++ (f r₂.1).2) := by
  rcases h with ⟨ht, hl⟩ | hd
  · rcases hf _ _ hl with ⟨ht', hl'⟩ | hd'
    · exact Or.inl ⟨by simp [ht, ht'], hl'⟩
    · rw [ht]; exact Or.inr (hd'.prepend _)
  · exact Or.inr (hd.append _ _)

/-! ## Loops -/

theorem execLoop_related (p : Policy) (f : State → State × List Obs)
    (hf : ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → Related p (f σ₁) (f σ₂))
    (i : Var) (hi : p.pv i = true) (lo : Word) :
    ∀ n k σ₁ σ₂, LowEq p σ₁ σ₂ → Related p (execLoop f i lo n k σ₁) (execLoop f i lo n k σ₂) := by
  intro n
  induction n with
  | zero => intro k σ₁ σ₂ h; exact Or.inl ⟨rfl, h⟩
  | succ n ih =>
    intro k σ₁ σ₂ h
    have h' := h.set i (lo + k.toUInt64) (lo + k.toUInt64) (fun _ => rfl)
    exact (hf _ _ h').bind (execLoop f i lo n (k + 1)) (ih (k + 1))

theorem execWhile_related (lk : LeakModel) (p : Policy) (c : Exp)
    (hc : expOK lk p c = true) (hcp : expPub p c = true) (f : State → State × List Obs)
    (hf : ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → Related p (f σ₁) (f σ₂)) :
    ∀ n σ₁ σ₂, LowEq p σ₁ σ₂ → Related p (execWhile lk c f n σ₁) (execWhile lk c f n σ₂) := by
  intro n
  induction n with
  | zero => intro σ₁ σ₂ h; exact Or.inl ⟨rfl, h⟩
  | succ n ih =>
    intro σ₁ σ₂ h
    have hv := evalE_pub lk p h c hcp
    have hl := evalE_leak lk p h c hc
    simp only [execWhile]
    rw [hv, hl]
    split
    · have hr := (hf _ _ h).bind (execWhile lk c f n) (ih)
      have := hr.prepend ((evalE lk σ₂ c).2 ++ [.branch true])
      simpa using this
    · exact Or.inl ⟨rfl, h⟩

/-! ## Soundness -/

theorem ct_sound (lk : LeakModel) (p : Policy) (s : Stmt) (hs : check lk p s = true) :
    ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → Related p (exec lk s σ₁) (exec lk s σ₂) := by
  induction s with
  | skip => intro σ₁ σ₂ h; exact Or.inl ⟨rfl, h⟩
  | assign x e =>
    intro σ₁ σ₂ h
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
    obtain ⟨he, hx⟩ := hs
    refine Or.inl ⟨evalE_leak lk p h e he, ?_⟩
    apply h.set
    intro hpx
    rcases hx with hx | hx
    · simp [hx] at hpx
    · exact evalE_pub lk p h e hx
  | load x a i =>
    intro σ₁ σ₂ h
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
    obtain ⟨⟨hi, hip⟩, hx⟩ := hs
    have hv := evalE_pub lk p h i hip
    refine Or.inl ⟨by simp [exec, evalE_leak lk p h i hi, hv], ?_⟩
    apply h.set
    intro hpx
    rcases hx with hx | hx
    · simp [hx] at hpx
    · simp [State.load, h.2 a hx, hv]
  | store a i e =>
    intro σ₁ σ₂ h
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
    obtain ⟨⟨⟨hi, hip⟩, he⟩, ha⟩ := hs
    have hv := evalE_pub lk p h i hip
    refine Or.inl ⟨by simp [exec, evalE_leak lk p h i hi, evalE_leak lk p h e he, hv], ?_⟩
    simp only [exec]
    rw [hv]
    apply h.store
    intro hpa
    rcases ha with ha | ha
    · simp [ha] at hpa
    · exact evalE_pub lk p h e ha
  | seq s t ihs iht =>
    intro σ₁ σ₂ h
    simp only [check, Bool.and_eq_true] at hs
    exact (ihs hs.1 _ _ h).bind (exec lk t) (iht hs.2)
  | ite c s t ihs iht =>
    intro σ₁ σ₂ h
    simp only [check, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨hc, hcp⟩, hs'⟩, ht'⟩ := hs
    have hv := evalE_pub lk p h c hcp
    have hl := evalE_leak lk p h c hc
    simp only [exec]
    rw [hv, hl]
    split
    · have := (ihs hs' _ _ h).prepend ((evalE lk σ₂ c).2 ++ [.branch true])
      simpa using this
    · have := (iht ht' _ _ h).prepend ((evalE lk σ₂ c).2 ++ [.branch false])
      simpa using this
  | loop i lo hi b ih =>
    intro σ₁ σ₂ h
    simp only [check, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨⟨hpi, hlo⟩, hlop⟩, hhi⟩, hhip⟩, hb⟩ := hs
    have hvl := evalE_pub lk p h lo hlop
    have hvh := evalE_pub lk p h hi hhip
    simp only [exec]
    rw [hvl, hvh, evalE_leak lk p h lo hlo, evalE_leak lk p h hi hhi]
    have := (execLoop_related p (exec lk b) (ih hb) i hpi (evalE lk σ₂ lo).1
      (iters (evalE lk σ₂ lo).1 (evalE lk σ₂ hi).1) 0 σ₁ σ₂ h).prepend
      ((evalE lk σ₂ lo).2 ++ (evalE lk σ₂ hi).2 ++ [.bounds (evalE lk σ₂ lo).1 (evalE lk σ₂ hi).1])
    simpa using this
  | whl c fuel b ih =>
    intro σ₁ σ₂ h
    simp only [check, Bool.and_eq_true] at hs
    obtain ⟨⟨hc, hcp⟩, hb⟩ := hs
    exact execWhile_related lk p c hc hcp (exec lk b) (ih hb) fuel σ₁ σ₂ h
  | declassify x e =>
    intro σ₁ σ₂ h
    simp only [check] at hs
    have hl := evalE_leak lk p h e hs
    simp only [exec]
    by_cases hv : (evalE lk σ₁ e).1 = (evalE lk σ₂ e).1
    · refine Or.inl ⟨by simp [hl, hv], h.set x _ _ (fun _ => hv)⟩
    · exact Or.inr ⟨(evalE lk σ₂ e).2, _, _, [], [], hv, by simp [hl], rfl⟩

/-! ## Programs without `declassify` -/

def Stmt.noDeclass : Stmt → Bool
  | .seq s t => s.noDeclass && t.noDeclass
  | .ite _ s t => s.noDeclass && t.noDeclass
  | .loop _ _ _ b => b.noDeclass
  | .whl _ _ b => b.noDeclass
  | .declassify _ _ => false
  | _ => true

def Obs.isDeclass : Obs → Bool
  | .declass _ => true
  | _ => false

theorem evalE_noDeclass (lk : LeakModel) (σ : State) :
    ∀ e, ∀ o ∈ (evalE lk σ e).2, o.isDeclass = false := by
  intro e
  induction e with
  | const => simp [evalE]
  | var => simp [evalE]
  | bin op a b iha ihb =>
    intro o ho
    simp only [evalE, List.mem_append] at ho
    rcases ho with (ho | ho) | ho
    · exact iha o ho
    · exact ihb o ho
    · split at ho <;> simp_all [Obs.isDeclass]
  | un op a ih => exact ih

theorem execLoop_noDeclass (f : State → State × List Obs)
    (hf : ∀ σ, ∀ o ∈ (f σ).2, o.isDeclass = false) (i : Var) (lo : Word) :
    ∀ n k σ, ∀ o ∈ (execLoop f i lo n k σ).2, o.isDeclass = false := by
  intro n
  induction n with
  | zero => simp [execLoop]
  | succ n ih =>
    intro k σ o ho
    simp only [execLoop, List.mem_append] at ho
    rcases ho with ho | ho
    · exact hf _ o ho
    · exact ih _ _ o ho

theorem execWhile_noDeclass (lk : LeakModel) (c : Exp) (f : State → State × List Obs)
    (hf : ∀ σ, ∀ o ∈ (f σ).2, o.isDeclass = false) :
    ∀ n σ, ∀ o ∈ (execWhile lk c f n σ).2, o.isDeclass = false := by
  intro n
  induction n with
  | zero => simp [execWhile]
  | succ n ih =>
    intro σ o ho
    simp only [execWhile] at ho
    split at ho
    · simp only [List.mem_append, List.mem_cons] at ho
      rcases ho with ho | ho | ho | ho
      · exact evalE_noDeclass lk σ c o ho
      · subst ho; rfl
      · exact hf _ o ho
      · exact ih _ o ho
    · simp only [List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | ho
      · exact evalE_noDeclass lk σ c o ho
      · subst ho; rfl

theorem exec_noDeclass (lk : LeakModel) (s : Stmt) (hs : s.noDeclass = true) :
    ∀ σ, ∀ o ∈ (exec lk s σ).2, o.isDeclass = false := by
  induction s with
  | skip => simp [exec]
  | assign x e => intro σ; exact evalE_noDeclass lk σ e
  | load x a i =>
    intro σ o ho
    simp only [exec, List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | ho
    · exact evalE_noDeclass lk σ i o ho
    · subst ho; rfl
  | store a i e =>
    intro σ o ho
    simp only [exec, List.mem_append, List.mem_singleton] at ho
    rcases ho with (ho | ho) | ho
    · exact evalE_noDeclass lk σ i o ho
    · exact evalE_noDeclass lk σ e o ho
    · subst ho; rfl
  | seq s t ihs iht =>
    simp only [Stmt.noDeclass, Bool.and_eq_true] at hs
    intro σ o ho
    simp only [exec, List.mem_append] at ho
    rcases ho with ho | ho
    · exact ihs hs.1 σ o ho
    · exact iht hs.2 _ o ho
  | ite c s t ihs iht =>
    simp only [Stmt.noDeclass, Bool.and_eq_true] at hs
    intro σ o ho
    simp only [exec] at ho
    split at ho
    · simp only [List.mem_append, List.mem_cons] at ho
      rcases ho with ho | ho | ho
      · exact evalE_noDeclass lk σ c o ho
      · subst ho; rfl
      · exact ihs hs.1 σ o ho
    · simp only [List.mem_append, List.mem_cons] at ho
      rcases ho with ho | ho | ho
      · exact evalE_noDeclass lk σ c o ho
      · subst ho; rfl
      · exact iht hs.2 σ o ho
  | loop i lo hi b ih =>
    simp only [Stmt.noDeclass] at hs
    intro σ o ho
    simp only [exec, List.mem_append, List.mem_cons] at ho
    rcases ho with (ho | ho) | ho | ho
    · exact evalE_noDeclass lk σ lo o ho
    · exact evalE_noDeclass lk σ hi o ho
    · subst ho; rfl
    · exact execLoop_noDeclass _ (ih hs) _ _ _ _ _ o ho
  | whl c fuel b ih =>
    simp only [Stmt.noDeclass] at hs
    intro σ
    exact execWhile_noDeclass lk c _ (ih hs) fuel σ
  | declassify x e => simp [Stmt.noDeclass] at hs

/-- A program that passes `check` and has no `declassify` leaks only its public inputs: from
low-equivalent states, the traces are equal. -/
theorem ct_sound_noDeclass (lk : LeakModel) (p : Policy) (s : Stmt) (hs : check lk p s = true)
    (hd : s.noDeclass = true) :
    ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → (exec lk s σ₁).2 = (exec lk s σ₂).2 := by
  intro σ₁ σ₂ h
  rcases ct_sound lk p s hs σ₁ σ₂ h with ⟨ht, _⟩ | ⟨pre, a, b, r₁, r₂, _, h₁, _⟩
  · exact ht
  · have := exec_noDeclass lk s hd σ₁ (.declass a) (by rw [h₁]; simp)
    simp [Obs.isDeclass] at this

/-- The property a constant-time theorem states: under leakage model `lk`, the trace of `s`
depends only on the variables and arrays `p` makes public. -/
def ConstantTime (lk : LeakModel) (p : Policy) (s : Stmt) : Prop :=
  ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → (exec lk s σ₁).2 = (exec lk s σ₂).2

theorem ConstantTime.of_check {lk : LeakModel} {p : Policy} {s : Stmt}
    (hs : check lk p s = true) (hd : s.noDeclass = true) : ConstantTime lk p s :=
  ct_sound_noDeclass lk p s hs hd

/-! ## Programs that declassify only public values

A `declassify` of an expression whose variables are all public publishes the same value in
both runs, so it cannot make the traces differ. A program that passes `check` and declassifies
only such expressions is constant time in the plain sense (`ConstantTime.of_checkPub`). The
ML-KEM sampler uses this: it declassifies a bit computed from `ρ`, which is public wherever the
encapsulation key is. -/

/-- Every `declassify` in the program publishes an expression whose variables `p` makes
public. -/
def Stmt.declassPub (p : Policy) : Stmt → Bool
  | .seq s t => s.declassPub p && t.declassPub p
  | .ite _ s t => s.declassPub p && t.declassPub p
  | .loop _ _ _ b => b.declassPub p
  | .whl _ _ b => b.declassPub p
  | .declassify _ e => expPub p e
  | _ => true

/-- Equal traces and low-equivalent final states. -/
def EqRun (p : Policy) (r₁ r₂ : State × List Obs) : Prop := r₁.2 = r₂.2 ∧ LowEq p r₁.1 r₂.1

theorem EqRun.prepend {p : Policy} {r₁ r₂ : State × List Obs} (h : EqRun p r₁ r₂)
    (c : List Obs) : EqRun p (r₁.1, c ++ r₁.2) (r₂.1, c ++ r₂.2) :=
  ⟨by simp [h.1], h.2⟩

theorem EqRun.bind {p : Policy} {r₁ r₂ : State × List Obs} (h : EqRun p r₁ r₂)
    (f : State → State × List Obs) (hf : ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → EqRun p (f σ₁) (f σ₂)) :
    EqRun p ((f r₁.1).1, r₁.2 ++ (f r₁.1).2) ((f r₂.1).1, r₂.2 ++ (f r₂.1).2) := by
  have h' := hf _ _ h.2
  exact ⟨by simp [h.1, h'.1], h'.2⟩

theorem execLoop_eqRun (p : Policy) (f : State → State × List Obs)
    (hf : ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → EqRun p (f σ₁) (f σ₂)) (i : Var) (lo : Word) :
    ∀ n k σ₁ σ₂, LowEq p σ₁ σ₂ → EqRun p (execLoop f i lo n k σ₁) (execLoop f i lo n k σ₂) := by
  intro n
  induction n with
  | zero => intro k σ₁ σ₂ h; exact ⟨rfl, h⟩
  | succ n ih =>
    intro k σ₁ σ₂ h
    have h' := h.set i (lo + k.toUInt64) (lo + k.toUInt64) (fun _ => rfl)
    exact (hf _ _ h').bind (execLoop f i lo n (k + 1)) (ih (k + 1))

theorem execWhile_eqRun (lk : LeakModel) (p : Policy) (c : Exp)
    (hc : expOK lk p c = true) (hcp : expPub p c = true) (f : State → State × List Obs)
    (hf : ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → EqRun p (f σ₁) (f σ₂)) :
    ∀ n σ₁ σ₂, LowEq p σ₁ σ₂ → EqRun p (execWhile lk c f n σ₁) (execWhile lk c f n σ₂) := by
  intro n
  induction n with
  | zero => intro σ₁ σ₂ h; exact ⟨rfl, h⟩
  | succ n ih =>
    intro σ₁ σ₂ h
    have hv := evalE_pub lk p h c hcp
    have hl := evalE_leak lk p h c hc
    simp only [execWhile]
    rw [hv, hl]
    split
    · have hr := (hf _ _ h).bind (execWhile lk c f n) ih
      have := hr.prepend ((evalE lk σ₂ c).2 ++ [.branch true])
      simpa using this
    · exact ⟨rfl, h⟩

/-- A `Related` pair of runs of a statement with no `declassify` has equal traces. -/
theorem Related.eqRun_of_noDeclass {lk : LeakModel} {p : Policy} {s : Stmt}
    (hd : s.noDeclass = true) {σ₁ σ₂ : State} (h : Related p (exec lk s σ₁) (exec lk s σ₂)) :
    EqRun p (exec lk s σ₁) (exec lk s σ₂) := by
  rcases h with h | ⟨pre, a, b, r₁, r₂, _, h₁, _⟩
  · exact h
  · have := exec_noDeclass lk s hd σ₁ (.declass a) (by rw [h₁]; simp)
    simp [Obs.isDeclass] at this

/-- A program that passes `check` and declassifies only public expressions leaks only its
public inputs: from low-equivalent states, the traces are equal. -/
theorem ct_sound_declassPub (lk : LeakModel) (p : Policy) (s : Stmt) (hs : check lk p s = true)
    (hd : s.declassPub p = true) :
    ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → EqRun p (exec lk s σ₁) (exec lk s σ₂) := by
  induction s with
  | skip => intro σ₁ σ₂ h; exact ⟨rfl, h⟩
  | assign x e =>
    intro σ₁ σ₂ h; exact (ct_sound lk p _ hs σ₁ σ₂ h).eqRun_of_noDeclass rfl
  | load x a i =>
    intro σ₁ σ₂ h; exact (ct_sound lk p _ hs σ₁ σ₂ h).eqRun_of_noDeclass rfl
  | store a i e =>
    intro σ₁ σ₂ h; exact (ct_sound lk p _ hs σ₁ σ₂ h).eqRun_of_noDeclass rfl
  | seq s t ihs iht =>
    intro σ₁ σ₂ h
    simp only [check, Bool.and_eq_true] at hs
    simp only [Stmt.declassPub, Bool.and_eq_true] at hd
    exact (ihs hs.1 hd.1 _ _ h).bind (exec lk t) (iht hs.2 hd.2)
  | ite c s t ihs iht =>
    intro σ₁ σ₂ h
    simp only [check, Bool.and_eq_true] at hs
    simp only [Stmt.declassPub, Bool.and_eq_true] at hd
    obtain ⟨⟨⟨hc, hcp⟩, hs'⟩, ht'⟩ := hs
    have hv := evalE_pub lk p h c hcp
    have hl := evalE_leak lk p h c hc
    simp only [exec]
    rw [hv, hl]
    split
    · have := (ihs hs' hd.1 _ _ h).prepend ((evalE lk σ₂ c).2 ++ [.branch true])
      simpa using this
    · have := (iht ht' hd.2 _ _ h).prepend ((evalE lk σ₂ c).2 ++ [.branch false])
      simpa using this
  | loop i lo hi b ih =>
    intro σ₁ σ₂ h
    simp only [check, Bool.and_eq_true] at hs
    simp only [Stmt.declassPub] at hd
    obtain ⟨⟨⟨⟨⟨_, hlo⟩, hlop⟩, hhi⟩, hhip⟩, hb⟩ := hs
    have hvl := evalE_pub lk p h lo hlop
    have hvh := evalE_pub lk p h hi hhip
    simp only [exec]
    rw [hvl, hvh, evalE_leak lk p h lo hlo, evalE_leak lk p h hi hhi]
    have := (execLoop_eqRun p (exec lk b) (ih hb hd) i (evalE lk σ₂ lo).1
      (iters (evalE lk σ₂ lo).1 (evalE lk σ₂ hi).1) 0 σ₁ σ₂ h).prepend
      ((evalE lk σ₂ lo).2 ++ (evalE lk σ₂ hi).2 ++ [.bounds (evalE lk σ₂ lo).1 (evalE lk σ₂ hi).1])
    simpa using this
  | whl c fuel b ih =>
    intro σ₁ σ₂ h
    simp only [check, Bool.and_eq_true] at hs
    simp only [Stmt.declassPub] at hd
    obtain ⟨⟨hc, hcp⟩, hb⟩ := hs
    exact execWhile_eqRun lk p c hc hcp (exec lk b) (ih hb hd) fuel σ₁ σ₂ h
  | declassify x e =>
    intro σ₁ σ₂ h
    simp only [check] at hs
    simp only [Stmt.declassPub] at hd
    have hl := evalE_leak lk p h e hs
    have hv := evalE_pub lk p h e hd
    simp only [exec]
    exact ⟨by simp [hl, hv], h.set x _ _ (fun _ => hv)⟩

theorem ConstantTime.of_checkPub {lk : LeakModel} {p : Policy} {s : Stmt}
    (hs : check lk p s = true) (hd : s.declassPub p = true) : ConstantTime lk p s :=
  fun σ₁ σ₂ h => (ct_sound_declassPub lk p s hs hd σ₁ σ₂ h).1

end CT
