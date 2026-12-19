import WasmProof.BoundSplit
import KemImpl.XWing

/-!
# X-Wing encapsulation: every store within capacity

`capsE` is the list of capacities `emit-wasm` gives the arrays of X-Wing's encapsulation program:
for each array, the size its run of the IR reaches on the test input of `WasmEmit/Entries.lean`
(`capacities` in `WasmEmit/Harness.lean`), as written to `xwing_encaps.layout.json`. `encaps_chain`
says that the interval analysis of `WasmProof/Bound.lean` passes on the program with these
capacities, so that every store of every run lands below its array's capacity
(`Bound.fits_of_chain`).

The analysis runs in pieces (`WasmProof/BoundSplit.lean`). `envE…` are the environments it reaches
at the cuts, written out as literals, and each piece is checked by `decide +kernel` in a declaration
of its own, one after the other (`Elab.async false`), so that the kernel frees what it computed for
one piece before the next. The variables the analysis follows are the list `tvE`, which is what
`relevant` gives; the kernel does not compute it again, since the analysis is sound for any list.
-/

set_option Elab.async false

namespace WasmProof.XWing

open CT WasmProof.Bound

/-- The capacities `emit-wasm` gives the arrays of encapsulation, in words. -/
def capsE : List (Arr × Nat) :=
  [("pk", 1216), ("eseed", 64), ("ct", 1120), ("ss", 32), ("MeEA", 2304), ("MeEE", 1024),
   ("MeEM", 256), ("MeET", 768), ("MeEU", 768), ("MeEW", 256), ("MeEY", 768), ("MeEaB", 34),
   ("MeEaC", 168), ("MeEaS", 25), ("MeEaW", 560), ("MeEahfB", 25), ("MeEahfC", 5), ("MeEahfK", 24),
   ("MeEqO", 128), ("MeEqP", 33), ("MeErO", 128), ("MeErP", 33), ("MeG", 128), ("MeHS", 25),
   ("MeHfRC", 24), ("MeZ", 128), ("Megi", 64), ("Mego", 64), ("WHS", 25), ("WHfRC", 24),
   ("Wbase", 32), ("Wcin", 134), ("WctXs", 32), ("WekX", 32), ("WpkX", 32), ("WssM", 32),
   ("WssX", 32), ("Xe_ks", 32), ("Xs_ks", 32)]

/-- The variables the analysis of encapsulation follows, as their `key`s: what `relevant` gives
(by `#eval`). -/
def tvE : List Nat :=
  [7030580, 7026982, 7026725, 119263191242333, 119263191245931, 1805938050, 2092722808, 1685332576,
  1821129320, 1803956580, 455416005319, 119337045979191, 138361779397952, 120423301109040,
  34980492390930341, 35268629198445990, 472814963144, 512077196753, 503352255951, 507714726352,
  490264844748, 451002611139, 485902374347, 56500022323187, 57621177216244, 119337334547272,
  464378590423, 117038312645945, 119337317572679, 464361615830, 117038295671352, 477398103254,
  32098020831432107, 507935396061, 468673162452, 464293717458, 464395565016, 455432979912, 8142876,
  6557700, 7086092, 464090022342, 468452492743, 437915199936, 55370142489328, 56491297382385,
  57612452275442, 433773399244, 429190259134, 446640140738]

/-- The environment the analysis reaches after the first 1000 statements of `flat`. -/
def envE1000 : Env :=
  .node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))
  (.leaf .top)) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))
  (.leaf .top))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top)) (.leaf .top)) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top)) (.leaf .top)))

/-- The environment the analysis reaches after the first 2400 statements of `flat`. -/
def envE2400 : Env :=
  .node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))
  (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))) (.node (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top))) (.node (.node (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.node (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top)))

/-- The environment the analysis reaches after the first 4077 statements of `flat`. -/
def envE4077 : Env :=
  .node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.leaf .top))) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))) (.node (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)))
  (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))))

/-- The environment the analysis reaches after the first 4078 statements of `flat`. -/
def envE4078 : Env :=
  .node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top))))) (.node (.node (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)))))

/-- The environment the analysis reaches after the first 4108 statements of `flat`. -/
def envE4108 : Env :=
  .node (.node (.node (.node (.node (.node (.leaf .top) (.leaf ⟨128, 128⟩)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))))) (.node (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))))) (.node (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf ⟨6, 6⟩)
  (.leaf .top))))))

theorem envEpiece0 :
    (Ctx.mk' tvE (capOf capsE)).chain (part (flat (KemImpl.XWing.encapsProg)) 0 1000)
      (.leaf .top) = (envE1000, true) := by
  decide +kernel

theorem envEpiece1000 :
    (Ctx.mk' tvE (capOf capsE)).chain (part (flat (KemImpl.XWing.encapsProg)) 1000 2400)
      (envE1000) = (envE2400, true) := by
  decide +kernel

theorem envEpiece2400 :
    (Ctx.mk' tvE (capOf capsE)).chain (part (flat (KemImpl.XWing.encapsProg)) 2400 4077)
      (envE2400) = (envE4077, true) := by
  decide +kernel

theorem envEpiece4077 :
    (Ctx.mk' tvE (capOf capsE)).chain (part (flat (KemImpl.XWing.encapsProg)) 4077 4078)
      (envE4077) = (envE4078, true) := by
  decide +kernel

theorem envEpiece4078 :
    (Ctx.mk' tvE (capOf capsE)).chain (part (flat (KemImpl.XWing.encapsProg)) 4078 4108)
      (envE4078) = (envE4108, true) := by
  decide +kernel

/-- The analysis passes through every statement of encapsulation. -/
theorem encaps_chain :
    (Ctx.mk' tvE (capOf capsE)).chain (flat (KemImpl.XWing.encapsProg)) (.leaf .top) =
      (envE4108, true) := by
  have h := envEpiece0
  have h := Ctx.chain_part _ (by decide) (by decide) h envEpiece1000
  have h := Ctx.chain_part _ (by decide) (by decide) h envEpiece2400
  have h := Ctx.chain_part _ (by decide) (by decide) h envEpiece4077
  have h := Ctx.chain_part _ (by decide) (by decide) h envEpiece4078
  exact Ctx.chain_full _ (by decide +kernel) h

/-- The environments' trees have a slot for each variable of `tvE`. -/
theorem tvE_depth : tvE.length ≤ 2 ^ depthFor tvE.length 0 64 := by decide +kernel

end WasmProof.XWing
