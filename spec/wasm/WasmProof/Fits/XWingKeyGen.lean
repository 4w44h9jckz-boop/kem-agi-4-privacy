import WasmProof.BoundSplit
import KemImpl.XWing

/-!
# X-Wing key generation: every store within capacity

`capsK` is the list of capacities `emit-wasm` gives the arrays of X-Wing's key generation program:
for each array, the size its run of the IR reaches on the test input of `WasmEmit/Entries.lean`
(`capacities` in `WasmEmit/Harness.lean`), as written to `xwing_keygen.layout.json`. `keyGen_chain`
says that the interval analysis of `WasmProof/Bound.lean` passes on the program with these
capacities, so that every store of every run lands below its array's capacity
(`Bound.fits_of_chain`).

The analysis runs in pieces (`WasmProof/BoundSplit.lean`). `envK…` are the environments it reaches
at the cuts, written out as literals, and each piece is checked by `decide +kernel` in a declaration
of its own, one after the other (`Elab.async false`), so that the kernel frees what it computed for
one piece before the next. The variables the analysis follows are the list `tvK`, which is what
`relevant` gives; the kernel does not compute it again, since the analysis is sound for any list.
-/

set_option Elab.async false

namespace WasmProof.XWing

open CT WasmProof.Bound

/-- The capacities `emit-wasm` gives the arrays of key generation, in words. -/
def capsK : List (Arr × Nat) :=
  [("sk", 32), ("pk", 1216), ("MkG", 128), ("MkHS", 25), ("MkHfRC", 24), ("MkKA", 2304),
   ("MkKT", 768), ("MkKV", 1536), ("MkKaB", 34), ("MkKaC", 168), ("MkKaS", 25), ("MkKaW", 560),
   ("MkKahfB", 25), ("MkKahfC", 5), ("MkKahfK", 24), ("MkKrO", 128), ("MkKrP", 33), ("MkZ", 128),
   ("Mkgi", 33), ("Mkgo", 64), ("WHS", 25), ("WHfRC", 24), ("Wbase", 32), ("WdkM", 2400),
   ("WekM", 1184), ("Wexp", 96), ("WpkXs", 32), ("WskX", 32), ("Xk_ks", 32)]

/-- The variables the analysis of key generation follows, as their `key`s: what `relevant` gives
(by `#eval`). -/
def tvK : List Nat :=
  [8142876, 6557700, 7086092, 1805939592, 2092724350, 1685334118, 1821130862, 119337046377027,
  138361779795788, 120423301506876, 34980492391328177, 35268629198843826, 472815360980,
  512077594589, 503352653787, 507715124188, 490265242584, 451003008975, 485902772183,
  56500022721023, 57621177614080, 119337334945108, 464378988259, 117038313043781, 477398501090,
  32098020831829943, 507935793897, 468673560288, 1804354416, 464294115294, 464395962852,
  455433377748, 7026982, 7026725, 119263191243875, 464090420178, 468452890579, 437915597772,
  55370142887164, 56491297780221, 57612452673278, 433773797080, 429190656970, 446640538574]

/-- The environment the analysis reaches after the first 287 statements of `flat`. -/
def envK287 : Env :=
  .node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))
  (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))) (.node (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)) (.leaf .top)) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.leaf .top))) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top)) (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))))

/-- The environment the analysis reaches after the first 288 statements of `flat`. -/
def envK288 : Env :=
  .node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top))))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))))
  (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node
  (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)))))

/-- The environment the analysis reaches after the first 1000 statements of `flat`. -/
def envK1000 : Env :=
  .node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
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
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))))))

/-- The environment the analysis reaches after the first 2195 statements of `flat`. -/
def envK2195 : Env :=
  .node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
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
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))))))

theorem envKpiece0 :
    (Ctx.mk' tvK (capOf capsK)).chain (part (flat (KemImpl.XWing.keyGenProg)) 0 287)
      (.leaf .top) = (envK287, true) := by
  decide +kernel

theorem envKpiece287 :
    (Ctx.mk' tvK (capOf capsK)).chain (part (flat (KemImpl.XWing.keyGenProg)) 287 288)
      (envK287) = (envK288, true) := by
  decide +kernel

theorem envKpiece288 :
    (Ctx.mk' tvK (capOf capsK)).chain (part (flat (KemImpl.XWing.keyGenProg)) 288 1000)
      (envK288) = (envK1000, true) := by
  decide +kernel

theorem envKpiece1000 :
    (Ctx.mk' tvK (capOf capsK)).chain (part (flat (KemImpl.XWing.keyGenProg)) 1000 2195)
      (envK1000) = (envK2195, true) := by
  decide +kernel

/-- The analysis passes through every statement of key generation. -/
theorem keyGen_chain :
    (Ctx.mk' tvK (capOf capsK)).chain (flat (KemImpl.XWing.keyGenProg)) (.leaf .top) =
      (envK2195, true) := by
  have h := envKpiece0
  have h := Ctx.chain_part _ (by decide) (by decide) h envKpiece287
  have h := Ctx.chain_part _ (by decide) (by decide) h envKpiece288
  have h := Ctx.chain_part _ (by decide) (by decide) h envKpiece1000
  exact Ctx.chain_full _ (by decide +kernel) h

/-- The environments' trees have a slot for each variable of `tvK`. -/
theorem tvK_depth : tvK.length ≤ 2 ^ depthFor tvK.length 0 64 := by decide +kernel

end WasmProof.XWing
