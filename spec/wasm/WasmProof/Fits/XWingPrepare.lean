import WasmProof.BoundSplit
import KemImpl.XWingPrepared

/-!
# X-Wing preparation of a key: every store within capacity

`capsP` is the list of capacities `emit-wasm` gives the arrays of X-Wing's preparation program
(`prepareProg`, PLAN 16.1): for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`xwing_prepare.layout.json`. `prepare_chain` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_chain`).

The analysis runs in pieces (`WasmProof/BoundSplit.lean`), as for X-Wing's other programs. `envP…`
are the environments it reaches at the cuts, written out as literals, and each piece is checked by
`decide +kernel` in a declaration of its own, one after the other (`Elab.async false`), so that the
kernel frees what it computed for one piece before the next. The program is `expandS`, which is key
generation's, then the sampling of `Â`. The two heavy loops, the sampling of `Â` inside the expanded
ML-KEM-768 key generation (statement 287) and the sampling of `Â` for decapsulation (the last
statement), are pieces of their own. The variables the analysis follows are the list `tvP`, which is
what `relevant` gives (by `#eval`); the kernel does not compute it again, since the analysis is
sound for any list.
-/

set_option Elab.async false

namespace WasmProof.XWing

open CT WasmProof.Bound

/-- The capacities `emit-wasm` gives the arrays of preparation, in words. -/
def capsP : List (Arr × Nat) :=
  [("sk", 32), ("WekM", 1184), ("WdkM", 2400), ("WskX", 32), ("WpkXs", 32), ("MdEA", 2304),
   ("MdEaB", 34), ("MdEaC", 168), ("MdEaS", 25), ("MdEaW", 560), ("MdEahfB", 25), ("MdEahfC", 5),
   ("MdEahfK", 24), ("MkG", 128), ("MkHS", 25), ("MkHfRC", 24), ("MkKA", 2304), ("MkKT", 768),
   ("MkKV", 1536), ("MkKaB", 34), ("MkKaC", 168), ("MkKaS", 25), ("MkKaW", 560), ("MkKahfB", 25),
   ("MkKahfC", 5), ("MkKahfK", 24), ("MkKrO", 128), ("MkKrP", 33), ("MkZ", 128), ("Mkgi", 33),
   ("Mkgo", 64), ("WHS", 25), ("WHfRC", 24), ("Wbase", 32), ("Wexp", 96), ("Xk_ks", 32)]

/-- The variables the analysis of preparation follows, as their `key`s: what `relevant` gives (by
`#eval`). -/
def tvP : List Nat :=
  [8142876, 6557700, 7086092, 1805939592, 2092724350, 1685334118, 1821130862, 119337046377027,
  138361779795788, 120423301506876, 34980492391328177, 35268629198843826, 472815360980,
  512077594589, 503352653787, 507715124188, 490265242584, 451003008975, 485902772183,
  56500022721023, 57621177614080, 119337334945108, 464378988259, 117038313043781, 477398501090,
  32098020831829943, 507935793897, 468673560288, 1804354416, 464294115294, 464395962852,
  455433377748, 7026982, 7026725, 119263191243875, 119337045978934, 138361779397695,
  120423301108783, 34980492390930084, 35268629198445733, 472814962887, 512077196496, 503352255694,
  507714726095, 490264844491, 451002610882, 485902374090, 56500022322930, 57621177215987,
  464090420178, 468452890579, 437915597772, 55370142887164, 56491297780221, 57612452673278,
  433773797080, 464090022085, 468452492486, 437915199679, 55370142489071, 56491297382128,
  57612452275185, 429190656970, 429190258877, 446640538574, 446640140481]

/-- The environment the analysis reaches after the first 287 statements of `flat`. -/
def envP287 : Env :=
  .node (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top)) (.leaf .top)) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top)) (.leaf .top))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.leaf .top)) (.leaf .top)) (.node (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.node (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top))) (.node (.node (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.node (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top))))

/-- The environment the analysis reaches after the first 288 statements of `flat`. -/
def envP288 : Env :=
  .node (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node
  (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.leaf .top))) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top))) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node
  (.leaf .top) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.node (.leaf .top) (.node (.leaf .top) (.leaf .top))))))) (.node (.node (.node
  (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.leaf .top))) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.node (.leaf .top) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)))
  (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)))))

/-- The environment the analysis reaches after the first 1006 statements of `flat`. -/
def envP1006 : Env :=
  .node (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))))
  (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))))) (.node (.node (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)))) (.node (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))))))) (.node (.node
  (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))))
  (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))))) (.node (.node (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)))) (.node (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))))))

/-- The environment the analysis reaches after the first 1007 statements of `flat`. -/
def envP1007 : Env :=
  .node (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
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
  (.leaf .top))))))) (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))))) (.node (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))))) (.node (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))))))

theorem envPpiece0 :
    (Ctx.mk' tvP (capOf capsP)).chain (part (flat (KemImpl.XWing.prepareProg)) 0 287)
      (.leaf .top) = (envP287, true) := by
  decide +kernel

theorem envPpiece287 :
    (Ctx.mk' tvP (capOf capsP)).chain (part (flat (KemImpl.XWing.prepareProg)) 287 288)
      (envP287) = (envP288, true) := by
  decide +kernel

theorem envPpiece288 :
    (Ctx.mk' tvP (capOf capsP)).chain (part (flat (KemImpl.XWing.prepareProg)) 288 1006)
      (envP288) = (envP1006, true) := by
  decide +kernel

theorem envPpiece1006 :
    (Ctx.mk' tvP (capOf capsP)).chain (part (flat (KemImpl.XWing.prepareProg)) 1006 1007)
      (envP1006) = (envP1007, true) := by
  decide +kernel

/-- The analysis passes through every statement of preparation. -/
theorem prepare_chain :
    (Ctx.mk' tvP (capOf capsP)).chain (flat (KemImpl.XWing.prepareProg)) (.leaf .top) =
      (envP1007, true) := by
  have h := envPpiece0
  have h := Ctx.chain_part _ (by decide) (by decide) h envPpiece287
  have h := Ctx.chain_part _ (by decide) (by decide) h envPpiece288
  have h := Ctx.chain_part _ (by decide) (by decide) h envPpiece1006
  exact Ctx.chain_full _ (by decide +kernel) h

/-- The environments' trees have a slot for each variable of `tvP`. -/
theorem tvP_depth : tvP.length ≤ 2 ^ depthFor tvP.length 0 64 := by decide +kernel

end WasmProof.XWing
