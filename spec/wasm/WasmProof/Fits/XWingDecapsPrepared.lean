import WasmProof.BoundSplit
import KemImpl.XWingPrepared

/-!
# X-Wing decapsulation with a prepared key: every store within capacity

`capsDP` is the list of capacities `emit-wasm` gives the arrays of X-Wing's decapsulation program
with a prepared key (`decapsPreparedProg`, PLAN 16.1): for each array, the size its run of the IR
reaches on the test input of `WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as
written to `xwing_decaps_prepared.layout.json`. `decapsPrepared_chain` says that the interval
analysis of `WasmProof/Bound.lean` passes on the program with these capacities, so that every store
of every run lands below its array's capacity (`Bound.fits_of_chain`).

The analysis runs in pieces (`WasmProof/BoundSplit.lean`), as for X-Wing's other programs. `envDP…`
are the environments it reaches at the cuts, written out as literals, and each piece is checked by
`decide +kernel` in a declaration of its own, one after the other (`Elab.async false`), so that the
kernel frees what it computed for one piece before the next. The program samples no matrix, so it
has no heavy loop; it runs in two pieces. The variables the analysis follows are the list `tvDP`,
which is what `relevant` gives (by `#eval`); the kernel does not compute it again, since the
analysis is sound for any list.
-/

set_option Elab.async false

namespace WasmProof.XWing

open CT WasmProof.Bound

/-- The capacities `emit-wasm` gives the arrays of decapsulation with a prepared key, in words. -/
def capsDP : List (Arr × Nat) :=
  [("WekM", 1184), ("WdkM", 2400), ("WskX", 32), ("WpkXs", 32), ("MdEA", 2304), ("ct", 1120),
   ("ss", 32), ("MdDS", 768), ("MdDU", 768), ("MdDW", 256), ("MdDX", 256), ("MdEE", 1024),
   ("MdEM", 256), ("MdET", 768), ("MdEU", 768), ("MdEW", 256), ("MdEY", 768), ("MdEqO", 128),
   ("MdEqP", 33), ("MdErO", 128), ("MdErP", 33), ("MdG", 128), ("MdHS", 25), ("MdHfRC", 24),
   ("MdZ", 128), ("Mdc2", 1088), ("Mdgi", 64), ("Mdgo", 64), ("Mdji", 1120), ("Mdkb", 32),
   ("WHS", 25), ("WHfRC", 24), ("Wcin", 134), ("WctM", 1088), ("WctX", 32), ("WssM", 32),
   ("WssX", 32), ("Xd_ks", 32)]

/-- The variables the analysis of decapsulation with a prepared key follows, as their `key`s: what
`relevant` gives (by `#eval`). -/
def tvDP : List Nat :=
  [7030580, 1803890274, 455415939013, 464395498710, 477398036948, 32098020831365801, 507935329755,
  468673096146, 464293651152, 455432913606, 1805937793, 2092722551, 1685332319, 1821129063,
  1803956323, 455416005062, 119337334547015, 464378590166, 117038312645688, 119337317572422,
  464361615573, 117038295671095, 477398102997, 32098020831431850, 507935395804, 468673162195,
  464293717201, 464395564759, 455432979655, 1807192724, 119263191242076, 7026982, 8142876, 6557700,
  7086092, 433773332938, 433773398987]

/-- The environment the analysis reaches after the first 367 statements of `flat`. -/
def envDP367 : Env :=
  .node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node
  (.node (.node (.leaf ⟨6, 6⟩) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))))) (.node (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf ⟨6, 6⟩) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))) (.node (.node (.node (.leaf ⟨128, 128⟩) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))))
  (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf ⟨128, 128⟩) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)))))

/-- The environment the analysis reaches after the first 992 statements of `flat`. -/
def envDP992 : Env :=
  .node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node
  (.node (.node (.leaf ⟨6, 6⟩) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))))) (.node (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf ⟨6, 6⟩) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))) (.node (.node (.node (.leaf ⟨128, 128⟩) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))))
  (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf ⟨128, 128⟩) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top))))))

theorem envDPpiece0 :
    (Ctx.mk' tvDP (capOf capsDP)).chain (part (flat (KemImpl.XWing.decapsPreparedProg)) 0 367)
      (.leaf .top) = (envDP367, true) := by
  decide +kernel

theorem envDPpiece367 :
    (Ctx.mk' tvDP (capOf capsDP)).chain (part (flat (KemImpl.XWing.decapsPreparedProg)) 367 992)
      (envDP367) = (envDP992, true) := by
  decide +kernel

/-- The analysis passes through every statement of decapsulation with a prepared key. -/
theorem decapsPrepared_chain :
    (Ctx.mk' tvDP (capOf capsDP)).chain (flat (KemImpl.XWing.decapsPreparedProg)) (.leaf .top) =
      (envDP992, true) := by
  have h := envDPpiece0
  have h := Ctx.chain_part _ (by decide) (by decide) h envDPpiece367
  exact Ctx.chain_full _ (by decide +kernel) h

/-- The environments' trees have a slot for each variable of `tvDP`. -/
theorem tvDP_depth : tvDP.length ≤ 2 ^ depthFor tvDP.length 0 64 := by decide +kernel

end WasmProof.XWing
