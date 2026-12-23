import WasmProof.BoundSplit
import KemImpl.XWing

/-!
# X-Wing decapsulation: every store within capacity

`capsD` is the list of capacities `emit-wasm` gives the arrays of X-Wing's decapsulation program:
for each array, the size its run of the IR reaches on the test input of `WasmEmit/Entries.lean`
(`capacities` in `WasmEmit/Harness.lean`), as written to `xwing_decaps.layout.json`. `decaps_chain`
says that the interval analysis of `WasmProof/Bound.lean` passes on the program with these
capacities, so that every store of every run lands below its array's capacity
(`Bound.fits_of_chain`).

The analysis runs in pieces (`WasmProof/BoundSplit.lean`). `envD…` are the environments it reaches
at the cuts, written out as literals, and each piece is checked by `decide +kernel` in a declaration
of its own, one after the other (`Elab.async false`), so that the kernel frees what it computed for
one piece before the next. The variables the analysis follows are the list `tvD`, which is what
`relevant` gives; the kernel does not compute it again, since the analysis is sound for any list.
-/

set_option Elab.async false

namespace WasmProof.XWing

open CT WasmProof.Bound

/-- The capacities `emit-wasm` gives the arrays of decapsulation, in words. -/
def capsD : List (Arr × Nat) :=
  [("sk", 32), ("ct", 1120), ("ss", 32), ("MdDS", 768), ("MdDU", 768), ("MdDW", 256), ("MdDX", 256),
   ("MdEA", 2304), ("MdEE", 1024), ("MdEM", 256), ("MdET", 768), ("MdEU", 768), ("MdEW", 256),
   ("MdEY", 768), ("MdEaB", 34), ("MdEaC", 168), ("MdEaS", 25), ("MdEaW", 560), ("MdEahfK", 24),
   ("MdEqO", 128), ("MdEqP", 33), ("MdErO", 128), ("MdErP", 33), ("MdG", 128), ("MdHS", 24),
   ("MdZ", 128), ("Mdc2", 1088), ("Mdgi", 64), ("Mdgo", 64), ("Mdji", 1120), ("Mdkb", 32),
   ("MkG", 128), ("MkHS", 24), ("MkKA", 2304), ("MkKT", 768), ("MkKV", 1536), ("MkKaB", 34),
   ("MkKaC", 168), ("MkKaS", 25), ("MkKaW", 560), ("MkKahfK", 24), ("MkKrO", 128), ("MkKrP", 33),
   ("MkZ", 128), ("Mkgi", 33), ("Mkgo", 64), ("WHS", 24), ("Wbase", 32), ("Wcin", 134),
   ("WctM", 1088), ("WctX", 32), ("WdkM", 2400), ("WekM", 1184), ("Wexp", 96), ("WpkXs", 32),
   ("WskX", 32), ("WssM", 32), ("WssX", 32), ("Xd_ks", 32), ("Xk_ks", 32)]

/-- The variables the analysis of decapsulation follows, as their `key`s: what `relevant` gives
(by `#eval`). -/
def tvD : List Nat :=
  [6557700, 7086092, 1805939592, 1685334118, 1821130862, 119337046377027, 120423301506876,
  472815360980, 512077594589, 503352653787, 507715124188, 490265242584, 451003008975, 485902772183,
  56500022721023, 57621177614080, 119337334945108, 464378988259, 117038313043781, 477398501090,
  32098020831829943, 507935793897, 468673560288, 1804354416, 464294115294, 464395962852,
  455433377748, 7026982, 7026725, 119263191243875, 7030580, 1803890274, 455415939013, 464395498710,
  477398036948, 32098020831365801, 507935329755, 468673096146, 464293651152, 455432913606,
  1805937793, 1685332319, 1821129063, 1803956323, 455416005062, 119337045978934, 120423301108783,
  472814962887, 512077196496, 503352255694, 507714726095, 490264844491, 451002610882, 485902374090,
  56500022322930, 57621177215987, 119337334547015, 464378590166, 117038312645688, 119337317572422,
  464361615573, 117038295671095, 477398102997, 32098020831431850, 507935395804, 468673162195,
  464293717201, 464395564759, 455432979655, 1807192724, 119263191242076, 464090420178, 468452890579,
  437915597772, 55370142887164, 56491297780221, 57612452673278, 433773797080, 433773332938,
  464090022085, 468452492486, 437915199679, 55370142489071, 56491297382128, 57612452275185,
  433773398987, 429190656970, 429190258877, 446640538574, 446640140481]

/-- The environment the analysis reaches after the first 383 statements of `flat`. -/
def envD383 : Env :=
  .node (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top)) (.leaf .top)) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top)) (.leaf .top))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top))) (.node (.node (.node (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.node (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top))) (.node (.node (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.leaf .top)))

/-- The environment the analysis reaches after the first 384 statements of `flat`. -/
def envD384 : Env :=
  .node (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top)) (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.leaf .top)) (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top)))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top)) (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))) (.node
  (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top))))) (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.leaf .top)) (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))
  (.leaf .top))) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))
  (.node (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)))) (.node (.node (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top)) (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)) (.leaf .top))) (.node (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)) (.leaf .top)) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)) (.leaf .top)))))

/-- The environment the analysis reaches after the first 1523 statements of `flat`. -/
def envD1523 : Env :=
  .node (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top))))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf ⟨6, 6⟩) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)))
  (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)))))) (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.leaf .top))))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf ⟨128, 128⟩) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)))
  (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))) (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)) (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top))))))

/-- The environment the analysis reaches after the first 1524 statements of `flat`. -/
def envD1524 : Env :=
  .node (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))))) (.node (.node (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf ⟨6, 6⟩) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)))) (.node
  (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)))))) (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))
  (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top)))) (.node (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.leaf .top))))) (.node (.node (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf ⟨128, 128⟩) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top))
  (.leaf .top)))) (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.leaf .top))))))

/-- The environment the analysis reaches after the first 2287 statements of `flat`. -/
def envD2287 : Env :=
  .node (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))))) (.node (.node (.node (.node
  (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf ⟨6, 6⟩) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))))) (.node (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf ⟨6, 6⟩)
  (.leaf .top))))))) (.node (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))))) (.node (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))))) (.node (.node (.node (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf ⟨128, 128⟩) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top)
  (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top)))
  (.node (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))))) (.node (.node (.node
  (.node (.leaf .top) (.leaf .top)) (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top)
  (.leaf .top)) (.node (.leaf .top) (.leaf .top)))) (.node (.node (.node (.leaf .top) (.leaf .top))
  (.node (.leaf .top) (.leaf .top))) (.node (.node (.leaf .top) (.leaf .top)) (.node
  (.leaf ⟨128, 128⟩) (.leaf .top)))))))

theorem envDpiece0 :
    (Ctx.mk' tvD (capOf capsD)).chain (part (flat (KemImpl.XWing.decapsProg)) 0 383)
      (.leaf .top) = (envD383, true) := by
  decide +kernel

theorem envDpiece383 :
    (Ctx.mk' tvD (capOf capsD)).chain (part (flat (KemImpl.XWing.decapsProg)) 383 384)
      (envD383) = (envD384, true) := by
  decide +kernel

theorem envDpiece384 :
    (Ctx.mk' tvD (capOf capsD)).chain (part (flat (KemImpl.XWing.decapsProg)) 384 1523)
      (envD384) = (envD1523, true) := by
  decide +kernel

theorem envDpiece1523 :
    (Ctx.mk' tvD (capOf capsD)).chain (part (flat (KemImpl.XWing.decapsProg)) 1523 1524)
      (envD1523) = (envD1524, true) := by
  decide +kernel

theorem envDpiece1524 :
    (Ctx.mk' tvD (capOf capsD)).chain (part (flat (KemImpl.XWing.decapsProg)) 1524 2287)
      (envD1524) = (envD2287, true) := by
  decide +kernel

/-- The analysis passes through every statement of decapsulation. -/
theorem decaps_chain :
    (Ctx.mk' tvD (capOf capsD)).chain (flat (KemImpl.XWing.decapsProg)) (.leaf .top) =
      (envD2287, true) := by
  have h := envDpiece0
  have h := Ctx.chain_part _ (by decide) (by decide) h envDpiece383
  have h := Ctx.chain_part _ (by decide) (by decide) h envDpiece384
  have h := Ctx.chain_part _ (by decide) (by decide) h envDpiece1523
  have h := Ctx.chain_part _ (by decide) (by decide) h envDpiece1524
  exact Ctx.chain_full _ (by decide +kernel) h

/-- The environments' trees have a slot for each variable of `tvD`. -/
theorem tvD_depth : tvD.length ≤ 2 ^ depthFor tvD.length 0 64 := by decide +kernel

end WasmProof.XWing
