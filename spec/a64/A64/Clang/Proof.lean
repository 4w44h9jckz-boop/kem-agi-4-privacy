import A64.Clang.Code
import A64.Clang.Steps
import A64.Proof.Machine
import KemImpl.Correct.KpkePrf

/-!
# clang's `cmov32` on the model (PLAN 13.6)

The theorems are about the 15 words in `A64.Clang.words`, not about clang. A `Call` says where
the code, the three arrays and the return address are; `Entry` is the machine at the call as
the AAPCS64 leaves it: `x0`, `x1` and `x2` point at `c`, `r` and `x`, `x30` holds the return
address, and `PSTATE.DIT` is set.

* `cmov32_run`: the code runs to the return address and halts; each `r[j]` becomes
  `out c r[j] x[j]`, nothing outside `r` changes, and the trace is `trace A`.
* `cmov32_unique`: every run from the call that stops is that run.
* `cmov32_ct`: two calls with the same addresses give the same trace, whatever `c`, `r` and
  `x` hold, and the trace has no effect of unknown timing: `trace A` depends on the addresses
  only.
* `cmov32_ir`: for `c ∈ {0, 1}`, the case ML-KEM uses, `r` ends as in the IR's `run cmov32`.
-/

namespace A64.Clang

open Arm64 AsmCore CT A64.Proof

/-- Where the code, the arrays and the return address are. -/
structure Call where
  /-- Address of the first instruction. -/
  cb : BitVec 64
  /-- Return address, in `x30`. -/
  ret : BitVec 64
  /-- `c`, one word, in `x0`. -/
  c : BitVec 64
  /-- `r`, 32 words, in `x1`. -/
  r : BitVec 64
  /-- `x`, 32 words, in `x2`. -/
  x : BitVec 64

namespace Call

def pcAt (A : Call) (k : Nat) : BitVec 64 := A.cb + BitVec.ofNat 64 (4 * k)
def rAt (A : Call) (j : Nat) : BitVec 64 := A.r + BitVec.ofNat 64 (8 * j)
def xAt (A : Call) (j : Nat) : BitVec 64 := A.x + BitVec.ofNat 64 (8 * j)

end Call

/-- What the caller provides in memory `m`: the code fetches back as `insts`, `r` is mapped
read-write and apart from the code and from `x`, `c` and `x` are readable, nothing wraps, and
nothing executable sits at the return address. -/
structure Call.WF (A : Call) (m : Mem LinuxVmMeta) : Prop where
  fetch : ∀ k (h : k < insts.size),
    CpuProgram.fetchMem (default : Program) m (A.pcAt k) = some insts[k]
  code_nowrap : A.cb.toNat + 4 * insts.size ≤ 2 ^ 64
  r_nowrap : A.r.toNat + 256 ≤ 2 ^ 64
  x_nowrap : A.x.toNat + 256 ≤ 2 ^ 64
  r_code : A.r.toNat + 256 ≤ A.cb.toNat ∨ A.cb.toNat + 4 * insts.size ≤ A.r.toNat
  r_x : A.r.toNat + 256 ≤ A.x.toNat ∨ A.x.toNat + 256 ≤ A.r.toNat
  r_perm : ∀ j, j < 256 → m.perm (A.r + BitVec.ofNat 64 j) = some Perm.rw
  r_meta : ∀ j, j < 256 → m.metaReadable (A.r + BitVec.ofNat 64 j) = true
  c_read : m.canRead A.c 8 = true
  x_read : ∀ j, j < 32 → m.canRead (A.xAt j) 8 = true
  ret_halts : A.ret.toNat % 4 ≠ 0 ∨ m.canExec A.ret 4 = false

/-- The machine at the call. -/
structure Entry (A : Call) (s : Arm64.State) : Prop where
  running : s.status = .Running
  dit : s.dit = true
  pc : s.pc = A.cb
  x0 : R s 0 = A.c
  x1 : R s 1 = A.r
  x2 : R s 2 = A.x
  x30 : R s 30 = A.ret
  wf : A.WF s.mem

/-- What `cmov32` leaves in `r[j]`: the IR's `select` with the mask `0 - c`. -/
def out (c r y : BitVec 64) : BitVec 64 := r ^^^ ((0 - c) &&& (y ^^^ r))

/-- One pass through the loop, `i` counting from 0: instructions 3 to 13. -/
def iter (A : Call) (i : Nat) : List Effect :=
  [.pc (A.pcAt 3), .pc (A.pcAt 4), .pc (A.pcAt 5), .pc (A.pcAt 6),
   .pc (A.pcAt 7), .memRead (A.xAt i) 8, .pc (A.pcAt 8), .memRead (A.rAt i) 8,
   .pc (A.pcAt 9), .pc (A.pcAt 10), .pc (A.pcAt 11),
   .pc (A.pcAt 12), .memWrite (A.rAt i) 8, .pc (A.pcAt 13), .branch (i + 1 != 32)]

/-- The trace of a call: it depends on the addresses only. -/
def trace (A : Call) : List Effect :=
  [.pc (A.pcAt 0), .memRead A.c 8, .pc (A.pcAt 1), .pc (A.pcAt 2)] ++
    (List.range 32).flatMap (iter A) ++ [.pc (A.pcAt 14), .pc A.ret]

/-! ## The run, instruction by instruction

`Keep A s0 s` is what holds between any two instructions of the call from `s0`: the machine
runs with `PSTATE.DIT` set, `x1`, `x2`, `x13` to `x30` and `sp` are as at the call, and memory
is as at the call outside `r`, with the same permissions and nothing made unreadable.
`Loop A s0 i s` adds what holds at the loop head before pass `i`: `x8 = i`, `x9` is the mask,
the first `i` words of `r` are done and the others untouched. -/

theorem insts_size : insts.size = 15 := rfl

/-- What holds between any two instructions of the call from `s0`. -/
structure Keep (A : Call) (s0 s : Arm64.State) : Prop where
  running : s.status = .Running
  dit : s.dit = true
  x1 : R s 1 = A.r
  x2 : R s 2 = A.x
  hi : ∀ j, 13 ≤ j → j < 31 → R s j = R s0 j
  sp : s.readReg64 .sp = s0.readReg64 .sp
  perm : ∀ a, s.mem.perm a = s0.mem.perm a
  readable : ∀ a, s0.mem.metaReadable a = true → s.mem.metaReadable a = true
  out : ∀ a, 256 ≤ (a - A.r).toNat → s.mem.read8 a = s0.mem.read8 a

/-- What holds at the loop head (instruction 3) before pass `i`. -/
structure Loop (A : Call) (s0 : Arm64.State) (i : Nat) (s : Arm64.State) : Prop where
  keep : Keep A s0 s
  x8 : R s 8 = BitVec.ofNat 64 i
  x9 : R s 9 = 0 - s0.mem.read64 A.c
  done : ∀ j, j < i → s.mem.read64 (A.rAt j) =
    out (s0.mem.read64 A.c) (s0.mem.read64 (A.rAt j)) (s0.mem.read64 (A.xAt j))
  todo : ∀ j, i ≤ j → j < 32 → s.mem.read64 (A.rAt j) = s0.mem.read64 (A.rAt j)

/-! ### Addresses -/

namespace Call

theorem pcAt_add4 (A : Call) (k : Nat) : A.pcAt k + 4#64 = A.pcAt (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [Call.pcAt, BitVec.toNat_add]
  omega

/-- The offset of `b.ne` goes back from instruction 13 to 3. (`omega` on the 64-bit offset is
slow for the kernel, so the constant is added to `40` instead.) -/
theorem pcAt_back (A : Call) : A.pcAt 13 + 0xffffffffffffffd8#64 = A.pcAt 3 := by
  have h1 : A.pcAt 13 = A.pcAt 3 + 40#64 := by
    simp only [Call.pcAt, BitVec.add_assoc]
    rfl
  have h2 : 40#64 + 0xffffffffffffffd8#64 = 0#64 := by decide
  rw [h1, BitVec.add_assoc, h2, BitVec.add_zero]

theorem pcAt_zero (A : Call) : A.pcAt 0 = A.cb := by
  simp [Call.pcAt]

theorem xAt_eq (A : Call) (i : Nat) : A.x + BitVec.ofNat 64 i <<< 3 = A.xAt i := by
  apply BitVec.eq_of_toNat_eq
  simp [Call.xAt, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem rAt_eq (A : Call) (i : Nat) : A.r + BitVec.ofNat 64 i <<< 3 = A.rAt i := by
  apply BitVec.eq_of_toNat_eq
  simp [Call.rAt, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem rAt_add (A : Call) (i t : Nat) :
    A.rAt i + BitVec.ofNat 64 t = A.r + BitVec.ofNat 64 (8 * i + t) := by
  apply BitVec.eq_of_toNat_eq
  simp [Call.rAt, BitVec.toNat_add]
  omega

theorem rAt_sub (A : Call) {i t : Nat} (hi : i < 32) (ht : t < 8) :
    (A.rAt i + BitVec.ofNat 64 t - A.r).toNat = 8 * i + t := by
  simp [Call.rAt, BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem rAt_apart (A : Call) {i j : Nat} (hi : i < 32) (hj : j < 32) (h : i ≠ j) :
    8 ≤ (A.rAt j - A.rAt i).toNat := by
  simp [Call.rAt, BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem WF.code_out {A : Call} {m : Mem LinuxVmMeta} (hw : A.WF m) {k t : Nat} (hk : k < 15)
    (ht : t < 4) : 256 ≤ (A.pcAt k + BitVec.ofNat 64 t - A.r).toNat := by
  have h1 := hw.code_nowrap
  have h2 := hw.r_nowrap
  have h3 := hw.r_code
  rw [insts_size] at h1 h3
  simp [Call.pcAt, BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem WF.x_out {A : Call} {m : Mem LinuxVmMeta} (hw : A.WF m) {j t : Nat} (hj : j < 32)
    (ht : t < 8) : 256 ≤ (A.xAt j + BitVec.ofNat 64 t - A.r).toNat := by
  have h1 := hw.x_nowrap
  have h2 := hw.r_nowrap
  have h3 := hw.r_x
  simp [Call.xAt, BitVec.toNat_add, BitVec.toNat_sub]
  omega

end Call

/-! ### What every instruction keeps -/

namespace Keep

variable {A : Call} {s0 s : Arm64.State}

theorem entry (h : Entry A s0) : Keep A s0 s0 :=
  ⟨h.running, h.dit, h.x1, h.x2, fun _ _ _ => rfl, rfl, fun _ => rfl, fun _ h => h,
    fun _ _ => rfl⟩

theorem fetch (prog : Program) (hE : Entry A s0) (hK : Keep A s0 s) {k : Nat}
    (hk : k < insts.size) : CpuProgram.fetchMem prog s.mem (A.pcAt k) = some insts[k] := by
  have hk' : k < 15 := hk
  rw [← hE.wf.fetch k hk]
  have hx : s.mem.canExec (A.pcAt k) 4 = s0.mem.canExec (A.pcAt k) 4 :=
    allPerm_congr hK.perm _ _ _
  have h (t : Nat) (ht : t < 4) := hK.out _ (hE.wf.code_out hk' ht)
  have hr : s.mem.read32 (A.pcAt k) = s0.mem.read32 (A.pcAt k) := by
    simp only [Mem.read32, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  unfold CpuProgram.fetchMem
  rw [hx, hr]

theorem ret_none (prog : Program) (hE : Entry A s0) (hK : Keep A s0 s) :
    CpuProgram.fetchMem prog s.mem A.ret = none := by
  unfold CpuProgram.fetchMem
  rcases hE.wf.ret_halts with h1 | h1
  · simp [h1]
  · have hx : s.mem.canExec A.ret 4 = s0.mem.canExec A.ret 4 := allPerm_congr hK.perm _ _ _
    simp [hx, h1]

theorem canRead_of (hK : Keep A s0 s) {a : BitVec 64} {n : Nat}
    (h : s0.mem.canRead a n = true) : s.mem.canRead a n = true := by
  simp only [Mem.canRead, Bool.and_eq_true, allMetaReadable_iff] at h ⊢
  refine ⟨?_, fun t ht => hK.readable _ (h.2 t ht)⟩
  rw [allPerm_congr hK.perm]
  exact h.1

theorem canRead_r (hE : Entry A s0) (hK : Keep A s0 s) {i : Nat} (hi : i < 32) :
    s.mem.canRead (A.rAt i) 8 = true := by
  simp only [Mem.canRead, Bool.and_eq_true, allPerm_iff, allMetaReadable_iff]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [hK.perm, A.rAt_add, hE.wf.r_perm _ (by omega)]
    rfl
  · rw [A.rAt_add]
    exact hK.readable _ (hE.wf.r_meta _ (by omega))

theorem canWrite_r (hE : Entry A s0) (hK : Keep A s0 s) {i : Nat} (hi : i < 32) :
    s.mem.canWrite (A.rAt i) 8 = true := by
  simp only [Mem.canWrite, allPerm_iff]
  intro t ht
  rw [hK.perm, A.rAt_add, hE.wf.r_perm _ (by omega)]
  rfl

theorem read64_x (hE : Entry A s0) (hK : Keep A s0 s) {j : Nat} (hj : j < 32) :
    s.mem.read64 (A.xAt j) = s0.mem.read64 (A.xAt j) := by
  have h (t : Nat) (ht : t < 8) := hK.out _ (hE.wf.x_out hj ht)
  simp only [Mem.read64, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- A store of 8 bytes at `r[i]` keeps `Keep`. -/
theorem write (hK : Keep A s0 s) {i : Nat} (hi : i < 32) (v : BitVec 64) :
    Keep A s0 ((s.setMem (s.mem.write64 (A.rAt i) v)).advancePC) := by
  refine ⟨hK.running, hK.dit, hK.x1, hK.x2, hK.hi, hK.sp, fun a => ?_, fun a ha => ?_,
    fun a ha => ?_⟩
  · show (s.mem.write64 (A.rAt i) v).perm a = _
    rw [perm_write64, hK.perm]
  · exact metaReadable_write64 _ _ _ _ (hK.readable a ha)
  · show (s.mem.write64 (A.rAt i) v).read8 a = _
    rw [read8_write64_ne, hK.out a ha]
    intro t ht he
    rw [he, A.rAt_sub hi ht] at ha
    omega

end Keep

/-! ### One instruction

Each lemma runs the instruction at `k` from a state where `Keep` holds, and says what changed:
the trace, `pc`, memory, flags and registers `x0` to `x30`. -/

section Steps

variable {prog : Program} {A : Call} {s0 s : Arm64.State}

/-- An instruction that writes `x n`, for `3 ≤ n < 13`, and moves on. -/
theorem cstep_w (hE : Entry A s0) (hK : Keep A s0 s) {k : Nat} (hk : k < insts.size)
    (hpc : s.pc = A.pcAt k) {n : Nat} {v : BitVec 64} {eff : List Effect} (hn : 3 ≤ n)
    (hn' : n < 13) (hsvc : insts[k] ≠ .system false 0#16)
    (hex : execInstPure insts[k] s = (s.writeReg64 (x n) v).advancePC)
    (heff : instEffects s ((s.writeReg64 (x n) v).advancePC) insts[k] = eff) :
    ∃ s', Run prog s s' (.pc (A.pcAt k) :: eff) ∧ Keep A s0 s' ∧ s'.pc = A.pcAt (k + 1) ∧
      s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      ∀ j, j < 31 → R s' j = if j = n then v else R s j := by
  have hf : CpuProgram.fetchMem prog s.mem s.pc = some insts[k] := by
    rw [hpc]; exact hK.fetch prog hE hk
  have hr := run_one hK.running hf hsvc
  rw [hex, heff, hpc] at hr
  have hR (j : Nat) (hj : j < 31) := R_write_adv s (n := n) (by omega) hj v
  refine ⟨_, hr, ⟨hK.running, hK.dit, ?_, ?_, ?_, hK.sp, hK.perm, hK.readable, hK.out⟩, ?_, rfl,
    rfl, hR⟩
  · rw [hR 1 (by omega), ite_eq_right (by omega)]; exact hK.x1
  · rw [hR 2 (by omega), ite_eq_right (by omega)]; exact hK.x2
  · intro j hj1 hj2
    rw [hR j hj2, ite_eq_right (by omega)]
    exact hK.hi j hj1 hj2
  · show s.pc + 4#64 = _
    rw [hpc, A.pcAt_add4]

/-- An instruction that only moves `pc` to `p`. -/
theorem cstep_pc (hE : Entry A s0) (hK : Keep A s0 s) {k : Nat} (hk : k < insts.size)
    (hpc : s.pc = A.pcAt k) {p : BitVec 64} {eff : List Effect}
    (hsvc : insts[k] ≠ .system false 0#16) (hex : execInstPure insts[k] s = s.setPC p)
    (heff : instEffects s (s.setPC p) insts[k] = eff) :
    ∃ s', Run prog s s' (.pc (A.pcAt k) :: eff) ∧ Keep A s0 s' ∧ s'.pc = p ∧ s'.mem = s.mem ∧
      s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  have hf : CpuProgram.fetchMem prog s.mem s.pc = some insts[k] := by
    rw [hpc]; exact hK.fetch prog hE hk
  have hr := run_one hK.running hf hsvc
  rw [hex, heff, hpc] at hr
  exact ⟨_, hr, ⟨hK.running, hK.dit, hK.x1, hK.x2, hK.hi, hK.sp, hK.perm, hK.readable, hK.out⟩,
    rfl, rfl, rfl, fun _ _ => rfl⟩

theorem cstep_alu (hE : Entry A s0) (hK : Keep A s0 s) {k : Nat} (hk : k < insts.size)
    (hpc : s.pc = A.pcAt k) {i : Instr} {n : Nat} {v : BitVec 64} (hC : insts[k] = i)
    (halu : Alu s i n v) (hz : aluEff s i = []) (hn : 3 ≤ n) (hn' : n < 13) :
    ∃ s', Run prog s s' [.pc (A.pcAt k)] ∧ Keep A s0 s' ∧ s'.pc = A.pcAt (k + 1) ∧
      s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      ∀ j, j < 31 → R s' j = if j = n then v else R s j :=
  cstep_w hE hK hk hpc hn hn' (by rw [hC]; exact alu_not_svc halu)
    (by rw [hC]; exact alu_exec halu) (by rw [hC, alu_eff halu hK.dit, hz])

theorem cstep_lsl (hE : Entry A s0) (hK : Keep A s0 s) {k : Nat} (hk : k < insts.size)
    (hpc : s.pc = A.pcAt k) {n m : Nat}
    (hC : insts[k] = .bitfield .W64 .UBFM (x n) (x m) 61 60) (hn : 3 ≤ n) (hn' : n < 13) :
    ∃ s', Run prog s s' [.pc (A.pcAt k)] ∧ Keep A s0 s' ∧ s'.pc = A.pcAt (k + 1) ∧
      s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      ∀ j, j < 31 → R s' j = if j = n then R s m <<< 3 else R s j :=
  cstep_w hE hK hk hpc hn hn' (by rw [hC]; nofun) (by rw [hC]; exact exec_lsl3 s n m)
    (by rw [hC]; exact eff_lsl3 _ _ n m hK.dit)

theorem cstep_ldr (hE : Entry A s0) (hK : Keep A s0 s) {k : Nat} (hk : k < insts.size)
    (hpc : s.pc = A.pcAt k) {n b m : Nat}
    (hC : insts[k] = .ldr .W64 .X64 false (x n) (.RegOffset (x b) (x m) .UXTX 0))
    (hcan : s.mem.canRead (R s b + R s m) 8 = true) (hn : 3 ≤ n) (hn' : n < 13) :
    ∃ s', Run prog s s' [.pc (A.pcAt k), .memRead (R s b + R s m) 8] ∧ Keep A s0 s' ∧
      s'.pc = A.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      ∀ j, j < 31 → R s' j = if j = n then s.mem.read64 (R s b + R s m) else R s j :=
  cstep_w hE hK hk hpc hn hn' (by rw [hC]; nofun) (by rw [hC]; exact exec_ldr_reg0 s n b m hcan)
    (by rw [hC]; exact eff_ldr_reg0 _ _ n b m hK.dit hcan)

theorem cstep_ldr_off (hE : Entry A s0) (hK : Keep A s0 s) {k : Nat} (hk : k < insts.size)
    (hpc : s.pc = A.pcAt k) {n b : Nat} {off : BitVec 64}
    (hC : insts[k] = .ldr .W64 .X64 false (x n) (.Offset (x b) off))
    (hcan : s.mem.canRead (R s b + off) 8 = true) (hn : 3 ≤ n) (hn' : n < 13) :
    ∃ s', Run prog s s' [.pc (A.pcAt k), .memRead (R s b + off) 8] ∧ Keep A s0 s' ∧
      s'.pc = A.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      ∀ j, j < 31 → R s' j = if j = n then s.mem.read64 (R s b + off) else R s j :=
  cstep_w hE hK hk hpc hn hn' (by rw [hC]; nofun)
    (by rw [hC]; exact exec_ldr_offset s n b off hcan)
    (by rw [hC]; exact eff_ldr_offset _ _ n b off hK.dit hcan)

theorem cstep_cmp (hE : Entry A s0) (hK : Keep A s0 s) {k : Nat} (hk : k < insts.size)
    (hpc : s.pc = A.pcAt k) {m : Nat} {imm : BitVec 12}
    (hC : insts[k] = .addSubImm .W64 .SUBS .xzr (x m) imm false) :
    ∃ s', Run prog s s' [.pc (A.pcAt k)] ∧ Keep A s0 s' ∧ s'.pc = A.pcAt (k + 1) ∧
      s'.mem = s.mem ∧ ConditionHolds .NE s'.pstate = !(R s m == imm.zeroExtend 64) ∧
      ∀ j, j < 31 → R s' j = R s j := by
  have hf : CpuProgram.fetchMem prog s.mem s.pc = some insts[k] := by
    rw [hpc]; exact hK.fetch prog hE hk
  have hr := run_one hK.running hf (by rw [hC]; nofun)
  rw [hC, exec_cmp_imm, eff_cmp_imm _ _ _ _ hK.dit, hpc] at hr
  refine ⟨_, hr, ⟨hK.running, hK.dit, hK.x1, hK.x2, hK.hi, hK.sp, hK.perm, hK.readable, hK.out⟩,
    ?_, rfl, ne_awc _ _, fun _ _ => rfl⟩
  show s.pc + 4#64 = _
  rw [hpc, A.pcAt_add4]

/-- `str xt, [x1, xm]` with `xm = 8 i`: the store to `r[i]`. -/
theorem cstep_str (hE : Entry A s0) (hK : Keep A s0 s) {k : Nat} (hk : k < insts.size)
    (hpc : s.pc = A.pcAt k) {t m i : Nat}
    (hC : insts[k] = .str .X64 (x t) (.RegOffset (x 1) (x m) .UXTX 0))
    (hm : R s m = BitVec.ofNat 64 i <<< 3) (hi : i < 32) :
    ∃ s', Run prog s s' [.pc (A.pcAt k), .memWrite (A.rAt i) 8] ∧ Keep A s0 s' ∧
      s'.pc = A.pcAt (k + 1) ∧ s'.mem = s.mem.write64 (A.rAt i) (R s t) ∧
      s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  have ha : R s 1 + R s m = A.rAt i := by rw [hK.x1, hm, A.rAt_eq]
  have hcan : s.mem.canWrite (R s 1 + R s m) 8 = true := by
    rw [ha]; exact hK.canWrite_r hE hi
  have hf : CpuProgram.fetchMem prog s.mem s.pc = some insts[k] := by
    rw [hpc]; exact hK.fetch prog hE hk
  have hr := run_one hK.running hf (by rw [hC]; nofun)
  rw [hC, exec_str_reg0 s _ 1 m hcan, eff_str_reg0 _ _ _ 1 m hK.dit hcan, ha, readReg64_x,
    hpc] at hr
  refine ⟨_, hr, hK.write hi _, ?_, rfl, rfl, fun _ _ => rfl⟩
  show s.pc + 4#64 = _
  rw [hpc, A.pcAt_add4]

/-- `b.ne` back to the loop head. -/
theorem cstep_bne (hE : Entry A s0) (hK : Keep A s0 s) (hpc : s.pc = A.pcAt 13) :
    ∃ s', Run prog s s' [.pc (A.pcAt 13), .branch (ConditionHolds .NE s.pstate)] ∧
      Keep A s0 s' ∧
      s'.pc = (if ConditionHolds .NE s.pstate = true then A.pcAt 3 else A.pcAt 14) ∧
      s'.mem = s.mem ∧ ∀ j, j < 31 → R s' j = R s j := by
  have hC : insts[13] = .bCond .NE 0xffffffffffffffd8#64 := rfl
  have heff (p : BitVec 64) :
      instEffects s (s.setPC p) insts[13] = [.branch (ConditionHolds .NE s.pstate)] := by
    rw [hC]; exact eff_bcond _ _ _ _ hK.dit
  by_cases hc : ConditionHolds .NE s.pstate = true
  · obtain ⟨s', r, K, pc, m, -, o⟩ := cstep_pc (prog := prog) hE hK (k := 13) (by decide) hpc
      (by rw [hC]; nofun) (p := A.pcAt 3)
      (by rw [hC, exec_bcond, ite_eq_left hc, hpc, A.pcAt_back]) (heff _)
    exact ⟨s', r, K, by rw [pc, ite_eq_left hc], m, o⟩
  · obtain ⟨s', r, K, pc, m, -, o⟩ := cstep_pc (prog := prog) hE hK (k := 13) (by decide) hpc
      (by rw [hC]; nofun) (p := A.pcAt 14)
      (by
        rw [hC, exec_bcond, ite_eq_right hc]
        show s.setPC (s.pc + 4#64) = _
        rw [hpc, A.pcAt_add4])
      (heff _)
    exact ⟨s', r, K, by rw [pc, ite_eq_right hc], m, o⟩

/-- `ret`, then the step that finds nothing to fetch at the return address and halts. -/
theorem cstep_ret (hE : Entry A s0) (hK : Keep A s0 s) (hpc : s.pc = A.pcAt 14) :
    ∃ s', Run prog s s' [.pc (A.pcAt 14), .pc A.ret] ∧ s'.status = .Halted ∧ s'.pc = A.ret ∧
      s'.mem = s.mem ∧ (∀ j, j < 31 → R s' j = R s j) ∧
      s'.readReg64 .sp = s.readReg64 .sp := by
  have hC : insts[14] = .ret (x 30) := rfl
  obtain ⟨s1, r1, K1, pc1, m1, -, o1⟩ := cstep_pc (prog := prog) hE hK (k := 14) (by decide) hpc
    (by rw [hC]; nofun) (p := A.ret)
    (by rw [hC, exec_ret, readReg64_x, hK.hi 30 (by omega) (by omega), hE.x30])
    (hC ▸ eff_ret s (s.setPC A.ret) 30 hK.dit)
  have hf : CpuProgram.fetchMem prog s1.mem s1.pc = none := by
    rw [pc1]; exact K1.ret_none prog hE
  have r2 : Run prog s1 { s1 with status := .Halted } [.pc A.ret] :=
    pc1 ▸ run_halt K1.running hf
  exact ⟨{ s1 with status := .Halted }, r1.trans r2, rfl, pc1, m1, o1, K1.sp.trans hK.sp.symm⟩

end Steps

/-! ### The prologue, one pass of the loop, the whole loop -/

theorem ne32 {i : Nat} (hi : i < 32) :
    (!(BitVec.ofNat 64 (i + 1) == (32 : BitVec 12).zeroExtend 64)) = (i + 1 != 32) := by
  have h32 : (32 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 32 := rfl
  rw [h32]
  by_cases h : i + 1 = 32
  · rw [h]; rfl
  · have h' : BitVec.ofNat 64 (i + 1) ≠ BitVec.ofNat 64 32 := by
      intro he
      have := congrArg BitVec.toNat he
      simp at this
      omega
    rw [beq_eq_false_iff_ne.mpr h']
    simp
    omega

theorem add_one_imm (i : Nat) :
    BitVec.ofNat 64 i + (if false = true then (1 : BitVec 12).zeroExtend 64 <<< 12
      else (1 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem out_eq (c r y : BitVec 64) : ((y ^^^ r) &&& (0 - c)) ^^^ r = out c r y := by
  unfold out
  rw [BitVec.and_comm (y ^^^ r), BitVec.xor_comm ((0 - c) &&& (y ^^^ r)) r]

section Run

variable {prog : Program} {A : Call} {s0 : Arm64.State}

theorem prologue (hE : Entry A s0) :
    ∃ s', Run prog s0 s' [.pc (A.pcAt 0), .memRead A.c 8, .pc (A.pcAt 1), .pc (A.pcAt 2)] ∧
      Loop A s0 0 s' ∧ s'.pc = A.pcAt 3 := by
  have hK := Keep.entry hE
  have hpc : s0.pc = A.pcAt 0 := by rw [hE.pc, A.pcAt_zero]
  have ea : R s0 0 + 0 = A.c := by rw [hE.x0]; simp
  have hc : s0.mem.canRead (R s0 0 + 0) 8 = true := by rw [ea]; exact hE.wf.c_read
  -- 0: ldr x9, [x0]
  obtain ⟨s1, r1, K1, pc1, m1, -, o1⟩ := cstep_ldr_off (prog := prog) hE hK (k := 0)
    (by decide) hpc (n := 9) (b := 0) (off := 0) rfl hc (by omega) (by omega)
  -- 1: mov x8, xzr
  obtain ⟨s2, r2, K2, pc2, m2, -, o2⟩ := cstep_alu (prog := prog) hE K1 (k := 1) (by decide)
    pc1 rfl (Alu.orr 8 .xzr .xzr) rfl (by omega) (by omega)
  -- 2: neg x9, x9
  obtain ⟨s3, r3, K3, pc3, m3, -, o3⟩ := cstep_alu (prog := prog) hE K2 (k := 2) (by decide)
    pc2 rfl (Alu.sub 9 .xzr (x 9)) rfl (by omega) (by omega)
  rw [ea] at r1 o1
  refine ⟨s3, r1.trans (r2.trans r3),
    ⟨K3, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩, pc3⟩
  · rw [o3 8 (by omega), ite_eq_right (by omega), o2 8 (by omega), ite_eq_left rfl]
    simp
  · rw [o3 9 (by omega), ite_eq_left rfl, readReg64_xzr, readReg64_x, o2 9 (by omega),
      ite_eq_right (by omega), o1 9 (by omega), ite_eq_left rfl]
  · intro j _ _
    rw [m3, m2, m1]

/-- One pass of the loop, from the loop head with `x8 = i`. -/
theorem loop_iter (hE : Entry A s0) {i : Nat} (hi : i < 32) {s : Arm64.State}
    (hL : Loop A s0 i s) (hpc : s.pc = A.pcAt 3) :
    ∃ s', Run prog s s' (iter A i) ∧ Loop A s0 (i + 1) s' ∧
      s'.pc = if i + 1 = 32 then A.pcAt 14 else A.pcAt 3 := by
  have hK := hL.keep
  -- 3: mov x10, x8
  obtain ⟨s1, r1, K1, pc1, m1, p1, o1⟩ := cstep_alu (prog := prog) hE hK (k := 3) (by decide)
    hpc rfl (Alu.orr 10 .xzr (x 8)) rfl (by omega) (by omega)
  -- 4: add x8, x8, #1
  obtain ⟨s2, r2, K2, pc2, m2, p2, o2⟩ := cstep_alu (prog := prog) hE K1 (k := 4) (by decide)
    pc1 rfl (Alu.addImm 8 (x 8) 1 false) rfl (by omega) (by omega)
  have e8 : R s2 8 = BitVec.ofNat 64 (i + 1) := by
    rw [o2 8 (by omega), ite_eq_left rfl, readReg64_x, o1 8 (by omega), ite_eq_right (by omega),
      hL.x8, add_one_imm]
  -- 5: cmp x8, #32
  obtain ⟨s3, r3, K3, pc3, m3, f3, o3⟩ := cstep_cmp (prog := prog) hE K2 (k := 5) (by decide)
    pc2 (m := 8) (imm := 32) rfl
  -- 6: lsl x10, x10, #3
  obtain ⟨s4, r4, K4, pc4, m4, p4, o4⟩ := cstep_lsl (prog := prog) hE K3 (k := 6) (by decide)
    pc3 (n := 10) (m := 10) rfl (by omega) (by omega)
  have e10 : R s4 10 = BitVec.ofNat 64 i <<< 3 := by
    rw [o4 10 (by omega), ite_eq_left rfl, o3 10 (by omega), o2 10 (by omega),
      ite_eq_right (by omega), o1 10 (by omega), ite_eq_left rfl, readReg64_xzr, readReg64_x,
      hL.x8]
    simp
  -- 7: ldr x12, [x2, x10]
  have a7 : R s4 2 + R s4 10 = A.xAt i := by rw [K4.x2, e10, A.xAt_eq]
  have c7 : s4.mem.canRead (R s4 2 + R s4 10) 8 = true := by
    rw [a7]; exact K4.canRead_of (hE.wf.x_read i hi)
  obtain ⟨s5, r5, K5, pc5, m5, p5, o5⟩ := cstep_ldr (prog := prog) hE K4 (k := 7) (by decide)
    pc4 (n := 12) (b := 2) (m := 10) rfl c7 (by omega) (by omega)
  rw [a7] at r5 o5
  -- 8: ldr x11, [x1, x10]
  have e10' : R s5 10 = BitVec.ofNat 64 i <<< 3 := by
    rw [o5 10 (by omega), ite_eq_right (by omega), e10]
  have a8 : R s5 1 + R s5 10 = A.rAt i := by rw [K5.x1, e10', A.rAt_eq]
  have c8 : s5.mem.canRead (R s5 1 + R s5 10) 8 = true := by
    rw [a8]; exact K5.canRead_r hE hi
  obtain ⟨s6, r6, K6, pc6, m6, p6, o6⟩ := cstep_ldr (prog := prog) hE K5 (k := 8) (by decide)
    pc5 (n := 11) (b := 1) (m := 10) rfl c8 (by omega) (by omega)
  rw [a8] at r6 o6
  -- 9: eor x12, x12, x11
  obtain ⟨s7, r7, K7, pc7, m7, p7, o7⟩ := cstep_alu (prog := prog) hE K6 (k := 9) (by decide)
    pc6 rfl (Alu.eor 12 (x 12) (x 11)) rfl (by omega) (by omega)
  -- 10: and x12, x12, x9
  obtain ⟨s8, r8, K8, pc8, m8, p8, o8⟩ := cstep_alu (prog := prog) hE K7 (k := 10) (by decide)
    pc7 rfl (Alu.and 12 (x 12) (x 9)) rfl (by omega) (by omega)
  -- 11: eor x11, x12, x11
  obtain ⟨s9, r9, K9, pc9, m9, p9, o9⟩ := cstep_alu (prog := prog) hE K8 (k := 11) (by decide)
    pc8 rfl (Alu.eor 11 (x 12) (x 11)) rfl (by omega) (by omega)
  -- 12: str x11, [x1, x10]
  have e10'' : R s9 10 = BitVec.ofNat 64 i <<< 3 := by
    rw [o9 10 (by omega), ite_eq_right (by omega), o8 10 (by omega), ite_eq_right (by omega),
      o7 10 (by omega), ite_eq_right (by omega), o6 10 (by omega), ite_eq_right (by omega),
      e10']
  obtain ⟨s10, r10, K10, pc10, m10, p10, o10⟩ := cstep_str (prog := prog) hE K9 (k := 12)
    (by decide) pc9 (t := 11) (m := 10) rfl e10'' hi
  -- 13: b.ne
  obtain ⟨s11, r11, K11, pc11, m11, o11⟩ := cstep_bne (prog := prog) hE K10 pc10
  have hne : ConditionHolds .NE s10.pstate = (i + 1 != 32) := by
    rw [p10, p9, p8, p7, p6, p5, p4, f3, e8]
    exact ne32 hi
  -- what the pass computes
  have hx : s4.mem.read64 (A.xAt i) = s0.mem.read64 (A.xAt i) := by
    rw [m4, m3, m2, m1]; exact hK.read64_x hE hi
  have hr : s5.mem.read64 (A.rAt i) = s0.mem.read64 (A.rAt i) := by
    rw [m5, m4, m3, m2, m1]; exact hL.todo i (Nat.le_refl i) hi
  have e11 : R s9 11 =
      out (s0.mem.read64 A.c) (s0.mem.read64 (A.rAt i)) (s0.mem.read64 (A.xAt i)) := by
    simp only [o9, o8, o7, o6, o5, o4, o3, o2, o1, readReg64_x, ↓reduceIte,
      hx, hr, hL.x9, Nat.reduceLT, Nat.reduceEqDiff]
    exact out_eq _ _ _
  have hm9 : s9.mem = s.mem := by rw [m9, m8, m7, m6, m5, m4, m3, m2, m1]
  rw [hne] at r11 pc11
  refine ⟨s11, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans
    (r8.trans (r9.trans (r10.trans r11))))))))), ⟨K11, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [o11, o10, o9, o8, o7, o6, o5, o4, o3, ↓reduceIte, Nat.reduceLT,
      Nat.reduceEqDiff]
    exact e8
  · simp only [o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1, ↓reduceIte, Nat.reduceLT,
      Nat.reduceEqDiff]
    exact hL.x9
  · intro j hj
    rw [m11, m10, hm9]
    by_cases hji : j = i
    · subst hji
      rw [read64_write64_same, e11]
    · have hj' : j < i := by omega
      rw [read64_write64_disj _ _ _ _ (A.rAt_apart hi (by omega) (Ne.symm hji))
        (A.rAt_apart (by omega) hi hji)]
      exact hL.done j hj'
  · intro j hj1 hj2
    rw [m11, m10, hm9, read64_write64_disj _ _ _ _ (A.rAt_apart hi hj2 (by omega))
      (A.rAt_apart hj2 hi (by omega))]
    exact hL.todo j (by omega) hj2
  · rw [pc11]
    by_cases h : i + 1 = 32
    · rw [ite_eq_left h, ite_eq_right (by rw [h]; decide)]
    · rw [ite_eq_right h, ite_eq_left (bne_iff_ne.mpr h)]

/-- The 32 passes. -/
theorem loop_all (hE : Entry A s0) :
    ∀ n i (s : Arm64.State), i + n = 32 → 0 < n → Loop A s0 i s → s.pc = A.pcAt 3 →
      ∃ s', Run prog s s' ((List.range' i n).flatMap (iter A)) ∧ Loop A s0 32 s' ∧
        s'.pc = A.pcAt 14 := by
  intro n
  induction n with
  | zero => intro i s _ h; omega
  | succ n ih =>
    intro i s hn _ hL hpc
    obtain ⟨s1, r1, L1, pc1⟩ := loop_iter (prog := prog) hE (by omega) hL hpc
    rw [List.range'_succ, List.flatMap_cons]
    by_cases h : n = 0
    · subst h
      have h32 : i + 1 = 32 := by omega
      rw [ite_eq_left h32] at pc1
      rw [h32] at L1
      refine ⟨s1, ?_, L1, pc1⟩
      simpa using r1
    · rw [ite_eq_right (by omega)] at pc1
      obtain ⟨s2, r2, L2, pc2⟩ := ih (i + 1) s1 (by omega) (by omega) L1 pc1
      exact ⟨s2, r1.trans r2, L2, pc2⟩

end Run

/-! ### The trace -/

theorem ctTrace?_self : ∀ {tr : List Effect}, (∀ e ∈ tr, ctEffect? e = some e) →
    ctTrace? tr = some tr
  | [], _ => rfl
  | e :: tr, h => by
    have ih := ctTrace?_self (tr := tr) (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    simp only [ctTrace?] at ih ⊢
    simp [List.mapM_cons, ih, h e (by simp)]

theorem ctEffect?_trace (A : Call) : ∀ e ∈ trace A, ctEffect? e = some e := by
  intro e he
  simp only [trace, List.mem_append, List.mem_flatMap, List.mem_range] at he
  rcases he with (he | ⟨i, -, he⟩) | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl
  · simp only [iter, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

theorem out_zero (r y : BitVec 64) : out 0 r y = r := by
  simp [out]

theorem out_one (r y : BitVec 64) : out 1 r y = y := by
  unfold out
  rw [show (0 : BitVec 64) - 1 = BitVec.allOnes 64 by decide, BitVec.allOnes_and,
    ← BitVec.xor_assoc,
    BitVec.xor_comm r y, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ## The theorems -/

theorem cmov32_run (prog : Program) {A : Call} {s : Arm64.State} (h : Entry A s) :
    ∃ s', Run prog s s' (trace A) ∧ s'.status = .Halted ∧ s'.pc = A.ret ∧
      (∀ j, j < 32 → s'.mem.read64 (A.rAt j) =
        out (s.mem.read64 A.c) (s.mem.read64 (A.rAt j)) (s.mem.read64 (A.xAt j))) ∧
      (∀ a, 256 ≤ (a - A.r).toNat → s'.mem.read8 a = s.mem.read8 a) ∧
      (∀ a, s'.mem.perm a = s.mem.perm a) ∧
      (∀ j, 13 ≤ j → j < 31 → R s' j = R s j) ∧
      s'.readReg64 .sp = s.readReg64 .sp := by
  obtain ⟨s1, r1, L1, pc1⟩ := prologue (prog := prog) h
  obtain ⟨s2, r2, L2, pc2⟩ := loop_all (prog := prog) h 32 0 s1 rfl (by decide) L1 pc1
  obtain ⟨s3, r3, hst, hpc3, m3, o3, sp3⟩ := cstep_ret (prog := prog) h L2.keep pc2
  refine ⟨s3, ?_, hst, hpc3, fun j hj => ?_, fun a ha => ?_, fun a => ?_,
    fun j hj1 hj2 => ?_, ?_⟩
  · have hr := r1.trans (r2.trans r3)
    rw [trace, List.range_eq_range', List.append_assoc]
    exact hr
  · rw [m3]; exact L2.done j hj
  · rw [m3]; exact L2.keep.out a ha
  · rw [m3]; exact L2.keep.perm a
  · rw [o3 j hj2]; exact L2.keep.hi j hj1 hj2
  · rw [sp3]; exact L2.keep.sp

/-- Every run from the call that stops ends where `cmov32_run`'s does, with its trace. -/
theorem cmov32_unique (prog : Program) {A : Call} {s s2 : Arm64.State} {t : List Effect}
    (h : Entry A s) (hr : StepsTrace prog s s2 t) (hs : s2.status ≠ .Running) :
    t = trace A ∧ s2.status = .Halted ∧ s2.pc = A.ret ∧
      ∀ j, j < 32 → s2.mem.read64 (A.rAt j) =
        out (s.mem.read64 A.c) (s.mem.read64 (A.rAt j)) (s.mem.read64 (A.xAt j)) := by
  obtain ⟨s', hrun, hst, hpc, hmem, -⟩ := cmov32_run prog h
  obtain ⟨e1, e2⟩ := Run.unique hrun (by rw [hst]; nofun) hr hs
  subst e1
  exact ⟨e2, hst, hpc, hmem⟩

/-- Two calls with the same addresses: every pair of runs that stop has equal traces, with no
effect of unknown timing, whatever the arrays hold. -/
theorem cmov32_ct (prog : Program) {A : Call} {s1 s2 t1s t2s : Arm64.State}
    {t1 t2 : List Effect} (h1 : Entry A s1) (h2 : Entry A s2)
    (r1 : StepsTrace prog s1 t1s t1) (hs1 : t1s.status ≠ .Running)
    (r2 : StepsTrace prog s2 t2s t2) (hs2 : t2s.status ≠ .Running) :
    t1 = t2 ∧ ctTraceEquiv t1 t2 := by
  obtain ⟨e1, -⟩ := cmov32_unique prog h1 r1 hs1
  obtain ⟨e2, -⟩ := cmov32_unique prog h2 r2 hs2
  subst e1 e2
  exact ⟨rfl, trace A, ctTrace?_self (ctEffect?_trace A), ctTrace?_self (ctEffect?_trace A)⟩

/-- For `c ∈ {0, 1}`, `r` ends as in the IR: memory that holds `σ`'s arrays `c`, `r` and `x`
before the call holds `run cmov32 σ`'s array `r` after it. -/
theorem cmov32_ir (prog : Program) {A : Call} {s : Arm64.State} (h : Entry A s)
    (σ : CT.State) (hc : σ.cell "c" 0 = 0 ∨ σ.cell "c" 0 = 1)
    (hmc : s.mem.read64 A.c = (σ.cell "c" 0).toBitVec)
    (hmr : ∀ j, j < 32 → s.mem.read64 (A.rAt j) = (σ.cell "r" j).toBitVec)
    (hmx : ∀ j, j < 32 → s.mem.read64 (A.xAt j) = (σ.cell "x" j).toBitVec) :
    ∃ s', Run prog s s' (trace A) ∧ s'.status = .Halted ∧
      ∀ j, j < 32 → s'.mem.read64 (A.rAt j) = ((run cmov32 σ).cell "r" j).toBitVec := by
  obtain ⟨s', hrun, hst, -, hr32, -⟩ := cmov32_run prog h
  refine ⟨s', hrun, hst, fun j hj => ?_⟩
  have hev : eval (σ.set "c" (σ.cell "c" 0)) (.var "c") = σ.cell "c" 0 :=
    CT.State.get_set_self _ _ _
  obtain ⟨k1, -, -⟩ := KemImpl.Correct.KPKE.run_cmovArr "" (.var "c") "r" "x" 32 (by decide)
    (by decide) (σ.set "c" (σ.cell "c" 0)) (by rw [hev]; exact hc)
  have hrun' : run cmov32 σ =
      run (cmovArr "" (.var "c") "r" "x" 32) (σ.set "c" (σ.cell "c" 0)) := rfl
  rw [hr32 j hj, hmc, hmr j hj, hmx j hj, hrun', k1 j hj, hev]
  rcases hc with hc | hc
  · rw [hc, ite_eq_right (by decide)]
    exact out_zero _ _
  · rw [hc, ite_eq_left rfl]
    exact out_one _ _

/-- The caller can place `words` in memory: aligned, little-endian, executable. -/
theorem fetch_of_words {A : Call} {m : Mem LinuxVmMeta} (halign : A.cb.toNat % 4 = 0)
    (hnowrap : A.cb.toNat + 4 * insts.size ≤ 2 ^ 64)
    (hbytes : ∀ k (hk : k < words.length), ∀ j, j < 4 →
      m.read8 (A.pcAt k + BitVec.ofNat 64 j) = words[k].extractLsb' (8 * j) 8)
    (hperm : ∀ k, k < words.length → ∀ j, j < 4 → (m.perm (A.pcAt k + BitVec.ofNat 64 j)).x = true) :
    ∀ k (h : k < insts.size),
      CpuProgram.fetchMem (default : Program) m (A.pcAt k) = some insts[k] := by
  intro k hk
  have hk' : k < words.length := hk
  have hdec : decode words[k] = some insts[k] := by
    have h1 : k < (words.map decode).length := by simpa using hk'
    have := List.getElem_of_eq decode_words h1
    simp only [List.getElem_map, Array.getElem_toList] at this
    exact this
  have halign' : (A.pcAt k).toNat % 4 = 0 := by
    have := hnowrap
    simp [Call.pcAt, BitVec.toNat_add]
    omega
  exact fetch_of_bytes default halign' (hbytes k hk') (hperm k hk') hdec

end A64.Clang
