import A64.Clang.Code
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

theorem cmov32_run (prog : Program) {A : Call} {s : Arm64.State} (h : Entry A s) :
    ∃ s', Run prog s s' (trace A) ∧ s'.status = .Halted ∧ s'.pc = A.ret ∧
      (∀ j, j < 32 → s'.mem.read64 (A.rAt j) =
        out (s.mem.read64 A.c) (s.mem.read64 (A.rAt j)) (s.mem.read64 (A.xAt j))) ∧
      (∀ a, 256 ≤ (a - A.r).toNat → s'.mem.read8 a = s.mem.read8 a) ∧
      (∀ a, s'.mem.perm a = s.mem.perm a) ∧
      (∀ j, 13 ≤ j → j < 31 → R s' j = R s j) ∧
      s'.readReg64 .sp = s.readReg64 .sp := by
  sorry

/-- Every run from the call that stops ends where `cmov32_run`'s does, with its trace. -/
theorem cmov32_unique (prog : Program) {A : Call} {s s2 : Arm64.State} {t : List Effect}
    (h : Entry A s) (hr : StepsTrace prog s s2 t) (hs : s2.status ≠ .Running) :
    t = trace A ∧ s2.status = .Halted ∧ s2.pc = A.ret ∧
      ∀ j, j < 32 → s2.mem.read64 (A.rAt j) =
        out (s.mem.read64 A.c) (s.mem.read64 (A.rAt j)) (s.mem.read64 (A.xAt j)) := by
  sorry

/-- Two calls with the same addresses: every pair of runs that stop has equal traces, with no
effect of unknown timing, whatever the arrays hold. -/
theorem cmov32_ct (prog : Program) {A : Call} {s1 s2 t1s t2s : Arm64.State}
    {t1 t2 : List Effect} (h1 : Entry A s1) (h2 : Entry A s2)
    (r1 : StepsTrace prog s1 t1s t1) (hs1 : t1s.status ≠ .Running)
    (r2 : StepsTrace prog s2 t2s t2) (hs2 : t2s.status ≠ .Running) :
    t1 = t2 ∧ ctTraceEquiv t1 t2 := by
  sorry

/-- For `c ∈ {0, 1}`, `r` ends as in the IR: memory that holds `σ`'s arrays `c`, `r` and `x`
before the call holds `run cmov32 σ`'s array `r` after it. -/
theorem cmov32_ir (prog : Program) {A : Call} {s : Arm64.State} (h : Entry A s)
    (σ : CT.State) (hc : σ.cell "c" 0 = 0 ∨ σ.cell "c" 0 = 1)
    (hmc : s.mem.read64 A.c = (σ.cell "c" 0).toBitVec)
    (hmr : ∀ j, j < 32 → s.mem.read64 (A.rAt j) = (σ.cell "r" j).toBitVec)
    (hmx : ∀ j, j < 32 → s.mem.read64 (A.xAt j) = (σ.cell "x" j).toBitVec) :
    ∃ s', Run prog s s' (trace A) ∧ s'.status = .Halted ∧
      ∀ j, j < 32 → s'.mem.read64 (A.rAt j) = ((run cmov32 σ).cell "r" j).toBitVec := by
  sorry

/-- The caller can place `words` in memory: aligned, little-endian, executable. -/
theorem fetch_of_words {A : Call} {m : Mem LinuxVmMeta} (halign : A.cb.toNat % 4 = 0)
    (hnowrap : A.cb.toNat + 4 * insts.size ≤ 2 ^ 64)
    (hbytes : ∀ k (hk : k < words.length), ∀ j, j < 4 →
      m.read8 (A.pcAt k + BitVec.ofNat 64 j) = words[k].extractLsb' (8 * j) 8)
    (hperm : ∀ k, k < words.length → ∀ j, j < 4 → (m.perm (A.pcAt k + BitVec.ofNat 64 j)).x = true) :
    ∀ k (h : k < insts.size),
      CpuProgram.fetchMem (default : Program) m (A.pcAt k) = some insts[k] := by
  sorry

end A64.Clang
