//! Helpers for the generated code in `gen/`.

/// A value barrier: the compiler must assume the returned value is unrelated to `x`, so it
/// cannot use what it could infer about `x` (for example that a mask is 0 or all ones) to
/// introduce a branch or a secret-dependent memory access. On x86-64 and AArch64 it is an empty
/// assembly statement on a register; on other targets (WebAssembly among them) it is
/// `core::hint::black_box`, which the Rust documentation describes as best effort only.
#[inline(always)]
pub(crate) fn vb(x: u64) -> u64 {
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    {
        let mut x = x;
        // SAFETY: the assembly is empty; it reads and writes only the register holding `x`.
        unsafe { core::arch::asm!("/* {0} */", inout(reg) x, options(nomem, nostack, preserves_flags)) };
        x
    }
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        core::hint::black_box(x)
    }
}

/// A volatile read: the compiler must read `*x`, as written. The printer reads the two operands
/// of a select stored into an array (`CT.cmovArr`) with it, so that both cells are read, as the
/// program reads them, whatever the mask. Without the barriers (`kem_ct::plain`) rustc 1.97 turned
/// two plain reads into one read from the address of the cell the mask picks. This hides nothing
/// about the value read, so it is not a barrier.
#[inline(always)]
pub(crate) fn vread(x: &u64) -> u64 {
    // SAFETY: `x` is a valid, aligned reference.
    unsafe { core::ptr::read_volatile(x) }
}

/// An array index. A value too large for `usize` becomes `usize::MAX`, which is out of bounds,
/// so on a 32-bit target an index cannot wrap into range.
#[inline(always)]
pub(crate) fn ix(i: u64) -> usize {
    if i > usize::MAX as u64 {
        usize::MAX
    } else {
        i as usize
    }
}

#[allow(dead_code)]
/// Division as Lean's `UInt64` defines it (`a / 0 = 0`). The checker only allows public
/// operands.
#[inline(always)]
pub(crate) fn ct_div(a: u64, b: u64) -> u64 {
    if b != 0 {
        a / b
    } else {
        0
    }
}

#[allow(dead_code)]
/// Remainder as Lean's `UInt64` defines it (`a % 0 = a`).
#[inline(always)]
pub(crate) fn ct_mod(a: u64, b: u64) -> u64 {
    if b != 0 {
        a % b
    } else {
        a
    }
}

/// Called after each `declassify`: the program publishes this value on purpose.
#[inline(always)]
pub(crate) fn declassified(x: &u64) {
    #[cfg(feature = "memcheck")]
    memcheck::make_defined(x as *const u64 as *const u8, 8);
    #[cfg(not(feature = "memcheck"))]
    let _ = x;
}

/// Overwrite with zeros, with volatile writes so that the compiler keeps them.
pub(crate) fn wipe(a: &mut [u64]) {
    for w in a.iter_mut() {
        // SAFETY: `w` is a valid, aligned, exclusive reference.
        unsafe { core::ptr::write_volatile(w, 0) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// `wipe` for a buffer of bytes.
pub(crate) fn wipe_bytes(a: &mut [u8]) {
    for b in a.iter_mut() {
        // SAFETY: `b` is a valid, aligned, exclusive reference.
        unsafe { core::ptr::write_volatile(b, 0) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// The value of MXCSR in Intel's guidance on MXCSR Configuration Dependent Timing: the default
/// value, 0x1f80 (every exception masked, rounding to nearest, no flush to zero and no
/// denormals-are-zero), with the six exception flags set. On the processors that Intel lists, a
/// vector multiplication (`pmuludq`, `pmulld`, `pmaddwd` and others) can take time that depends
/// on its operands unless MXCSR holds this value.
#[cfg(target_arch = "x86_64")]
pub(crate) const MXCSR_CT: u32 = 0x1fbf;

/// Bit 24 of the DIT system register, which reads and writes PSTATE.DIT.
#[cfg(target_arch = "aarch64")]
pub(crate) const DIT_BIT: u64 = 1 << 24;

/// The processor modes for data-independent timing that each call to the API (`lib.rs`) runs
/// under. `Modes::set` saves the caller's mode and sets the crate's; dropping the guard puts the
/// caller's back. The modes belong to the thread, so the guard is not `Send`.
/// - x86-64: MXCSR at `MXCSR_CT`, with the sequence of Intel's guidance: `stmxcsr` to save,
///   `ldmxcsr` and then `lfence`, and at the end `lfence` and then `ldmxcsr` of the saved value.
///   It runs on every x86-64 processor; it does not read CPUID's MCDT_NO bit. When the caller's
///   MXCSR already holds the value, neither write happens.
/// - AArch64: PSTATE.DIT, where the standard library reports FEAT_DIT
///   (`is_aarch64_feature_detected!("dit")`: from the kernel's HWCAP_DIT on Linux and Android,
///   from sysctl on Apple's systems). If DIT is clear it is set, followed by `dsb nsh; isb`, and
///   cleared at the end; if the caller had it set, nothing changes. Where the library reports no
///   FEAT_DIT the guard does nothing: the register does not exist there (reading it is undefined
///   and traps), and Arm's list of instructions with data-independent timing applies only under
///   DIT.
/// - other targets: nothing.
///
/// The register's encoding (op0 3, op1 3, CRn 4, CRm 2, op2 5) is written out because the
/// assembler accepts the name `dit` only with the target feature `dit`.
pub(crate) struct Modes {
    #[cfg(target_arch = "x86_64")]
    mxcsr: u32,
    #[cfg(target_arch = "aarch64")]
    dit_was_clear: bool,
    _thread: core::marker::PhantomData<*const ()>,
}

#[cfg(test)]
std::thread_local! {
    /// How many guards this thread has taken, for the test that each entry point takes one.
    pub(crate) static TAKEN: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

impl Modes {
    /// Saves the caller's modes and sets the crate's, for as long as the guard lives.
    #[inline(always)]
    pub(crate) fn set() -> Modes {
        #[cfg(test)]
        TAKEN.with(|n| n.set(n.get() + 1));
        Modes {
            #[cfg(target_arch = "x86_64")]
            mxcsr: {
                let old = mxcsr();
                if old != MXCSR_CT {
                    // SAFETY: loads MXCSR from a valid u32. The value differs from the default
                    // only in the exception flags, which rustc's code does not read, so the
                    // floating-point semantics that rustc assumes are unchanged.
                    unsafe {
                        core::arch::asm!(
                            "ldmxcsr dword ptr [{0}]", "lfence",
                            in(reg) &MXCSR_CT, options(nostack, preserves_flags)
                        )
                    };
                }
                old
            },
            #[cfg(target_arch = "aarch64")]
            dit_was_clear: {
                let clear = std::arch::is_aarch64_feature_detected!("dit") && (dit() & DIT_BIT) == 0;
                if clear {
                    // SAFETY: FEAT_DIT is present, so the register exists at EL0; the write
                    // sets PSTATE.DIT and nothing else.
                    unsafe {
                        core::arch::asm!(
                            "msr s3_3_c4_c2_5, {0}", "dsb nsh", "isb",
                            in(reg) DIT_BIT, options(nostack, preserves_flags)
                        )
                    };
                }
                clear
            },
            _thread: core::marker::PhantomData,
        }
    }
}

impl Drop for Modes {
    #[inline(always)]
    fn drop(&mut self) {
        #[cfg(target_arch = "x86_64")]
        if self.mxcsr != MXCSR_CT {
            // SAFETY: loads MXCSR from a valid u32, the value `stmxcsr` read from the caller.
            unsafe {
                core::arch::asm!(
                    "lfence", "ldmxcsr dword ptr [{0}]",
                    in(reg) &self.mxcsr, options(nostack, preserves_flags)
                )
            };
        }
        #[cfg(target_arch = "aarch64")]
        if self.dit_was_clear {
            // SAFETY: as in `set`; the write clears PSTATE.DIT, as the caller had it.
            unsafe {
                core::arch::asm!("msr s3_3_c4_c2_5, {0}", in(reg) 0u64, options(nostack, preserves_flags))
            };
        }
    }
}

/// The thread's MXCSR.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub(crate) fn mxcsr() -> u32 {
    let mut x: u32 = 0;
    // SAFETY: stores MXCSR to a valid u32.
    unsafe {
        core::arch::asm!("stmxcsr dword ptr [{0}]", in(reg) &mut x, options(nostack, preserves_flags))
    };
    x
}

/// The DIT register (PSTATE.DIT in bit 24). Only where FEAT_DIT is present.
#[cfg(target_arch = "aarch64")]
#[inline(always)]
pub(crate) fn dit() -> u64 {
    let x: u64;
    // SAFETY: reads a system register that the callers have checked exists.
    unsafe {
        core::arch::asm!("mrs {0}, s3_3_c4_c2_5", out(reg) x, options(nomem, nostack, preserves_flags))
    };
    x
}

/// Valgrind memcheck client requests (`valgrind/memcheck.h`), for tests. Outside valgrind they
/// do nothing.
#[cfg(feature = "memcheck")]
pub mod memcheck {
    #[cfg(not(target_arch = "x86_64"))]
    compile_error!("the memcheck feature is for x86-64");

    const MAKE_MEM_UNDEFINED: u64 = ((b'M' as u64) << 24 | (b'C' as u64) << 16) + 1;
    const MAKE_MEM_DEFINED: u64 = ((b'M' as u64) << 24 | (b'C' as u64) << 16) + 2;

    fn request(req: u64, a1: u64, a2: u64) {
        let args: [u64; 6] = [req, a1, a2, 0, 0, 0];
        let mut res: u64 = 0;
        // SAFETY: valgrind's "special instruction" sequence: the rotations (by 128 in all)
        // leave rdi as it was, though they change the flags, and `xchg rbx, rbx` changes
        // nothing; under valgrind it reads `args` through rax and writes the result to rdx.
        unsafe {
            core::arch::asm!(
                "rol rdi, 3", "rol rdi, 13", "rol rdi, 61", "rol rdi, 51", "xchg rbx, rbx",
                inout("rdx") res, in("rax") args.as_ptr(), options(nostack)
            )
        };
        let _ = res;
    }

    /// Tell memcheck that `len` bytes at `p` are undefined: any branch or address computed from
    /// them is then reported.
    pub fn make_undefined(p: *const u8, len: usize) {
        request(MAKE_MEM_UNDEFINED, p as u64, len as u64);
    }

    /// Tell memcheck that `len` bytes at `p` are defined.
    pub fn make_defined(p: *const u8, len: usize) {
        request(MAKE_MEM_DEFINED, p as u64, len as u64);
    }
}
