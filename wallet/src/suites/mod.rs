//! The suite list. Each line declares a suite's module and its suite type; the
//! macro turns the list into the module declarations and the registry. Adding a
//! suite is a new module with its `Kem`, its correctness test and one line here.
//!
//! The ERC's suites (at `0bccfa2`) are `0x01` X-Wing and `0x03` ML-KEM-1024. The
//! candidate of its section 2.1, ML-KEM-768 with the salted FrodoKEM-640, keeps its
//! module (Railgun's experimental `0xf2` and `kemtool` use its FrodoKEM), but it joins
//! the registry, under the id `0x02` the ERC holds for it, only with the `candidate`
//! feature, for experiments on local chains. A default build does not know `0x02`, so
//! its decoder skips an entry listing it, as it skips any unknown suite.

use crate::suite::{DynSuite, SuiteImpl};

macro_rules! suite_list {
    ($($module:ident :: $suite:ident),* $(,)?) => {
        $(pub mod $module;)*
        /// The suites this wallet knows.
        #[cfg(not(feature = "candidate"))]
        pub static SUITES: &[&dyn DynSuite] = &[$(&SuiteImpl::<$module::$suite>::NEW),*];
        /// The suites this wallet knows, and the candidate.
        #[cfg(feature = "candidate")]
        pub static SUITES: &[&dyn DynSuite] =
            &[$(&SuiteImpl::<$module::$suite>::NEW,)* &SuiteImpl::<mlkem768_frodo640::MlKem768Frodo640>::NEW];
    };
}

/// The candidate of the ERC's section 2.1: outside the suite list.
pub mod mlkem768_frodo640;

suite_list! {
    xwing::XWing,
    mlkem1024::MlKem1024Suite,
}

/// The suite with id `id`, if the wallet knows it.
pub fn by_id(id: u8) -> Option<&'static dyn DynSuite> {
    SUITES.iter().copied().find(|s| s.id() == id)
}
