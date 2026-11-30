//! The suite list. Each line declares a suite's module and its suite type; the
//! macro turns the list into the module declarations and the registry. Adding a
//! suite is a new module with its `Kem`, its correctness test and one line here.

use crate::suite::{DynSuite, SuiteImpl};

macro_rules! suite_list {
    ($($module:ident :: $suite:ident),* $(,)?) => {
        $(pub mod $module;)*
        /// The suites this wallet knows.
        pub static SUITES: &[&dyn DynSuite] = &[$(&SuiteImpl::<$module::$suite>::NEW),*];
    };
}

suite_list! {
    xwing::XWing,
    mlkem768_frodo640::MlKem768Frodo640,
    mlkem1024::MlKem1024Suite,
}

/// The suite with id `id`, if the wallet knows it.
pub fn by_id(id: u8) -> Option<&'static dyn DynSuite> {
    SUITES.iter().copied().find(|s| s.id() == id)
}
