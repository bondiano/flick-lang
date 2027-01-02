//! Optional host-importing VM plugin worlds (`vm-async-imports` and
//! `vm-desktop-imports`) for `flick:vm-plugin@0.2.0`.
//!
//! Import-only worlds avoid duplicate `__export_flick_vm_plugin_runtime_0_2_0_cabi`
//! macro definitions when Cargo unifies `vm-guest`, `vm-guest-async`, and
//! `vm-guest-desktop` (for example under `--all-features`). `wit-component`
//! merges the import metadata custom sections emitted by referenced host calls
//! with the `runtime` export emitted by [`crate::export_vm_plugin!`].

#[cfg(feature = "vm-guest-async")]
#[allow(
    clippy::same_length_and_capacity,
    clippy::too_many_arguments,
    missing_docs
)]
#[doc(hidden)]
pub mod async_bindings {
    wit_bindgen::generate!({
        world: "vm-async-imports",
        path: "wit/vm",
    });
}

#[cfg(feature = "vm-guest-async")]
pub use async_bindings::flick::vm_plugin::{host_clock, host_tasks};

#[cfg(feature = "vm-guest-desktop")]
#[allow(
    clippy::same_length_and_capacity,
    clippy::too_many_arguments,
    missing_docs
)]
#[doc(hidden)]
pub mod desktop_bindings {
    wit_bindgen::generate!({
        world: "vm-desktop-imports",
        path: "wit/vm",
        with: {
            "flick:vm-plugin/types@0.2.0": crate::vm_guest::bindings::flick::vm_plugin::types,
        },
    });
}

#[cfg(feature = "vm-guest-desktop")]
pub use desktop_bindings::flick::vm_plugin::{
    host_document, host_graphics, host_input, host_window,
};

/// Exports a [`crate::vm_guest::Plugin`] that imports `host-clock` and/or
/// `host-tasks` from [`crate::vm_guest_host`].
#[cfg(feature = "vm-guest-async")]
#[macro_export]
macro_rules! export_vm_async_plugin {
    ($plugin:ty) => {
        $crate::export_vm_plugin!($plugin);
    };
}

/// Exports a [`crate::vm_guest::Plugin`] that imports desktop host interfaces
/// (`host-window`, `host-input`, `host-graphics`, `host-document`) alongside `host-clock` and
/// `host-tasks` from [`crate::vm_guest_host`].
#[cfg(feature = "vm-guest-desktop")]
#[macro_export]
macro_rules! export_vm_desktop_plugin {
    ($plugin:ty) => {
        $crate::export_vm_plugin!($plugin);
    };
}
