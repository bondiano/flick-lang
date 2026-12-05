//! The glue of a VM plugin built as a WebAssembly component: the bindings
//! of the `vm-plugin` world of `wit/vm/vm-plugin.wit`. A plugin implements
//! `bindings::exports::flick::vm_plugin::runtime::Guest` and exports it with
//! `flick_plugin::vm_guest::bindings::export_component!`.

#[allow(
    clippy::same_length_and_capacity,
    clippy::too_many_arguments,
    missing_docs
)]
#[doc(hidden)]
pub mod bindings {
    wit_bindgen::generate!({
        world: "vm-plugin",
        path: "wit/vm",
        pub_export_macro: true,
        export_macro_name: "export_component",
        default_bindings_module: "flick_plugin::vm_guest::bindings",
    });
}
