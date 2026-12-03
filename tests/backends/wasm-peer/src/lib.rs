//! Typed bindings shared by the independent Rust fixture.
wit_bindgen::generate!({
    path: "wit",
    world: "rust-peer",
    pub_export_macro: true,
    default_bindings_module: "flick_test_wasm_peer",
});
