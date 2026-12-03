//! Typed bindings shared by the independent Rust fixture.
#![cfg(target_arch = "wasm32")]
#![allow(
    clippy::same_length_and_capacity,
    reason = "wit-bindgen 0.63 takes ownership of an exact-size Canonical ABI allocation"
)]

wit_bindgen::generate!({
    path: "wit",
    world: "rust-peer",
    pub_export_macro: true,
    default_bindings_module: "flick_test_wasm_peer",
});
