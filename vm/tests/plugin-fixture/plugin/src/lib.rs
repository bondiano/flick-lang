//! The VM plugin `vm_fixture` of the VM's tests, a component of the world
//! `flick:vm-plugin/vm-plugin@0.1.0`:
//!
//! - the intrinsic `hot_mix : Int -> Int -> Int`, `a * 3 + b * 7 + 1` with
//!   wrapping arithmetic, also as a core wasm function a native region may
//!   call in place of the component;
//! - the host function `host_greet : String -> String`, `"hello, " ++ name`;
//! - the host function `host_count : Unit -> Int`, how many times it was
//!   called in this instance, which a run links once;
//! - the pass `mark_prepared`, which replaces every string literal
//!   `"unprepared"` of the bytecode with `"prepared"`.

use ciborium::Value;

pub const ID: &str = "vm_fixture";
pub const HOT_MIX: &str = "hot_mix";
pub const HOST_GREET: &str = "host_greet";
pub const HOST_COUNT: &str = "host_count";
pub const MARK_PREPARED: &str = "mark_prepared";

/// The signatures the program's bindings must have.
pub const HOT_MIX_SIGNATURE: &str = "Int -> Int -> Int";
pub const HOST_GREET_SIGNATURE: &str = "String -> String";
pub const HOST_COUNT_SIGNATURE: &str = "Unit -> Int";

#[must_use]
pub const fn hot_mix(a: i32, b: i32) -> i32 {
    a.wrapping_mul(3)
        .wrapping_add(b.wrapping_mul(7))
        .wrapping_add(1)
}

#[must_use]
pub fn host_greet(name: &str) -> String {
    format!("hello, {name}")
}

/// `hot_mix` as a core wasm module of two functions, so that a native
/// region renumbers a call between them:
/// `(func $mul3 (param i32) (result i32) local.get 0 i32.const 3 i32.mul)`
/// `(func (export "hot_mix") (param i32 i32) (result i32)
///    local.get 0 call $mul3 local.get 1 i32.const 7 i32.mul i32.add i32.const 1 i32.add)`.
pub const HOT_MIX_WASM: &[u8] = &[
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // magic and version
    0x01, 0x0c, 0x02, 0x60, 0x01, 0x7f, 0x01, 0x7f, 0x60, 0x02, 0x7f, 0x7f, 0x01,
    0x7f, // types
    0x03, 0x03, 0x02, 0x00, 0x01, // functions
    0x07, 0x0b, 0x01, 0x07, b'h', b'o', b't', b'_', b'm', b'i', b'x', 0x00, 0x01, // export
    0x0a, 0x19, 0x02, // code
    0x07, 0x00, 0x20, 0x00, 0x41, 0x03, 0x6c, 0x0b, // $mul3
    0x0f, 0x00, 0x20, 0x00, 0x10, 0x00, 0x20, 0x01, 0x41, 0x07, 0x6c, 0x6a, 0x41, 0x01, 0x6a,
    0x0b, // hot_mix
];

/// Rewrites the CBOR of prepared bytecode, the pass `mark_prepared`.
///
/// # Errors
/// When `bytecode` is not CBOR.
pub fn mark_prepared(bytecode: &[u8]) -> Result<Vec<u8>, String> {
    let mut value: Value = ciborium::from_reader(bytecode).map_err(|e| e.to_string())?;
    replace_text(&mut value);
    let mut out = Vec::with_capacity(bytecode.len());
    ciborium::into_writer(&value, &mut out).map_err(|e| e.to_string())?;
    Ok(out)
}

fn replace_text(value: &mut Value) {
    match value {
        Value::Text(text) if text == "unprepared" => "prepared".clone_into(text),
        Value::Array(items) => items.iter_mut().for_each(replace_text),
        Value::Map(entries) => entries.iter_mut().for_each(|(_, v)| replace_text(v)),
        Value::Tag(_, inner) => replace_text(inner),
        _ => {}
    }
}

#[cfg(feature = "guest")]
mod guest {
    use flick_plugin::vm_guest::bindings::export_component;
    use flick_plugin::vm_guest::bindings::exports::flick::vm_plugin::runtime::{
        Descriptor, Guest, Value,
    };
    use flick_plugin::vm_guest::bindings::flick::vm_plugin::types::Function;
    use std::sync::atomic::{AtomicI32, Ordering};

    struct Fixture;

    /// The calls of `host_count` this instance answered.
    static COUNT: AtomicI32 = AtomicI32::new(0);

    fn function(name: &str, signature: &str) -> Function {
        Function {
            name: name.to_owned(),
            signature: signature.to_owned(),
        }
    }

    impl Guest for Fixture {
        fn describe() -> Descriptor {
            Descriptor {
                id: super::ID.to_owned(),
                version: env!("CARGO_PKG_VERSION").to_owned(),
                intrinsics: vec![function(super::HOT_MIX, super::HOT_MIX_SIGNATURE)],
                host_functions: vec![
                    function(super::HOST_GREET, super::HOST_GREET_SIGNATURE),
                    function(super::HOST_COUNT, super::HOST_COUNT_SIGNATURE),
                ],
                passes: vec![super::MARK_PREPARED.to_owned()],
            }
        }

        fn invoke_intrinsic(name: String, args: Vec<Value>) -> Result<Value, String> {
            match (name.as_str(), args.as_slice()) {
                (super::HOT_MIX, [Value::Int(a), Value::Int(b)]) => {
                    Ok(Value::Int(super::hot_mix(*a, *b)))
                }
                _ => Err(format!("no intrinsic `{name}` of these arguments")),
            }
        }

        fn invoke_host_function(name: String, args: Vec<Value>) -> Result<Value, String> {
            match (name.as_str(), args.as_slice()) {
                (super::HOST_GREET, [Value::String(who)]) => {
                    Ok(Value::String(super::host_greet(who)))
                }
                (super::HOST_COUNT, [Value::Unit]) => {
                    Ok(Value::Int(COUNT.fetch_add(1, Ordering::Relaxed) + 1))
                }
                _ => Err(format!("no host function `{name}` of these arguments")),
            }
        }

        fn run_pass(name: String, bytecode: Vec<u8>) -> Result<Vec<u8>, String> {
            if name == super::MARK_PREPARED {
                super::mark_prepared(&bytecode)
            } else {
                Err(format!("no pass `{name}`"))
            }
        }

        fn hot_intrinsic_wasm(name: String) -> Option<Vec<u8>> {
            (name == super::HOT_MIX).then(|| super::HOT_MIX_WASM.to_vec())
        }
    }

    export_component!(Fixture);
}
