//! The VM plugin `vm_bytes`, a sample over byte buffers and the baseline
//! of the plugin call path: a component of the world
//! `flick:vm-plugin/vm-plugin@0.1.0` with two intrinsics,
//!
//! - `checksum : Bytes -> Int`, the 32-bit FNV-1a hash of the bytes;
//! - `mix_fields : Bytes -> Int -> Int -> Int -> Bytes`, the bytes with
//!   every `stride`-th one, from the first, replaced by
//!   `byte * scale + offset` modulo 256, changed in place in the buffer
//!   the call passes. Its Flick wrapper `mix` takes the three numbers as
//!   one record, whose fields cross one by one.

pub const ID: &str = "vm_bytes";
pub const CHECKSUM: &str = "checksum";
pub const MIX_FIELDS: &str = "mix_fields";

/// The signatures the program's bindings must have.
pub const CHECKSUM_SIGNATURE: &str = "Bytes -> Int";
pub const MIX_FIELDS_SIGNATURE: &str = "Bytes -> Int -> Int -> Int -> Bytes";

/// The 32-bit FNV-1a hash of `bytes`, its bits as an `Int`.
#[must_use]
pub fn checksum(bytes: &[u8]) -> i32 {
    let hash = bytes.iter().fold(0x811c_9dc5_u32, |hash, &byte| {
        (hash ^ u32::from(byte)).wrapping_mul(0x0100_0193)
    });
    i32::from_ne_bytes(hash.to_ne_bytes())
}

/// Replaces every `stride`-th byte of `bytes`, from the first, by
/// `byte * scale + offset` modulo 256.
///
/// # Errors
/// When `stride` is not positive.
pub fn mix(bytes: &mut [u8], scale: i32, offset: i32, stride: i32) -> Result<(), String> {
    let step = usize::try_from(stride)
        .ok()
        .filter(|&step| step > 0)
        .ok_or_else(|| format!("the stride {stride} is not positive"))?;
    // modulo 256: the low byte of each
    let (scale, offset) = (scale.to_le_bytes()[0], offset.to_le_bytes()[0]);
    for byte in bytes.iter_mut().step_by(step) {
        *byte = byte.wrapping_mul(scale).wrapping_add(offset);
    }
    Ok(())
}

#[cfg(feature = "guest")]
mod guest {
    use std::mem;

    use flick_plugin::vm_guest::bindings::export_component;
    use flick_plugin::vm_guest::bindings::exports::flick::vm_plugin::runtime::{
        Descriptor, Guest, Value,
    };
    use flick_plugin::vm_guest::bindings::flick::vm_plugin::types::Function;

    struct Sample;

    fn function(name: &str, signature: &str) -> Function {
        Function {
            name: name.to_owned(),
            signature: signature.to_owned(),
        }
    }

    impl Guest for Sample {
        fn describe() -> Descriptor {
            Descriptor {
                id: super::ID.to_owned(),
                version: env!("CARGO_PKG_VERSION").to_owned(),
                intrinsics: vec![
                    function(super::CHECKSUM, super::CHECKSUM_SIGNATURE),
                    function(super::MIX_FIELDS, super::MIX_FIELDS_SIGNATURE),
                ],
                host_functions: Vec::new(),
                passes: Vec::new(),
            }
        }

        fn invoke_intrinsic(name: String, mut args: Vec<Value>) -> Result<Value, String> {
            match (name.as_str(), args.as_mut_slice()) {
                (super::CHECKSUM, [Value::Bytes(bytes)]) => Ok(Value::Int(super::checksum(bytes))),
                (
                    super::MIX_FIELDS,
                    [
                        Value::Bytes(bytes),
                        Value::Int(scale),
                        Value::Int(offset),
                        Value::Int(stride),
                    ],
                ) => {
                    // the buffer the call passed, changed where it is
                    let mut bytes = mem::take(bytes);
                    super::mix(&mut bytes, *scale, *offset, *stride)?;
                    Ok(Value::Bytes(bytes))
                }
                _ => Err(format!("no intrinsic `{name}` of these arguments")),
            }
        }

        fn invoke_host_function(name: String, _: Vec<Value>) -> Result<Value, String> {
            Err(format!("no host function `{name}`"))
        }

        fn run_pass(name: String, _: Vec<u8>) -> Result<Vec<u8>, String> {
            Err(format!("no pass `{name}`"))
        }

        fn hot_intrinsic_wasm(_: String) -> Option<Vec<u8>> {
            None
        }
    }

    export_component!(Sample);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checksum_is_fnv1a_and_mix_changes_every_stride_th_byte() {
        // the FNV-1a test vectors of the empty input and "a"
        assert_eq!(
            checksum(b""),
            i32::from_ne_bytes(0x811c_9dc5_u32.to_ne_bytes())
        );
        assert_eq!(
            checksum(b"a"),
            i32::from_ne_bytes(0xe40c_292c_u32.to_ne_bytes())
        );
        let mut bytes = *b"aaaa";
        mix(&mut bytes, 3, 1, 2).expect("a positive stride");
        // 97 * 3 + 1 = 292, which is 36 modulo 256
        assert_eq!(bytes, [36, 97, 36, 97]);
        assert!(mix(&mut bytes, 3, 1, 0).is_err());
    }
}
