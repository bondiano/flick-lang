//! The VM plugin `vm_bytes`, a sample over byte buffers and the baseline
//! of the plugin call path: a component of the world
//! `flick:vm-plugin/vm-plugin@0.1.0` with three intrinsics,
//!
//! - `checksum : Bytes -> Int`, the 32-bit FNV-1a hash of the bytes;
//! - `filled : Int -> Int -> Bytes`, `size` bytes each `byte` modulo 256,
//!   made in the plugin's memory, where they stay;
//! - `mix_fields : Bytes -> Int -> Int -> Int -> Bytes`, the bytes with
//!   every `stride`-th one, from the first, replaced by
//!   `byte * scale + offset` modulo 256, changed in place in the buffer
//!   the call moves to it (a lent one is copied first). Its Flick wrapper
//!   `mix` takes the three numbers as one record, whose fields cross one
//!   by one.

pub const ID: &str = "vm_bytes";
pub const CHECKSUM: &str = "checksum";
pub const MIX_FIELDS: &str = "mix_fields";
pub const FILLED: &str = "filled";

/// The signatures the program's bindings must have.
pub const CHECKSUM_SIGNATURE: &str = "Bytes -> Int";
pub const MIX_FIELDS_SIGNATURE: &str = "Bytes -> Int -> Int -> Int -> Bytes";
pub const FILLED_SIGNATURE: &str = "Int -> Int -> Bytes";

/// The 32-bit FNV-1a hash of `bytes`, its bits as an `Int`.
#[must_use]
pub fn checksum(bytes: &[u8]) -> i32 {
    let hash = bytes.iter().fold(0x811c_9dc5_u32, |hash, &byte| {
        (hash ^ u32::from(byte)).wrapping_mul(0x0100_0193)
    });
    i32::from_ne_bytes(hash.to_ne_bytes())
}

/// `size` bytes, each the low byte of `byte`.
///
/// # Errors
/// When `size` is negative.
pub fn filled(size: i32, byte: i32) -> Result<Vec<u8>, String> {
    let size = usize::try_from(size).map_err(|_| format!("the size {size} is negative"))?;
    Ok(vec![byte.to_le_bytes()[0]; size])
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
    use flick_plugin::export_vm_plugin;
    use flick_plugin::vm_guest::{Descriptor, Function, Plugin, Value};

    struct Sample;

    fn function(name: &str, signature: &str) -> Function {
        Function {
            name: name.to_owned(),
            signature: signature.to_owned(),
        }
    }

    impl Plugin for Sample {
        fn describe() -> Descriptor {
            Descriptor {
                id: super::ID.to_owned(),
                version: env!("CARGO_PKG_VERSION").to_owned(),
                intrinsics: vec![
                    function(super::CHECKSUM, super::CHECKSUM_SIGNATURE),
                    function(super::MIX_FIELDS, super::MIX_FIELDS_SIGNATURE),
                    function(super::FILLED, super::FILLED_SIGNATURE),
                ],
                host_functions: Vec::new(),
                passes: Vec::new(),
            }
        }

        fn invoke_intrinsic(name: &str, args: Vec<Value<'_>>) -> Result<Value<'static>, String> {
            let refused = || format!("no intrinsic `{name}` of these arguments");
            match name {
                super::CHECKSUM => match args.as_slice() {
                    [Value::Bytes(bytes)] => Ok(Value::Int(super::checksum(bytes))),
                    _ => Err(refused()),
                },
                super::MIX_FIELDS => match <[_; 4]>::try_from(args) {
                    Ok(
                        [
                            Value::Bytes(bytes),
                            Value::Int(scale),
                            Value::Int(offset),
                            Value::Int(stride),
                        ],
                    ) => {
                        // moved bytes change where they are; lent ones are
                        // copied first, as the VM keeps them
                        let mut bytes = bytes.into_owned();
                        super::mix(&mut bytes, scale, offset, stride)?;
                        Ok(Value::Bytes(bytes.into()))
                    }
                    _ => Err(refused()),
                },
                super::FILLED => match args.as_slice() {
                    [Value::Int(size), Value::Int(byte)] => {
                        Ok(Value::Bytes(super::filled(*size, *byte)?.into()))
                    }
                    _ => Err(refused()),
                },
                _ => Err(refused()),
            }
        }
    }

    export_vm_plugin!(Sample);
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
        assert_eq!(filled(3, 0x161), Ok(vec![0x61; 3]));
        assert!(filled(-1, 0).is_err());
    }
}
