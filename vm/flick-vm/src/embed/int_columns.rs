//! Opt-in, bounded operations on packed signed integer columns.
//!
//! Register before loading images. The program chooses each operation and owns
//! the resulting immutable Bytes. No host handles, per-row callbacks or state
//! survive a call. Like other synchronous embed services, these operations
//! complete inside one host call, outside the interpreter's step counter.

use super::device::Service;
use super::{EmbedError, EmbedValue as V, EmbeddedVm, HostCallOutcome};

/// Upper bound on elements per synchronous operation, including scratch space
/// for sorting. A result occupies at most 1 MiB (16 bytes per decimal pair).
pub const MAX_ROWS: usize = 65_536;

/// Include this service explicitly when restricting calls with a manifest.
pub const SERVICE: Service = Service {
    namespace: "host:int-columns",
    functions: &[
        ("range", "Int -> Int -> Bytes"),
        ("add", "Int -> Bytes -> Bytes"),
        ("multiply", "Int -> Bytes -> Bytes"),
        ("remainder", "Int -> Bytes -> Bytes"),
        ("sort", "Bytes -> Bytes"),
        ("select", "Bytes -> Bytes -> Bytes"),
        ("sum", "Bytes -> Int"),
        ("decimal_pairs", "Bytes -> Bytes -> Bytes"),
    ],
};

/// Registers the service on this VM only. Columns are little-endian i32s.
/// `range` has an exclusive upper bound, `select` keeps nonzero mask entries.
/// `decimal_pairs` emits each key followed by a one-byte length and the ASCII
/// decimal representation of the corresponding value, without padding.
pub fn register(vm: &mut EmbeddedVm) -> Result<(), EmbedError> {
    // A conflicting image must leave previously installed callbacks intact.
    for &(name, signature) in SERVICE.functions {
        vm.host_registry
            .validate_registration(SERVICE.namespace, name, signature)?;
    }
    for &(name, signature) in SERVICE.functions {
        vm.register_host_fn(SERVICE.namespace, name, signature, move |_, args| {
            run(name, args).map(HostCallOutcome::Ready)
        })?;
    }
    Ok(())
}

fn column(bytes: &[u8]) -> Result<&[[u8; 4]], String> {
    let (words, tail) = bytes.as_chunks::<4>();
    if !tail.is_empty() || words.len() > MAX_ROWS {
        return Err("invalid integer column size".into());
    }
    Ok(words)
}

fn pack(values: impl Iterator<Item = i32>) -> V {
    V::Bytes(values.flat_map(i32::to_le_bytes).collect())
}

// A histogram avoids comparisons on dense IDs. Count every occurrence,
// falling back to signed comparison sort for any value outside 0..len.
fn sort(words: &[[u8; 4]]) -> V {
    let mut counts = vec![0_u32; words.len()];
    for &word in words {
        let index = u32::from_le_bytes(word) as usize;
        let Some(count) = counts.get_mut(index) else {
            let mut values: Vec<_> = words.iter().copied().map(i32::from_le_bytes).collect();
            values.sort_unstable();
            return pack(values.into_iter());
        };
        *count += 1;
    }
    let mut bytes = Vec::with_capacity(words.len() * 4);
    for (key, &count) in (0_i32..).zip(&counts) {
        for _ in 0..count {
            bytes.extend_from_slice(&key.to_le_bytes());
        }
    }
    V::Bytes(bytes)
}

fn run(name: &str, args: &[V]) -> Result<V, String> {
    match (name, args) {
        ("range", [V::Int(start), V::Int(end)]) => {
            let range = *start..*end;
            if range.size_hint().1.is_none_or(|n| n > MAX_ROWS) {
                return Err("integer range too large".into());
            }
            Ok(pack(range))
        }
        (op, [V::Int(n), V::Bytes(bytes)]) => {
            let values = column(bytes)?.iter().copied().map(i32::from_le_bytes);
            match op {
                "add" => Ok(pack(values.map(|v| v.wrapping_add(*n)))),
                "multiply" => Ok(pack(values.map(|v| v.wrapping_mul(*n)))),
                // Flick Int remainder is total, including MIN % -1 and x % 0.
                "remainder" => Ok(pack(values.map(|v| v.checked_rem(*n).unwrap_or(0)))),
                _ => Err("unknown integer column operation".into()),
            }
        }
        ("sort", [V::Bytes(bytes)]) => Ok(sort(column(bytes)?)),
        ("sum", [V::Bytes(bytes)]) => Ok(V::Int(
            column(bytes)?
                .iter()
                .copied()
                .map(i32::from_le_bytes)
                .fold(0, i32::wrapping_add),
        )),
        (op, [V::Bytes(left), V::Bytes(right)]) => {
            let (left, right) = (column(left)?, column(right)?);
            if left.len() != right.len() {
                return Err("integer column lengths differ".into());
            }
            let pairs = left.iter().zip(right);
            let mut out = Vec::with_capacity(right.len() * if op == "select" { 4 } else { 16 });
            match op {
                "select" => {
                    for (mask, word) in pairs {
                        if *mask != [0; 4] {
                            out.extend_from_slice(word);
                        }
                    }
                }
                "decimal_pairs" => {
                    for (key, value) in pairs {
                        out.extend_from_slice(key);
                        append_decimal(&mut out, i32::from_le_bytes(*value));
                    }
                }
                _ => return Err("unknown integer column operation".into()),
            }
            Ok(V::Bytes(out))
        }
        _ => Err("invalid integer column arguments".into()),
    }
}

fn append_decimal(out: &mut Vec<u8>, value: i32) {
    let mut buffer = [0; 11];
    let mut start = buffer.len();
    let mut n = value.unsigned_abs();
    loop {
        start -= 1;
        buffer[start] = b'0' + u8::try_from(n % 10).expect("decimal digit");
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if value < 0 {
        start -= 1;
        buffer[start] = b'-';
    }
    let digits = &buffer[start..];
    out.push(u8::try_from(digits.len()).expect("signed decimal fits in 11 bytes"));
    out.extend_from_slice(digits);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(xs: &[i32]) -> V {
        V::Bytes(xs.iter().flat_map(|x| x.to_le_bytes()).collect())
    }

    #[test]
    fn exclusive_ranges_and_flick_arithmetic() {
        assert_eq!(
            run("range", &[V::Int(-1), V::Int(2)]),
            Ok(words(&[-1, 0, 1]))
        );
        assert_eq!(run("range", &[V::Int(10), V::Int(-1)]), Ok(words(&[])));
        assert_eq!(
            run("add", &[V::Int(1), words(&[i32::MAX])]),
            Ok(words(&[i32::MIN]))
        );
        assert_eq!(
            run("multiply", &[V::Int(2), words(&[-9, i32::MAX])]),
            Ok(words(&[-18, -2]))
        );
        assert_eq!(run("sum", &[words(&[i32::MIN, -1])]), Ok(V::Int(i32::MAX)));
        for divisor in [-1, 0] {
            assert_eq!(
                run("remainder", &[V::Int(divisor), words(&[i32::MIN, 5])]),
                Ok(words(&[0, 0]))
            );
        }
        assert_eq!(
            run("remainder", &[V::Int(3), words(&[-5, 5])]),
            Ok(words(&[-2, 2]))
        );
    }

    #[test]
    fn signed_sort_mask_and_variable_width_output() {
        assert_eq!(
            run("sort", &[words(&[2, 0, 3, 0])]),
            Ok(words(&[0, 0, 2, 3]))
        );
        assert_eq!(
            run("sort", &[words(&[4, -1, 4, i32::MIN])]),
            Ok(words(&[i32::MIN, -1, 4, 4]))
        );
        assert_eq!(
            run("select", &[words(&[0, -1, 2]), words(&[4, 9, 3])]),
            Ok(words(&[9, 3]))
        );
        let labels = run("decimal_pairs", &[words(&[-1, 2]), words(&[0, i32::MIN])]);
        assert_eq!(
            labels,
            Ok(V::Bytes(
                b"\xff\xff\xff\xff\x010\x02\0\0\0\x0b-2147483648".to_vec()
            ))
        );
    }

    #[test]
    fn malformed_columns_fail_before_work() {
        assert!(run("range", &[V::Int(i32::MIN), V::Int(i32::MAX)]).is_err());
        assert!(run("range", &[V::Int(0), V::Int(65_536)]).is_ok());
        assert!(run("sort", &[V::Bytes(vec![0; 4 * (MAX_ROWS + 1)])]).is_err());
        assert!(run("sum", &[V::Bytes(vec![0; 3])]).is_err());
        for op in ["select", "decimal_pairs"] {
            assert!(run(op, &[words(&[]), words(&[1])]).is_err());
        }
    }
}
