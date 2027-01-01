//! JSON that this compiler wrote, which nests as deep as the types and the
//! code of a program do: deeper than a reader of JSON allows by itself.

use std::panic::resume_unwind;
use std::thread::Builder;
use std::{iter, thread};

use serde::de::DeserializeOwned;
use serde_json::Deserializer;

/// How deep JSON may nest to be kept: as the code of some 10,000 operators in
/// a row does.
pub(super) const DEEPEST: usize = 40_000;

/// How deep JSON may nest to be read on the stack of any thread.
const SHALLOW: usize = 120;

/// The stack that a level of nesting takes at most, in a debug build.
const LEVEL: usize = 32 << 10;

/// How deep the values of `json` nest.
pub(super) fn nesting(json: &[u8]) -> usize {
    let (mut depth, mut deepest) = (0_usize, 0);
    let mut bytes = json.iter();
    while let Some(byte) = bytes.next() {
        match byte {
            b'[' | b'{' => {
                depth += 1;
                deepest = deepest.max(depth);
            }
            b']' | b'}' => depth = depth.saturating_sub(1),
            b'"' => {
                let inside = iter::from_fn(|| match bytes.next() {
                    Some(b'\\') => bytes.next(),
                    byte => byte.filter(|byte| **byte != b'"'),
                });
                inside.for_each(drop);
            }
            _ => {}
        }
    }
    deepest
}

/// Reads `json`, which nests `depth` deep, on a stack with room for that.
pub(super) fn from_json<T: DeserializeOwned + Send>(
    json: &[u8],
    depth: usize,
) -> serde_json::Result<T> {
    let read = || {
        let mut from = Deserializer::from_slice(json);
        from.disable_recursion_limit();
        T::deserialize(&mut from)
    };
    if depth <= SHALLOW {
        return read();
    }
    thread::scope(|scope| {
        Builder::new()
            .stack_size(depth * LEVEL)
            .spawn_scoped(scope, read)
            .expect("a thread for deep code")
            .join()
            .unwrap_or_else(|panic| resume_unwind(panic))
    })
}

/// Reads `json`, of which little nests deep.
pub(super) fn read<T: DeserializeOwned + Send>(json: &[u8]) -> serde_json::Result<T> {
    serde_json::from_slice(json).or_else(|error| match nesting(json) {
        depth @ SHALLOW..=DEEPEST => from_json(json, depth),
        _ => Err(error),
    })
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::{DEEPEST, read};

    #[test]
    fn what_nests_deep_is_read_and_what_is_no_json_is_an_error() {
        let nested = |depth: usize| "[".repeat(depth) + &"]".repeat(depth);
        for depth in [1, 127, 128, 1000] {
            assert!(read::<Value>(nested(depth).as_bytes()).is_ok(), "{depth}");
        }
        for text in ["", "]]]", "{\"a", &"[".repeat(1000), &nested(DEEPEST + 1)] {
            assert!(read::<Value>(text.as_bytes()).is_err());
        }
    }
}
