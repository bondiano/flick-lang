//! Strict RFC 8949 §4.2.1 canonical CBOR codec for semantic code identities (D04).
//!
//! Every accepted byte sequence has a single valid encoding:
//! - integers and lengths use their shortest CBOR head;
//! - arrays, maps, byte strings, and text strings use definite lengths only;
//! - text strings are valid UTF-8;
//! - map keys are unique and sorted in ascending bytewise order of their
//!   canonical CBOR encodings;
//! - raw CBOR floats, CBOR semantic tags, and simple values other than `false`,
//!   `true`, and `null` are rejected;
//! - decoding enforces byte, nesting-depth, and item ceilings before allocating
//!   container storage, and rejects trailing bytes.
//!
//! # Examples
//!
//! ```
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! use flick_core::ir::identity::{
//!     CborValue, DecodeLimits, decode_canonical, decode_frame, encode_canonical, encode_frame,
//! };
//!
//! let payload = CborValue::try_map([
//!     (CborValue::from("b"), CborValue::from(2_i32)),
//!     (CborValue::from("a"), CborValue::from(1_i32)),
//! ])?;
//! let bytes = encode_frame("flick:example:v1", 1, &payload)?;
//! let round_tripped = decode_canonical(&bytes, DecodeLimits::DEFAULT)?;
//! assert_eq!(encode_canonical(&round_tripped), bytes);
//!
//! let frame = decode_frame(&bytes, "flick:example:v1", 1, DecodeLimits::DEFAULT)?;
//! assert_eq!(frame.schema, 1);
//! assert_eq!(frame.payload, payload);
//! # Ok(())
//! # }
//! ```

mod decode;
mod encode;
mod error;
mod semantic;
mod value;
mod verify;

pub use decode::{decode_canonical, decode_frame};
pub(super) use encode::stream_bytes_frame;
pub use encode::{encode_canonical, encode_canonical_into, encode_frame};
pub use error::{CborError, DecodeLimits, DecodedFrame, FrameError, LimitKind};
pub use semantic::{
    CANONICAL_F32_NAN_BITS, CANONICAL_F64_NAN_BITS, CanonicalBigInt, Sign, TAG_BIGINT, TAG_FLOAT32,
    TAG_FLOAT64,
};
pub use value::{CanonicalKey, CborValue};
#[cfg(all(test, feature = "native-project"))]
pub(super) use verify::verify_canonical;
pub(super) use verify::{byte_payload, verify_frame};

const MAJOR_UNSIGNED: u8 = 0;
const MAJOR_NEGATIVE: u8 = 1;
const MAJOR_BYTES: u8 = 2;
const MAJOR_TEXT: u8 = 3;
const MAJOR_ARRAY: u8 = 4;
const MAJOR_MAP: u8 = 5;
const MAJOR_TAG: u8 = 6;
const MAJOR_SIMPLE: u8 = 7;

const SIMPLE_FALSE: u8 = 20;
const SIMPLE_TRUE: u8 = 21;
const SIMPLE_NULL: u8 = 22;

const MAX_INLINE_ARG: u8 = 23;
const AI_UINT8: u8 = 24;
const AI_UINT16: u8 = 25;
const AI_UINT32: u8 = 26;
const AI_UINT64: u8 = 27;
const AI_INDEFINITE: u8 = 31;

fn len_as_u64(len: usize) -> u64 {
    u64::try_from(len).expect("in-memory slice length fits in u64")
}
