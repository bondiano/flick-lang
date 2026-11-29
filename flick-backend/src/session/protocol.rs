//! Versioned length-prefixed CBOR stdio protocol between the Flick REPL host
//! and an external backend session runner process.
//!
//! Wire format on both stdin (Host -> Runner) and stdout (Runner -> Host):
//! - 4-byte unsigned big-endian payload length (`u32`, must be `1..=MAX_FRAME_BYTES`)
//! - CBOR-encoded payload (`HostMessage` or `RunnerMessage`)

use std::error;
use std::fmt;
use std::io::{self, Read, Write};

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

/// Current stdio session wire protocol version.
pub const PROTOCOL_VERSION: u32 = 1;

/// Maximum accepted single frame payload size (64 MiB).
pub const MAX_FRAME_BYTES: u32 = 64 * 1024 * 1024;

/// Errors produced while framing, encoding, decoding, or handshaking the stdio protocol.
#[derive(Debug)]
pub enum ProtocolError {
    Eof,
    Io(io::Error),
    InvalidLength(u32),
    Encode(String),
    Decode(String),
    VersionMismatch { host: u32, runner: u32 },
    UnexpectedMessage(String),
}

impl fmt::Display for ProtocolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Eof => f.write_str("session runner closed the stream unexpectedly"),
            Self::Io(err) => write!(f, "session protocol I/O error: {err}"),
            Self::InvalidLength(len) => write!(
                f,
                "invalid session protocol frame length {len} (expected 1..={MAX_FRAME_BYTES})"
            ),
            Self::Encode(err) => write!(f, "failed to encode CBOR session frame: {err}"),
            Self::Decode(err) => write!(f, "failed to decode CBOR session frame: {err}"),
            Self::VersionMismatch { host, runner } => write!(
                f,
                "session protocol version mismatch: host version {host}, runner version {runner}"
            ),
            Self::UnexpectedMessage(why) => write!(f, "unexpected session message: {why}"),
        }
    }
}

impl error::Error for ProtocolError {}

impl From<io::Error> for ProtocolError {
    fn from(err: io::Error) -> Self {
        if err.kind() == io::ErrorKind::UnexpectedEof {
            Self::Eof
        } else {
            Self::Io(err)
        }
    }
}

/// Validates that `runner` matches `host`, failing with an error naming both versions.
pub fn check_protocol_version(host: u32, runner: u32) -> Result<(), ProtocolError> {
    if host == runner {
        Ok(())
    } else {
        Err(ProtocolError::VersionMismatch { host, runner })
    }
}

/// Extraction limits communicated to a session runner when encoding printable values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct WirePrintLimits {
    pub max_depth: usize,
    pub max_list_items: usize,
    pub max_record_fields: usize,
}

impl Default for WirePrintLimits {
    fn default() -> Self {
        Self {
            max_depth: 16,
            max_list_items: 100,
            max_record_fields: 64,
        }
    }
}

/// Structural type hint carried in [`TypeDescriptor`] so runners can distinguish
/// runtime-aliased representations (`Int64`/`UInt64` vs `BigInt`, tuples vs lists,
/// opaque handles, and nested records/refs) without guessing.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ValueShape {
    Unit,
    Int64,
    #[serde(rename = "uint64")]
    UInt64,
    #[serde(rename = "bigint")]
    BigInt,
    Float,
    List {
        elem: Box<ValueShape>,
    },
    Tuple {
        items: Vec<ValueShape>,
    },
    Record {
        fields: Vec<(String, ValueShape)>,
    },
    Ref {
        inner: Box<ValueShape>,
    },
    Opaque {
        name: String,
    },
    Function,
    Task,
    Dynamic,
}

/// Expected result type metadata supplied by the host in an `eval` frame.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeDescriptor {
    /// Human-readable Flick type string (e.g. `"Int"`, `"List Int"`, `"a -> a"`).
    pub display: String,
    /// Short type name when the outer type is opaque to the current module.
    #[serde(default)]
    pub opaque_name: Option<String>,
    /// Whether the expected value type is a function type.
    #[serde(default)]
    pub is_function: bool,
    /// Human-readable error row type when `is_task` is true and typed errors exist.
    #[serde(default)]
    pub error_display: Option<String>,
    /// Optional recursive structural shape for faithful value encoding.
    #[serde(default)]
    pub shape: Option<ValueShape>,
}

/// Wire representation of a typed printable Flick value matching `flick_core::repl::PrintableValue`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum WireValue {
    Unit,
    Bool {
        value: bool,
    },
    Number {
        text: String,
    },
    String {
        value: String,
    },
    List {
        items: Vec<WireValue>,
        #[serde(default)]
        truncated: usize,
    },
    Tuple {
        items: Vec<WireValue>,
    },
    Record {
        fields: Vec<(String, WireValue)>,
        #[serde(default)]
        truncated: usize,
    },
    Constructor {
        name: String,
        fields: Vec<WireValue>,
    },
    Function,
    Task,
    Ref {
        inner: Box<WireValue>,
    },
    Opaque {
        type_name: String,
    },
    Shown {
        text: String,
    },
    Cycle,
    Ellipsis,
}

/// Messages sent from the Flick REPL host to a session runner over stdin.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum HostMessage {
    /// Startup protocol version handshake.
    Hello {
        protocol_version: u32,
        #[serde(default)]
        mode: String,
    },
    /// Load a chunk artifact (`live`) or whole session program (`replay`).
    Load {
        phrase_id: u32,
        module: String,
        path: String,
    },
    /// Evaluate a loaded phrase module or its entry symbol.
    Eval {
        phrase_id: u32,
        module: String,
        #[serde(default)]
        entry: Option<String>,
        #[serde(default)]
        is_task: bool,
        #[serde(default)]
        show_entry: Option<String>,
        #[serde(default)]
        expected_type: Option<TypeDescriptor>,
        #[serde(default)]
        limits: Option<WirePrintLimits>,
        #[serde(default)]
        action: Option<String>,
    },
    /// Cooperative interrupt request relayed from host Ctrl-C / `SIGINT`.
    Interrupt {
        #[serde(default)]
        phrase_id: Option<u32>,
    },
    /// Liveness probe.
    Ping { seq: u64 },
    /// Graceful runner shutdown.
    Shutdown,
}

/// Evaluation outcome carried by [`RunnerMessage::Result`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum EvalResult {
    Value {
        value: WireValue,
    },
    Declaration,
    TypedError {
        rendered: String,
        #[serde(default)]
        error_type: Option<String>,
    },
    UnhandledEffect {
        effect: String,
        op: String,
    },
    Fault {
        message: String,
    },
}

/// Messages sent from a session runner to the Flick REPL host over stdout.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum RunnerMessage {
    /// Handshake reply announcing the runner's protocol version.
    Ready { protocol_version: u32 },
    /// Confirmation that `Load` succeeded.
    Loaded { phrase_id: u32 },
    /// Result of evaluating a phrase.
    Result {
        phrase_id: u32,
        outcome: EvalResult,
        #[serde(default)]
        stdout: String,
        #[serde(default)]
        stderr: String,
        #[serde(default)]
        elapsed_ms: u64,
        #[serde(default)]
        build_ms: Option<u64>,
        #[serde(default)]
        run_ms: Option<u64>,
    },
    /// Reply to `Ping`.
    Pong { seq: u64 },
    /// Confirmation that an in-flight evaluation was interrupted.
    Interrupted {
        #[serde(default)]
        phrase_id: Option<u32>,
        finalized: bool,
        #[serde(default)]
        stdout: String,
        #[serde(default)]
        stderr: String,
        #[serde(default)]
        elapsed_ms: u64,
    },
    /// Protocol or runner-level error.
    Error { message: String },
}

/// Encodes `message` as CBOR and writes a 4-byte big-endian length-prefixed frame.
pub fn write_frame<W: Write, T: Serialize>(
    writer: &mut W,
    message: &T,
) -> Result<(), ProtocolError> {
    let mut payload = Vec::new();
    ciborium::into_writer(message, &mut payload)
        .map_err(|e| ProtocolError::Encode(e.to_string()))?;
    let len = u32::try_from(payload.len())
        .ok()
        .filter(|&n| (1..=MAX_FRAME_BYTES).contains(&n))
        .ok_or_else(|| {
            ProtocolError::InvalidLength(u32::try_from(payload.len()).unwrap_or(u32::MAX))
        })?;
    writer.write_all(&len.to_be_bytes())?;
    writer.write_all(&payload)?;
    writer.flush()?;
    Ok(())
}

/// Reads one 4-byte big-endian length-prefixed CBOR frame and decodes it as `T`.
pub fn read_frame<R: Read, T: DeserializeOwned>(reader: &mut R) -> Result<T, ProtocolError> {
    let mut header = [0_u8; 4];
    match reader.read_exact(&mut header) {
        Ok(()) => {}
        Err(err) if err.kind() == io::ErrorKind::UnexpectedEof => return Err(ProtocolError::Eof),
        Err(err) => return Err(ProtocolError::Io(err)),
    }
    let len = u32::from_be_bytes(header);
    if len == 0 || len > MAX_FRAME_BYTES {
        return Err(ProtocolError::InvalidLength(len));
    }
    let mut payload = vec![0_u8; len as usize];
    reader.read_exact(&mut payload)?;
    ciborium::from_reader(payload.as_slice()).map_err(|e| ProtocolError::Decode(e.to_string()))
}
