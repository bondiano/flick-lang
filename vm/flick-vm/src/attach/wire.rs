//! Wire types, CBOR payload encoding, and client/server bytecode verification for `flick-attach/0.1`.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use flick_core::iface::Interface;
use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Name, Operation, Program,
};
use flick_core::ir::{Lit, cbor};
use flick_core::repl::debug_command::DebugCommand;
use flick_core::repl::{PrintLimits, PrintableValue};
use flick_core::types::Type;
use serde::Serialize;
use serde::de::DeserializeOwned;

use crate::debug::MachineStep;
use crate::engine::opcode::PrepareError;
use crate::engine::session as engine_session;
use crate::image::ImageHash;
use crate::sandbox::{verify_bytecode, verify_cbor_budget};
use crate::session::{
    EvalOutcome, MigrationBatchRequest, StateMigration, SwapBinding, SwapDefinitionsRequest,
};

/// Wire protocol version identifier negotiated during `describe`.
pub const PROTOCOL_VERSION: &str = "flick-attach/0.1";

/// Formats a 32-byte [`ImageHash`] as lowercase hexadecimal.
#[must_use]
pub fn hash_to_hex(hash: &ImageHash) -> String {
    let mut out = String::with_capacity(64);
    for b in hash {
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Encodes raw bytes as standard Base64.
#[must_use]
pub fn encode_bytes_b64(bytes: &[u8]) -> String {
    BASE64.encode(bytes)
}

/// Decodes raw bytes from standard Base64.
///
/// # Errors
///
/// Returns an error string if Base64 decoding fails.
pub fn decode_bytes_b64(encoded: &str, label: &str) -> Result<Vec<u8>, String> {
    BASE64
        .decode(encoded.trim())
        .map_err(|err| format!("invalid base64 in {label}: {err}"))
}

/// Encodes `value` as CBOR and wraps the bytes in standard Base64.
///
/// # Errors
///
/// Returns an error string if CBOR serialization fails.
pub fn encode_cbor_b64<T: Serialize>(value: &T) -> Result<String, String> {
    let mut bytes = Vec::new();
    ciborium::into_writer(value, &mut bytes)
        .map_err(|err| format!("CBOR serialization failed: {err}"))?;
    Ok(BASE64.encode(bytes))
}

/// Decodes Base64 + CBOR bytes after enforcing `#992`'s [`verify_cbor_budget`]
/// (`MAX_IMAGE_BYTES` and `MAX_CBOR_DEPTH`).
///
/// # Errors
///
/// Returns an error string if Base64 decoding fails, the CBOR budget is exceeded,
/// or deserialization fails.
pub fn decode_cbor_b64<T: DeserializeOwned>(encoded: &str, label: &str) -> Result<T, String> {
    let bytes = BASE64
        .decode(encoded.trim())
        .map_err(|err| format!("invalid base64 in {label}: {err}"))?;
    verify_cbor_budget(&bytes, label).map_err(|err| format!("CBOR budget check failed: {err}"))?;
    cbor::read(&mut bytes.as_slice())
        .map_err(|err| format!("CBOR deserialization failed in {label}: {err}"))
}

/// Compiles and verifies Engine register bytecode on the client (or server) for
/// `program`, stubbing any `external_globals` that live on the remote VM session.
///
/// Returns `Ok(true)` when Engine preparation and [`verify_bytecode`] succeed,
/// `Ok(false)` when `program` uses a Reference-only operation (such as `ForeignCall`),
/// or `Err` if IR validation or bytecode verification fails.
///
/// # Errors
///
/// Returns an error description if `program` is malformed or bytecode verification fails.
pub fn prepare_client_bytecode(
    program: &Program,
    entry: &Name,
    external_globals: &BTreeSet<Name>,
) -> Result<bool, String> {
    let mut standalone = program.clone();
    let defined: BTreeSet<Name> = standalone.globals.iter().map(|g| g.name.clone()).collect();
    let mut referenced_ext = BTreeSet::new();
    for func in standalone.functions.values() {
        collect_external_refs(&func.body, &defined, external_globals, &mut referenced_ext);
    }
    if !referenced_ext.is_empty() {
        let mut next_code = standalone
            .functions
            .keys()
            .next_back()
            .map_or(0, |last| last.saturating_add(1));
        for ext_name in referenced_ext {
            let stub_code = next_code;
            next_code = next_code
                .checked_add(1)
                .ok_or_else(|| "CodeId overflow while building attach bytecode stub".to_owned())?;
            standalone.functions.insert(
                stub_code,
                Function {
                    params: Vec::new(),
                    body: Block {
                        instructions: vec![Instruction::Let {
                            binding: 0,
                            value: Operation::Literal(Lit::Unit),
                        }],
                        exit: Exit::Return(0),
                    },
                },
            );
            standalone.globals.push(Global {
                name: ext_name,
                initializer: stub_code,
            });
        }
    }
    let extra = BTreeSet::new();
    #[cfg(feature = "vm-plugins")]
    let prep = engine_session::prepare_session_for_plugins(&standalone, entry, None, &extra);
    #[cfg(not(feature = "vm-plugins"))]
    let prep = engine_session::prepare_session(&standalone, entry, None, &extra);
    match prep {
        Ok(prepared) => {
            verify_bytecode(&prepared)
                .map_err(|err| format!("bytecode verification failed: {err}"))?;
            Ok(true)
        }
        Err(PrepareError::Unsupported { .. }) => Ok(false),
        Err(err) => Err(format!("bytecode preparation failed: {err}")),
    }
}

fn collect_external_refs(
    block: &Block,
    defined: &BTreeSet<Name>,
    external_globals: &BTreeSet<Name>,
    out: &mut BTreeSet<Name>,
) {
    for inst in &block.instructions {
        if let Instruction::Let {
            value: Operation::Global(name),
            ..
        } = inst
            && !defined.contains(name)
            && external_globals.contains(name)
        {
            out.insert(name.clone());
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_external_refs(then_, defined, external_globals, out);
        collect_external_refs(else_, defined, external_globals, out);
    }
}

/// Summary of one module loaded in the attached VM process.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachModuleInfo {
    pub name: String,
    pub package: Option<String>,
    /// CBOR + Base64 encoded public [`Interface`].
    pub interface_b64: String,
    /// CBOR + Base64 encoded full declarations [`Interface`].
    pub declarations_b64: String,
}

/// Summary of one top-level global binding in the attached VM process.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachGlobalInfo {
    pub module: String,
    pub name: String,
    pub signature: Option<String>,
    pub initialized: bool,
}

/// Handshake and module-interface snapshot returned by `"describe"`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachDescribeResult {
    pub protocol: String,
    pub compiler_hash: String,
    pub memory_ir_hash: String,
    pub entry_module: Option<String>,
    pub modules: Vec<AttachModuleInfo>,
    pub globals: Vec<AttachGlobalInfo>,
    pub known_globals: Vec<Name>,
}

/// Parameters for `"listGlobals"`.
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct AttachListGlobalsParams {
    pub module: Option<String>,
}

/// Result of `"listGlobals"`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachListGlobalsResult {
    pub modules: Vec<String>,
    pub globals: Vec<AttachGlobalInfo>,
}

/// Parameters for `"showValue"`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachShowValueRequest {
    pub module: String,
    pub name: String,
    pub limits: PrintLimits,
}

/// Result of `"showValue"`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachShowValueResponse {
    pub found: bool,
    pub value: Option<PrintableValue>,
    pub scheme_b64: Option<String>,
    pub error: Option<String>,
}

/// Evaluation kind sent in [`AttachEvalRequest`].
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub enum AttachEvalKind {
    Expression {
        await_task: bool,
        show_fn: Option<String>,
        value_type_b64: Option<String>,
    },
    Declarations {
        entries: Vec<Name>,
    },
    LetBang {
        rhs_entry: Name,
        val_entry: Name,
        binders: Vec<(Name, Option<String>)>,
        await_task: bool,
    },
}

/// Parameters of `"debug/command"`; its names are qualified.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachDebugRequest {
    pub command: DebugCommand,
}

/// Whether the attached program runs.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum AttachRunState {
    Running,
    /// Every fiber waits until the controller lets the program run on.
    Paused {
        report: String,
        /// `Module.fn:42`, for a prompt.
        location: Option<String>,
        /// The step of a machine that the stop is at.
        step: Option<Box<MachineStep>>,
    },
}

/// Result of `"debug/command"`, `"debug/state"` and `"debug/release"`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachDebugReply {
    /// What the command prints.
    pub output: Option<String>,
    pub state: AttachRunState,
}

/// Result of `"debug/claim"`: what the controller can stop on.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachClaimResult {
    /// How long a pause lasts without a command before the program runs on.
    pub pause_seconds: u64,
    /// Whether the program knows the lines of its sources.
    pub lines: bool,
    /// The `machine` blocks that have code to stop in.
    pub machines: Vec<AttachMachine>,
}

/// A `machine` block of the program.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct AttachMachine {
    pub module: String,
    /// `None` in a program started without its sources.
    pub source: Option<AttachMachineSource>,
}

/// The text that a block was compiled from. The places of a stop are in it.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct AttachMachineSource {
    pub path: String,
    /// Its SHA-256 in hexadecimal.
    pub digest: String,
}

/// Verified bytecode & memory-IR evaluation request sent by `flick repl --attach`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachEvalRequest {
    pub compiler_hash: String,
    pub memory_ir_hash: String,
    pub module: String,
    pub entry: Name,
    pub program_b64: String,
    pub bytecode_verified: bool,
    pub interface_b64: Option<String>,
    pub kind: AttachEvalKind,
    pub limits: PrintLimits,
}

/// Serializable evaluation outcome returned by `"eval"`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub enum AttachEvalOutcomeWire {
    Value {
        value: PrintableValue,
        stdout: String,
    },
    Declaration {
        stdout: String,
    },
    LetBang {
        bound: Vec<(String, PrintableValue)>,
        stdout: String,
    },
    TypedError {
        rendered: String,
        stdout: String,
    },
    UnhandledEffect {
        effect: String,
        op: String,
        stdout: String,
    },
    Interrupted {
        stdout: String,
    },
    CapabilityDenied {
        capability: String,
        binding: String,
        stdout: String,
    },
    LimitExceeded {
        kind: String,
        message: String,
        stdout: String,
    },
    Fault {
        message: String,
        stdout: String,
    },
}

impl AttachEvalOutcomeWire {
    #[must_use]
    pub fn from_eval_outcome(outcome: EvalOutcome) -> Self {
        match outcome {
            EvalOutcome::Value { rendered, stdout } => Self::Value {
                value: PrintableValue::Shown(rendered),
                stdout,
            },
            EvalOutcome::Declaration { stdout } => Self::Declaration { stdout },
            EvalOutcome::TypedError { rendered, stdout } => Self::TypedError { rendered, stdout },
            EvalOutcome::UnhandledEffect { effect, op, stdout } => {
                Self::UnhandledEffect { effect, op, stdout }
            }
            EvalOutcome::Interrupted { stdout } => Self::Interrupted { stdout },
            EvalOutcome::CapabilityDenied {
                capability,
                binding,
                stdout,
                ..
            } => Self::CapabilityDenied {
                capability: capability.as_str().to_owned(),
                binding,
                stdout,
            },
            EvalOutcome::LimitExceeded {
                kind,
                message,
                stdout,
            } => Self::LimitExceeded {
                kind: kind.as_str().to_owned(),
                message,
                stdout,
            },
            EvalOutcome::Fault { message, stdout } => Self::Fault { message, stdout },
        }
    }
}

/// Response returned by `"eval"`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachEvalResponse {
    pub outcome: AttachEvalOutcomeWire,
    pub known_globals: Vec<Name>,
}

/// Serializable wire representation of a [`SwapDefinitionsRequest`].
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachSwapPayload {
    pub incoming: Program,
    pub targets: Vec<(Name, Option<Type>, Option<Type>)>,
    pub updated_interfaces: Vec<Interface>,
    pub eager_initialize: bool,
}

impl AttachSwapPayload {
    #[must_use]
    pub fn into_request(self) -> (SwapDefinitionsRequest, Vec<(Name, Type)>) {
        let mut old_schemes = Vec::new();
        let mut bindings = Vec::with_capacity(self.targets.len());
        for (name, old_scheme, new_scheme) in self.targets {
            if let Some(old) = old_scheme {
                old_schemes.push((name.clone(), old));
            }
            bindings.push(SwapBinding { name, new_scheme });
        }
        let mut req = SwapDefinitionsRequest::new(self.incoming, bindings)
            .with_interfaces(self.updated_interfaces);
        if !self.eager_initialize {
            req = req.deferred();
        }
        (req, old_schemes)
    }
}

/// Serializable wire representation of one [`StateMigration`].
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachStateMigrationPayload {
    pub cell: Name,
    pub is_ref: bool,
    pub old_ty: Type,
    pub new_ty: Type,
    pub migrate_scheme: Option<Type>,
    pub migrate_entry: Name,
    pub migrate_program: Program,
}

/// Serializable wire representation of a [`MigrationBatchRequest`].
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachMigrationBatchPayload {
    pub migrations: Vec<AttachStateMigrationPayload>,
    pub fuel_limit: u64,
}

impl AttachMigrationBatchPayload {
    #[must_use]
    pub fn into_batch(self) -> (MigrationBatchRequest, Vec<(Name, Type, bool)>) {
        let mut cell_specs = Vec::with_capacity(self.migrations.len());
        let mut steps = Vec::with_capacity(self.migrations.len());
        for item in self.migrations {
            cell_specs.push((item.cell.clone(), item.old_ty.clone(), item.is_ref));
            steps.push(StateMigration {
                cell: item.cell,
                old_ty: item.old_ty,
                new_ty: item.new_ty,
                migrate_scheme: item.migrate_scheme,
                migrate_entry: item.migrate_entry,
                migrate_program: item.migrate_program,
            });
        }
        (
            MigrationBatchRequest::with_fuel(steps, self.fuel_limit),
            cell_specs,
        )
    }
}

/// Verified hot-swap and/or state-cell migration request sent by `flick repl --attach`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachHotSwapRequest {
    pub compiler_hash: String,
    pub memory_ir_hash: String,
    pub swap_b64: Option<String>,
    pub migration_b64: Option<String>,
    pub commit_interface_b64: Option<String>,
    /// Optional post-migration alias `(program_b64, from, to, new_scheme_b64)`.
    pub alias_global: Option<(String, Name, Name, Option<String>)>,
}

/// Response returned by `"hotSwap"`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachHotSwapResponse {
    pub swapped_bindings: Vec<Name>,
    pub invalidated_bindings: Vec<Name>,
    pub migrated_cells: Vec<(Name, usize)>,
    pub bytecode_verified: bool,
    pub known_globals: Vec<Name>,
}

/// Parameters for `"saveImage"`.
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct AttachSaveImageRequest {
    /// Optional entry module override (`<module>.main`); defaults to the
    /// running process's entry module.
    pub entry_module: Option<String>,
}

/// One live host resource omitted when snapshotting a running VM to `.fvm`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct AttachSkippedResource {
    pub name: String,
    pub kind: String,
    pub reason: String,
}

/// Result returned by `"saveImage"`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AttachSaveImageResponse {
    /// Standard Base64-encoded `.fvm` image bytes.
    pub image_b64: String,
    /// Number of modules stored in the saved image.
    pub module_count: usize,
    /// Number of pre-initialized globals captured in the warm image.
    pub global_count: usize,
    /// Entry global recorded in the image manifest, if any.
    pub entry: Option<Name>,
    /// Live host resources omitted because OS handles are never serialized.
    pub skipped_resources: Vec<AttachSkippedResource>,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub(super) struct AuthParams {
    pub(super) token: String,
}
