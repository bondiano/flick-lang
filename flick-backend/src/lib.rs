//! The public backend ABI is `flick:backend`, a component world. The native
//! trait uses its exact records for development and parity tests; Rust's ABI
//! is not a separately supported plugin interface.

#[cfg(not(target_arch = "wasm32"))]
mod call_stack;
mod driver;
mod handshake;
#[cfg(feature = "host")]
pub mod host;
mod inputs;
mod request;
pub mod spans;
mod storage;
pub mod units;
pub use storage::{
    check_storage, check_unit_storage, location_requirements_view, storage_requirements,
    storage_requirements_view,
};
mod validate;
mod value_abi;
mod wit;

#[cfg(not(target_arch = "wasm32"))]
pub use driver::{
    CallTimings, CheckCall, Checked, GenerateCall, OperationCalls, StageTimings, UnitCounts,
    UnitStore, emits_units, generate_program_with_timings, generate_units, generate_with_timings,
};
pub use driver::{Failure, Generated, generate, generate_program};
pub use handshake::{handshake, validate_foreign_metadata, validate_options, validate_tags};
pub use inputs::{DeclaredInputs, Inputs, sha256};
pub use request::{
    validate_request, validate_request_program, validate_source_spans, validate_source_spans_view,
};
pub use validate::{
    Limits, Policy, validate_output_paths, validate_result, validate_serialized_size,
};
pub use value_abi::validate_value_abi;

/// The version of the component contract, independent of the portable IR.
pub const VERSION: &str = "0.1.0";

/// A descriptor capability (version `0.1.0`): the backend's `check-target`
/// judges whole programs, so `flick check` and the editor run it for every
/// project, not only for one with foreign items.
pub const CHECK_TARGET_CAPABILITY: &str = "flick.check-target";

/// Capability prefix for a platform that produces artifacts without a host launcher.
pub const BUILD_ONLY_PLATFORM: &str = "flick.build-only.";

/// Capability prefix selecting a declared launch runtime for an individual platform.
pub const LAUNCH_RUNTIME_PLATFORM: &str = "flick.launch-runtime.";

/// A descriptor projection (`version: "0.1.0"`): the backend reads own and
/// built-in module interface side inputs (`ModuleInput.interface` with
/// `InputKind::Interface`). Backends that omit it receive `interface: None`
/// for own and built-in modules; external modules keep their explicit
/// interface ABI.
pub const INTERFACE_PROJECTION: &str = "flick.interface";

/// The version of [`INTERFACE_PROJECTION`].
pub const INTERFACE_PROJECTION_VERSION: &str = "0.1.0";

// Generate the native records from the WIT itself, so the two cannot drift.
#[allow(clippy::all, clippy::pedantic, missing_docs)]
#[doc(hidden)]
pub mod bindings {
    wit_bindgen::generate!({
        world: "backend",
        path: "wit",
        generate_unused_types: true,
        generate_all,
        additional_derives: [serde::Serialize, serde::Deserialize, PartialEq, Eq],
        pub_export_macro: true,
        export_macro_name: "export_component",
        default_bindings_module: "flick_backend::bindings",
    });
}

pub use bindings::flick::backend::types::*;

impl Descriptor {
    /// Whether this backend declares that it reads own and built-in module
    /// interface side inputs (`flick.interface@0.1.0` in `projections`).
    #[must_use]
    pub fn reads_interfaces(&self) -> bool {
        self.projections
            .iter()
            .any(|p| p.name == INTERFACE_PROJECTION && p.version == INTERFACE_PROJECTION_VERSION)
    }
}

/// The id of the shared input of `flick.javascript@0.2.0`, a
/// [`JavascriptSourcePaths`] that each [`JavascriptFile`] indexes.
pub const JAVASCRIPT_SOURCE_PATHS: &str = "javascript/source-paths";

/// The records of the command interface a backend or a plugin implements.
pub mod command {
    pub use crate::bindings::flick::command::types::*;

    impl Plan {
        /// A plan that does nothing.
        pub fn empty() -> Self {
            Self {
                files: vec![],
                steps: vec![],
                diagnostics: vec![],
                stdout: vec![],
                resume: None,
                needs: vec![],
            }
        }
    }

    impl Diagnostic {
        /// An error of the contributor, `code` without its `FLICK-` prefix.
        pub fn error(code: &str, message: String) -> Self {
            Self {
                code: code.into(),
                severity: Severity::Error,
                message,
                notes: vec![],
                span: None,
                help: None,
            }
        }
    }

    /// The answer of a contributor that has no command `name`.
    pub fn unknown(name: &str) -> Vec<Diagnostic> {
        vec![Diagnostic::error(
            "P052",
            format!("this contributor has no command `{name}`"),
        )]
    }

    /// The answer of a contributor that has no template `name`.
    pub fn unknown_template(name: &str, available: &[TemplateDescriptor]) -> Vec<Diagnostic> {
        let message = if available.is_empty() {
            format!("unsupported template `{name}`: this contributor provides no project templates")
        } else {
            let list = available
                .iter()
                .map(|t| format!("  {} — {}", t.name, t.summary))
                .collect::<Vec<_>>()
                .join("\n");
            format!("unsupported template `{name}`; available templates:\n{list}")
        };
        vec![Diagnostic::error("P060", message)]
    }
}

/// Exports the command interface of a component through the [`Backend`]
/// value `$backend`, beside the component's other exports.
#[macro_export]
macro_rules! export_commands {
    ($component:ty, $backend:expr) => {
        impl $crate::bindings::exports::flick::command::command::Guest for $component {
            fn describe() -> ::std::vec::Vec<$crate::command::Descriptor> {
                $crate::Backend::commands(&$backend)
            }
            fn run(
                invocation: $crate::command::Invocation,
            ) -> ::std::result::Result<
                $crate::command::Plan,
                ::std::vec::Vec<$crate::command::Diagnostic>,
            > {
                $crate::Backend::run(&$backend, &invocation)
            }
            fn resume(
                state: ::std::vec::Vec<u8>,
                outputs: ::std::vec::Vec<$crate::command::File>,
                answers: ::std::vec::Vec<$crate::command::Answer>,
            ) -> ::std::result::Result<
                $crate::command::Plan,
                ::std::vec::Vec<$crate::command::Diagnostic>,
            > {
                $crate::Backend::resume(&$backend, state, outputs, answers)
            }
            fn open(
                invocation: $crate::command::Invocation,
            ) -> ::std::result::Result<
                $crate::command::Opened,
                ::std::vec::Vec<$crate::command::Diagnostic>,
            > {
                $crate::Backend::open(&$backend, &invocation)
            }
            fn handle(
                state: ::std::vec::Vec<u8>,
                request: ::std::vec::Vec<u8>,
                answers: ::std::vec::Vec<$crate::command::Answer>,
            ) -> ::std::result::Result<$crate::command::Handled, ::std::string::String> {
                $crate::Backend::handle(&$backend, state, request, answers)
            }
            fn close(state: ::std::vec::Vec<u8>) -> $crate::command::Plan {
                $crate::Backend::close(&$backend, state)
            }
            fn templates() -> ::std::vec::Vec<$crate::command::TemplateDescriptor> {
                $crate::Backend::templates(&$backend)
            }
            fn scaffold(
                request: $crate::command::TemplateRequest,
            ) -> ::std::result::Result<
                $crate::command::Plan,
                ::std::vec::Vec<$crate::command::Diagnostic>,
            > {
                $crate::Backend::scaffold(&$backend, &request)
            }
        }
    };
}

/// The same operations as the component world, using the same records.
/// This trait is an implementation convenience, not a native public ABI.
pub trait Backend {
    /// The host's immutable binding to loaded bytes, checked before input reads.
    /// Native development implementations need not bind a component image.
    /// This host metadata does not add an operation to the component ABI.
    fn loaded_pin(&self) -> Option<&BackendPin> {
        None
    }
    /// Check host cancellation without entering the guest or reading inputs.
    /// Once canceled, a host binding keeps refusing later preparation.
    fn check_cancelled(&self) -> Result<(), Vec<Diagnostic>> {
        Ok(())
    }
    /// Where the last `check_target` or `generate` spent its time, from a
    /// host that measures its calls. It is never part of a request or a key.
    #[cfg(not(target_arch = "wasm32"))]
    fn last_call_timings(&self) -> Option<CallTimings> {
        None
    }
    fn describe(&self) -> Descriptor;
    fn check_target(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>>;
    fn generate(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>>;
    /// `generate` twice on one request, for the determinism replay. The
    /// replay matters only when the first call succeeds, so this one skips
    /// it then. A host whose calls share no state may run both at once.
    #[cfg(not(target_arch = "wasm32"))]
    fn generate_twice(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> (GenerateCall, Option<GenerateCall>) {
        let first = GenerateCall::run(self, request, inputs);
        let replay = (first.outcome.is_ok()).then(|| GenerateCall::run(self, request, inputs));
        (first, replay)
    }
    /// The target preflight and the generation of one request, twice for the
    /// determinism replay when `replay`. The preflight's verdict gates the
    /// generation: a host whose calls share no state may run them all at
    /// once and leave the driver to discard a generation the preflight
    /// refused. This one runs the preflight first, generating only after it.
    #[cfg(not(target_arch = "wasm32"))]
    fn check_and_generate(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
        replay: bool,
    ) -> Checked {
        Checked::in_turn(self, request, inputs, replay)
    }
    /// The files of a project the backend reads to report its packages.
    fn package_files(&self) -> Vec<String> {
        Vec::new()
    }
    /// The backend's packages, from the files `package_files` names that
    /// the project has and those an earlier answer needed.
    fn packages(
        &self,
        files: &[ProjectFile],
        dependencies: &[command::Dependency],
        options: &[OptionValue],
    ) -> Packages {
        let _ = (files, dependencies, options);
        Packages {
            name: None,
            version: None,
            declared: Vec::new(),
            sources: Vec::new(),
            runtime: Vec::new(),
            inputs: Vec::new(),
            diagnostics: Vec::new(),
            needs: Vec::new(),
        }
    }
    /// The commands the backend adds to `flick`.
    fn commands(&self) -> Vec<command::Descriptor> {
        Vec::new()
    }
    /// The plan of the plan command `invocation.name`.
    fn run(
        &self,
        invocation: &command::Invocation,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        Err(command::unknown(&invocation.name))
    }
    /// The rest of a plan whose steps have run, `outputs` holding their files.
    fn resume(
        &self,
        state: Vec<u8>,
        outputs: Vec<command::File>,
        answers: Vec<command::Answer>,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        let _ = (state, outputs, answers);
        Err(vec![command::Diagnostic::error(
            "P055",
            "this contributor resumes no plan".into(),
        )])
    }
    /// The state of a new session of the session command `invocation.name`.
    fn open(
        &self,
        invocation: &command::Invocation,
    ) -> Result<command::Opened, Vec<command::Diagnostic>> {
        Err(command::unknown(&invocation.name))
    }
    /// The answer to one request of a session, `answers` those of the needs
    /// its last call for this request returned.
    fn handle(
        &self,
        state: Vec<u8>,
        request: Vec<u8>,
        answers: Vec<command::Answer>,
    ) -> Result<command::Handled, String> {
        let _ = (state, request, answers);
        Err("this contributor has no session command".into())
    }
    /// The plan of a session that ends.
    fn close(&self, state: Vec<u8>) -> command::Plan {
        let _ = state;
        command::Plan::empty()
    }
    /// Project templates the backend provides for `flick new` and `flick init`.
    fn templates(&self) -> Vec<command::TemplateDescriptor> {
        Vec::new()
    }
    /// The plan of files (and optional stdout guidance) for a project from `request`.
    fn scaffold(
        &self,
        request: &command::TemplateRequest,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        Err(command::unknown_template(
            &request.template,
            &self.templates(),
        ))
    }
}

/// Deterministic SHA-256 of a request, including the backend digest, inline
/// program bytes, and all side-input digests. Ordered WIT lists are
/// significant, including options. Streams directly into SHA-256 without
/// encoding `request.program` byte-by-byte as a CBOR integer array.
pub fn cache_key(request: &BuildRequest) -> String {
    use sha2::{Digest, Sha256};
    use std::io::{self, Write};

    struct HashWriter(Sha256);
    impl Write for HashWriter {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.0.update(buf);
            Ok(buf.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    let mut hasher = HashWriter(Sha256::new());
    ciborium::into_writer(&request::RequestMetadata::of(request), &mut hasher)
        .expect("a build request serializes");
    hasher
        .0
        .update((request.program.len() as u64).to_le_bytes());
    hasher.0.update(&request.program);
    let digest = hasher.0.finalize();
    digest.iter().fold(String::with_capacity(64), |mut out, b| {
        use std::fmt::Write as _;
        write!(out, "{b:02x}").expect("writing to a string");
        out
    })
}

#[cfg(feature = "session")]
pub mod session;
