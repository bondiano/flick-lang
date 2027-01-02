//! The official Go backend over the versioned component records.

mod data;
mod doctor;
mod emit;
mod emit_entry;
mod ffi;
#[cfg(feature = "guest")]
mod guest;
mod optimize;
mod packages;
mod session;
mod templates;
mod units;
mod value_abi;

use std::iter;

use flick_backend::{
    Abi, AdapterArg, AdapterArgKind, AdapterWord, Backend, BackendId, BuildRequest, BuildResult,
    Capability, Descriptor, Diagnostic, Environment, EnvironmentServices, Inputs, Mode, NamedRange,
    OptionDescriptor, OptionValue, Packages, Parameter, Profile, ProjectFile, Severity, TagAxis,
    TargetSupport, TypeFormAttribute, ValueKind, Verb, VersionRange, command,
};
use flick_backend_support::specialize::templates::CAPABILITY;

/// The same implementation serves the component and development parity tests.
#[derive(Default)]
pub struct Go;

pub(super) fn failure(code: &str, message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        code: code.into(),
        severity: Severity::Error,
        message: message.into(),
        span: None,
        notes: vec![],
    }]
}

fn template_capability() -> Capability {
    Capability {
        name: CAPABILITY.into(),
        version: "1.0.0".into(),
    }
}

fn go_options() -> Vec<OptionDescriptor> {
    vec![
        OptionDescriptor {
            parameter: Parameter {
                name: "cgo".into(),
                kind: ValueKind::Flag,
                multiple: false,
                required: false,
                help: "Enable cgo (sets CGO_ENABLED=1 instead of CGO_ENABLED=0).".into(),
            },
            default: Some("false".into()),
            implicit_value: None,
            choices: vec![],
            verbs: vec![Verb::Build, Verb::Run, Verb::Dev, Verb::Test],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "kind".into(),
                kind: ValueKind::Text,
                multiple: false,
                required: false,
                help: "Artifact kind: application (app) or host library (library).".into(),
            },
            default: Some("app".into()),
            implicit_value: None,
            choices: vec!["app".into(), "library".into()],
            verbs: vec![Verb::Build],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "sources-only".into(),
                kind: ValueKind::Flag,
                multiple: false,
                required: false,
                help: "Emit Go source files without running `go build` (also works for library projects without a `main` entry).".into(),
            },
            default: Some("false".into()),
            implicit_value: None,
            choices: vec![],
            verbs: vec![Verb::Build],
        },
    ]
}

impl Go {
    #[cfg(feature = "guest")]
    pub(crate) fn generate_owned(
        mut request: BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        let data = data::Data::read(&request, inputs)?;
        request.program = Vec::new();
        data.check(&request)?;
        emit::generate(&request, data)
    }
}

fn storage_capabilities() -> Vec<flick_backend::Capability> {
    flick_ir::PRIVATE_STORAGE_CAPABILITIES
        .into_iter()
        .chain([
            flick_ir::STORAGE_PUBLICATION_CAPABILITY,
            flick_ir::STORAGE_PUBLICATION_GC_STRATEGY,
            flick_ir::ATOMIC_PROGRESS_SCALAR_LOCK_FREE,
            flick_ir::ATOMIC_PROGRESS_SNAPSHOT_CONDITIONAL,
        ])
        .map(|name| flick_backend::Capability {
            name: name.into(),
            version: flick_ir::STORAGE_CAPABILITY_VERSION.into(),
        })
        .chain(iter::once(template_capability()))
        .collect()
}

impl Backend for Go {
    fn commands(&self) -> Vec<command::Descriptor> {
        let mut commands = ffi::descriptors();
        commands.push(doctor::descriptor());
        commands
    }

    fn run(
        &self,
        invocation: &command::Invocation,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        if ffi::descriptors().iter().any(|d| d.name == invocation.name) {
            ffi::run(invocation)
        } else if invocation.name == "doctor" {
            doctor::run(invocation)
        } else {
            Err(command::unknown(&invocation.name))
        }
    }

    fn resume(
        &self,
        state: Vec<u8>,
        outputs: Vec<command::File>,
        _answers: Vec<command::Answer>,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        ffi::resume(&state, &outputs)
    }

    fn templates(&self) -> Vec<command::TemplateDescriptor> {
        templates::descriptors()
    }

    fn scaffold(
        &self,
        request: &command::TemplateRequest,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        templates::scaffold(request)
    }

    fn describe(&self) -> Descriptor {
        let range = |minimum: &str, maximum: &str| VersionRange {
            minimum: minimum.into(),
            maximum_exclusive: maximum.into(),
        };
        Descriptor {
            identity: BackendId {
                id: "flick/go".into(),
                version: env!("CARGO_PKG_VERSION").into(),
            },
            backend_api: range("0.1.0", "0.2.0"),
            ir: range("0.37.0", "0.38.0"),
            language: range("0.5.0", "0.6.0"),
            runtime_abis: vec![
                NamedRange {
                    name: "flickrt".into(),
                    versions: range("0.5.0", "0.6.0"),
                },
                NamedRange {
                    name: "flick.kernel".into(),
                    versions: range("0.1.0", "0.2.0"),
                },
            ],
            environments: vec![Environment {
                backend: "go".into(),
                platform: "native".into(),
            }],
            tags: vec!["go".into()],
            axes: vec![TagAxis {
                name: "cgo".into(),
                tags: vec!["cgo".into()],
                default: None,
                exclusive: false,
            }],
            profiles: vec![Profile::Debug, Profile::Release],
            modes: vec![Mode::WholeProgram],
            capabilities: (storage_capabilities().into_iter())
                .chain([units::capability()])
                .collect(),
            options: go_options(),
            launch_runtimes: vec![],
            host_tools: vec!["go".into()],
            projections: vec![Abi {
                name: "flick.go".into(),
                version: "0.1.0".into(),
            }],
            stages_by_class_option: None,
            foreign_extension: Some("go".into()),
            foreign_suffixes: vec![".go".into()],
            handled_services: vec![EnvironmentServices {
                environment: Environment {
                    backend: "go".into(),
                    platform: "native".into(),
                },
                services: vec!["Database".into(), "Db".into(), "Server".into()],
            }],
            foreign_adapters: vec![
                AdapterWord {
                    name: "this".into(),
                    args: vec![],
                    repeatable: false,
                    doc: "Pass the first argument as the receiver of a Go method call (`flickrt.CallMethod`).".into(),
                },
                AdapterWord {
                    name: "cancel".into(),
                    args: vec![AdapterArg {
                        name: "kind".into(),
                        kind: AdapterArgKind::Keyword(vec!["context".into(), "signal".into()]),
                    }],
                    repeatable: false,
                    doc: "Receive cancellation via `flickrt.Context` on an `Async` foreign call (`cancel context`; `cancel signal` is accepted for portable bindings).".into(),
                },
                AdapterWord {
                    name: "variadic".into(),
                    args: vec![],
                    repeatable: false,
                    doc: "Spread the last argument (a `List a`) into Go variadic arguments.".into(),
                },
            ],
            type_form_attributes: vec![TypeFormAttribute {
                name: "go".into(),
                doc: "Declare the Go type form of a foreign `type` or `service` (`@go \"...\"`, `@go from \"pkg\" \"Name\"`, or `@go none`).".into(),
            }],
            value_abi: Some(value_abi::table()),
        }
    }

    fn package_files(&self) -> Vec<String> {
        packages::files()
    }

    fn packages(
        &self,
        files: &[ProjectFile],
        dependencies: &[command::Dependency],
        options: &[OptionValue],
    ) -> Packages {
        packages::packages(files, dependencies, options)
    }

    fn check_target(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        let data = data::Data::read(request, inputs)?;
        data.check(request)?;
        Ok(TargetSupport {
            capabilities: storage_capabilities(),
        })
    }

    fn generate(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        let data = data::Data::read(request, inputs)?;
        data.check(request)?;
        emit::generate(request, data)
    }
}
