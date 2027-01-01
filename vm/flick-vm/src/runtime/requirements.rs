//! Runtime requirements are independent of the permissions granted by the sandbox.
//! Walk lowered operations, including closures reachable from warm images, and
//! keep one deterministic call site for each required service.
use std::collections::BTreeSet;
use std::convert::Infallible;
use std::{error, fmt};

use flick_core::ir::memory::{
    CodeId, HostServiceIntrinsic as Host, Intrinsic, MemorySpan, Name, Operation, Program,
};
use flick_vm_core::sandbox::{
    Capability, capabilities::graphics_host_binding, is_embed_host_module,
    visit_reachable_operations, window_requires_graphics,
};
use serde::{Deserialize, Serialize};

use super::{Distribution, Runtime, Service};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Requirement {
    pub service: Service,
    pub binding: String,
    pub span: Option<MemorySpan>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MissingService {
    pub service: Service,
    pub binding: String,
    pub span: Option<MemorySpan>,
    pub distribution: Distribution,
}

impl fmt::Display for MissingService {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "VM runtime `{}` does not provide service `{}` required by `{}`",
            self.distribution, self.service, self.binding
        )?;
        if let Some(span) = self.span {
            write!(
                f,
                " (file {}, bytes {}..{})",
                span.file, span.start, span.end
            )?;
        }
        f.write_str(match self.service {
            Service::HttpListener => ". Use the server or dev runtime with the `http` feature",
            Service::NativeFfi => ". Use a native runtime built with `ffi` for native C FFI",
            Service::VmPlugins => ". Use the dev CLI with VM plugins and the matching package",
            Service::HostBridge => ". Use a native dev runtime with the `ffi` feature",
            Service::NativeHost => ". Use a native runtime built with `native-host`",
            Service::Graphics => ". Use a client or dev runtime built with `graphics`",
            Service::Window | Service::Input => ". Use a client or dev runtime built with `window`",
            Service::Sqlite => ". Use a runtime built with `sqlite`",
        })
    }
}

impl error::Error for MissingService {}

fn required(op: &Operation, span: Option<MemorySpan>) -> impl Iterator<Item = Requirement> {
    let primary = primary_requirement(op, span);
    let graphics = match op {
        Operation::Intrinsic {
            kind: Intrinsic::HostService(host),
            ..
        } if window_requires_graphics(*host) => primary.as_ref().map(|req| Requirement {
            service: Service::Graphics,
            ..req.clone()
        }),
        _ => None,
    };
    primary.into_iter().chain(graphics)
}

fn primary_requirement(op: &Operation, span: Option<MemorySpan>) -> Option<Requirement> {
    let (service, binding) = match op {
        Operation::Intrinsic {
            kind: Intrinsic::HostService(host),
            ..
        } => match host {
            Host::HttpBind
            | Host::HttpAccept
            | Host::HttpClose
            | Host::HttpRespond
            | Host::HttpHandler => (Service::HttpListener, "Http.Server.serve".to_owned()),
            Host::HttpRouteMatch => (Service::HttpListener, "Http.Router".to_owned()),
            // Vm.Sqlite has a documented Unavailable result. The host can
            // also implement the other portable operations via callbacks.
            _ => {
                let (cap, binding) = graphics_host_binding(*host)?;
                let service = match cap {
                    Capability::Graphics => Service::Graphics,
                    Capability::Window => Service::Window,
                    Capability::Input => Service::Input,
                    _ => return None,
                };
                (service, binding.to_owned())
            }
        },
        Operation::Global(name) if name.module == "Http.Server" && name.name == "serve" => {
            (Service::HttpListener, "Http.Server.serve".to_owned())
        }
        Operation::ForeignCall { spec, .. } => {
            let from = spec.from.as_deref();
            if is_embed_host_module(from) {
                return None;
            }
            let binding = format!("{}.{}", spec.module, spec.name);
            if spec.has_native_abi() {
                #[cfg(not(target_arch = "wasm32"))]
                let span = spec.decl_span.or(span);
                return Some(Requirement {
                    service: Service::NativeFfi,
                    binding,
                    span,
                });
            }
            if let Some(plugin) = from.and_then(|s| s.strip_prefix("plugin:")) {
                (Service::VmPlugins, format!("{binding} (plugin:{plugin})"))
            } else if from == Some("flick:http/HttpServer") && spec.name == "flickServe" {
                (Service::HttpListener, "Http.Server.serve".to_owned())
            } else {
                (Service::HostBridge, binding)
            }
        }
        _ => return None,
    };
    Some(Requirement {
        service,
        binding,
        span,
    })
}

#[must_use]
pub fn requirements(program: &Program, roots: Option<&[Name]>) -> Vec<Requirement> {
    requirements_with_codes(program, roots, &BTreeSet::new())
}

#[must_use]
pub fn requirements_with_codes(
    program: &Program,
    roots: Option<&[Name]>,
    codes: &BTreeSet<CodeId>,
) -> Vec<Requirement> {
    // One witness per service bounds the manifest even if a program contains
    // thousands of distinct calls through the same bridge.
    let mut found = Vec::new();
    let Ok(()) = visit_reachable_operations(program, None, roots, codes, |op, span| {
        note_requirements(op, span, &mut found);
        Ok::<_, Infallible>(())
    });
    found
}

/// Adds the services that `op` needs and that are not in `found` yet.
pub(crate) fn note_requirements(
    op: &Operation,
    span: Option<MemorySpan>,
    found: &mut Vec<Requirement>,
) {
    for req in required(op, span) {
        if let Err(i) = found.binary_search_by_key(&req.service, |r| r.service) {
            found.insert(i, req);
        }
    }
}

impl Runtime {
    /// Checks what an image says it needs.
    pub(crate) fn check_requirements(
        self,
        requirements: &[Requirement],
    ) -> Result<(), MissingService> {
        let missing = requirements.iter().find(|req| !self.has(req.service));
        missing.map_or(Ok(()), |req| Err(self.lacks(req.clone())))
    }

    fn lacks(self, req: Requirement) -> MissingService {
        MissingService {
            service: req.service,
            binding: req.binding,
            span: req.span,
            distribution: self.distribution,
        }
    }

    pub fn check(self, program: &Program, roots: Option<&[Name]>) -> Result<(), MissingService> {
        self.check_with_codes(program, roots, &BTreeSet::new())
    }

    pub fn check_with_codes(
        self,
        program: &Program,
        roots: Option<&[Name]>,
        codes: &BTreeSet<CodeId>,
    ) -> Result<(), MissingService> {
        self.check_program(program, None, roots, codes)
    }

    pub fn check_linked(
        self,
        incoming: &Program,
        existing: &Program,
        roots: Option<&[Name]>,
    ) -> Result<(), MissingService> {
        self.check_linked_with_codes(incoming, existing, roots, &BTreeSet::new())
    }

    pub fn check_linked_with_codes(
        self,
        incoming: &Program,
        existing: &Program,
        roots: Option<&[Name]>,
        codes: &BTreeSet<CodeId>,
    ) -> Result<(), MissingService> {
        self.check_program(incoming, Some(existing), roots, codes)
    }

    fn check_program(
        self,
        program: &Program,
        existing: Option<&Program>,
        roots: Option<&[Name]>,
        codes: &BTreeSet<CodeId>,
    ) -> Result<(), MissingService> {
        visit_reachable_operations(program, existing, roots, codes, |op, span| {
            let missing = required(op, span).find(|req| !self.has(req.service));
            missing.map_or(Ok(()), |req| Err(self.lacks(req)))
        })
    }
}

#[cfg(all(test, feature = "native-host", not(target_arch = "wasm32")))]
mod tests {
    use super::{Service, requirements};
    use crate::runtime::{Distribution, Runtime};
    use flick_core::ir::Lit;
    use flick_core::ir::memory::{
        Block, Exit, Function, Global, HostServiceIntrinsic, Instruction, Intrinsic, MemorySpan,
        Name, Operation, Program,
    };
    use std::slice;

    fn global(program: &mut Program, name: &Name, op: Operation) {
        let id = u32::try_from(program.functions.len()).expect("small fixture");
        program.globals.push(Global {
            name: name.clone(),
            initializer: id,
        });
        program.functions.insert(
            id,
            Function {
                params: vec![],
                body: Block {
                    instructions: vec![Instruction::Let {
                        binding: 0,
                        value: op,
                    }],
                    exit: Exit::Return(0),
                },
            },
        );
    }

    #[test]
    fn manifest_names_one_reachable_binding_per_service() {
        let mut app = Program::default();
        let serve = Name::new("Server", "serve");
        let route = Name::new("Server", "route");
        for (name, host) in [
            (&serve, HostServiceIntrinsic::HttpBind),
            (&route, HostServiceIntrinsic::HttpRouteMatch),
        ] {
            global(
                &mut app,
                name,
                Operation::Intrinsic {
                    kind: Intrinsic::HostService(host),
                    args: vec![],
                },
            );
        }
        let both = requirements(&app, None);
        assert_eq!(both.len(), 1);
        assert_eq!(both[0].service, Service::HttpListener);
        assert_eq!(
            requirements(&app, Some(&[serve]))[0].binding,
            "Http.Server.serve"
        );
        assert_eq!(requirements(&app, Some(&[route]))[0].binding, "Http.Router");
    }

    #[test]
    fn only_reachable_services_are_required_across_linked_initializers() {
        let mut library = Program::default();
        let listener = Name::new("Server", "start");
        let entry = Name::new("App", "main");
        let pure = Name::new("App", "pure");
        global(
            &mut library,
            &listener,
            Operation::Intrinsic {
                kind: Intrinsic::HostService(HostServiceIntrinsic::HttpBind),
                args: vec![0, 1, 2],
            },
        );
        let mut app = Program::default();
        global(&mut app, &entry, Operation::Global(listener));
        global(&mut app, &pure, Operation::Literal(Lit::Unit));
        let span = MemorySpan {
            file: 1,
            start: 5,
            end: 15,
        };
        app.op_spans.insert((0, 0), span);
        assert!(requirements(&app, Some(slice::from_ref(&pure))).is_empty());
        let client = Runtime::select(Distribution::Client).expect("native client");
        let err = client
            .check_linked(&app, &library, Some(&[entry]))
            .expect_err("missing listener");
        assert_eq!(err.service, Service::HttpListener);
        assert_eq!(err.span, Some(span));
        assert!(err.to_string().contains("Http.Server.serve"));
        client
            .check_linked(&app, &library, Some(&[pure]))
            .expect("pure");
    }
}
