//! Check runtime availability on the same lowered entry graph used for execution.
#[cfg(feature = "vm")]
use super::lower;
use flick_core::diagnostics::Diagnostic;
#[cfg(feature = "vm")]
use flick_core::diagnostics::{Severity, codes};
#[cfg(feature = "vm")]
use flick_core::ir::memory::Name;
#[cfg(feature = "vm")]
use flick_core::opt::perceus::LowerError;
#[cfg(feature = "vm")]
use flick_core::project::Compiled;
use flick_core::project::{Compilation, Project};
#[cfg(feature = "vm")]
use flick_core::source::{FileId, Span};
#[cfg(feature = "vm")]
use flick_vm::engine::{self, PrepareError};
#[cfg(feature = "vm")]
use flick_vm::runtime::{Runtime, requirements::MissingService};

#[cfg(not(feature = "vm"))]
pub(crate) fn check_target(_: &Project, _: &Compilation) -> Vec<Diagnostic> {
    vec![super::disabled_diagnostic()]
}

#[cfg(feature = "vm")]
pub(crate) fn check_target(project: &Project, compilation: &Compilation) -> Vec<Diagnostic> {
    let runtime = match super::resolve_runtime(None, Some(project)) {
        Ok(runtime) => runtime,
        Err(diag) => return vec![diag],
    };
    let mut roots: Vec<_> = project
        .config
        .entries
        .iter()
        .filter(|entry| {
            compilation
                .modules
                .iter()
                .any(|m| m.name == entry.module && m.interface.outline().exports_value("main"))
        })
        .map(|entry| Name::new(&entry.module, "main"))
        .collect();
    if project.config.entries.is_empty() {
        roots = super::build::library_roots(compilation);
    }
    for module in &compilation.modules {
        if module.test
            && module.interface.outline().exports_value("tests")
            && compilation.module_available(&module.name)
        {
            roots.push(Name::new(&module.name, "tests"));
        }
    }
    if roots.is_empty() {
        return Vec::new();
    }
    let lowered = match lower::lower_for_run(compilation, &roots, false, false) {
        Ok(lowered) => lowered,
        Err(err) => {
            return vec![lowering_failed(&err)];
        }
    };
    check_lowered(runtime, &lowered, &roots, &compilation.modules)
        .err()
        .into_iter()
        .collect()
}

/// The diagnostic for a program the memory lowering refuses.
#[cfg(feature = "vm")]
pub(super) fn lowering_failed(err: &LowerError) -> Diagnostic {
    if let LowerError::NoAlloc { span, .. } = err {
        return Diagnostic::error(codes::T145, err.to_string(), *span);
    }
    if let LowerError::HostStack { span, .. } = err {
        return Diagnostic::error(codes::T150, err.to_string(), *span);
    }
    if let LowerError::Capability { span, .. } = err {
        return Diagnostic::error(codes::P013, err.to_string(), *span);
    }
    Diagnostic::new(
        codes::P012,
        Severity::Error,
        format!("VM lowering failed: {err}"),
    )
}

#[cfg(feature = "vm")]
pub(super) fn check_lowered(
    runtime: Runtime,
    lowered: &lower::LoweredProgram,
    entries: &[Name],
    modules: &[Compiled],
) -> Result<(), Diagnostic> {
    let roots: Vec<_> = entries.iter().chain(&lowered.root).cloned().collect();
    runtime
        .check(&lowered.program, Some(&roots))
        .map_err(|err| diagnose(&err, modules))?;
    if lowered.program.no_alloc.is_empty() {
        return Ok(());
    }
    entries.iter().try_for_each(|entry| {
        engine::confirm_no_alloc(&lowered.program, entry, lowered.root.as_ref())
            .map_err(|err| preparation_failed(&err, |file| modules.iter().any(|m| m.file == file)))
    })
}

/// The diagnostic for bytecode the Engine cannot prepare, at its span when the
/// file it names is `known`.
#[cfg(feature = "vm")]
pub(super) fn preparation_failed(err: &PrepareError, known: impl Fn(FileId) -> bool) -> Diagnostic {
    let code = match err {
        PrepareError::NoAlloc { .. } => codes::T145,
        _ => codes::P012,
    };
    let span = (err.span()).map(|at| Span::new(FileId::new(at.file), at.start, at.end));
    match span.filter(|span| known(span.file)) {
        Some(span) => Diagnostic::error(code, err.to_string(), span),
        None => Diagnostic::new(code, Severity::Error, err.to_string()),
    }
}

#[cfg(feature = "vm")]
fn diagnose(err: &MissingService, modules: &[Compiled]) -> Diagnostic {
    if let Some(span) = err.span
        && modules.iter().any(|m| m.file.index() == span.file)
    {
        Diagnostic::error(
            codes::P012,
            err.to_string(),
            Span::new(FileId::new(span.file), span.start, span.end),
        )
    } else {
        Diagnostic::new(codes::P012, Severity::Error, err.to_string())
    }
}

#[cfg(all(test, feature = "vm"))]
mod tests {
    use std::io;
    use std::path::{Path, PathBuf};

    use flick_core::implicit_packages::IMPLICIT_PACKAGES;
    use flick_core::project;
    use flick_core::source::SourceMap;

    use flick_core::ir::memory::Name;
    use flick_vm::runtime::requirements::{MissingService, requirements};
    use flick_vm::runtime::{Distribution, Service};

    fn missing(compilation: &project::Compilation, service: Service) -> Vec<super::Diagnostic> {
        let roots = [Name::new("App.Main", "main")];
        let lowered = super::lower::lower(compilation, &roots, false).expect("VM program");
        requirements(&lowered.program, Some(&roots))
            .into_iter()
            .filter(|req| req.service == service)
            .map(|req| {
                super::diagnose(
                    &MissingService {
                        service,
                        binding: req.binding,
                        span: req.span,
                        distribution: Distribution::Custom,
                    },
                    &compilation.modules,
                )
            })
            .collect()
    }

    struct Source(&'static str);

    impl project::Host for Source {
        fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
            if path == Path::new("/Main.fl") {
                Ok(self.0.as_bytes().to_vec())
            } else {
                Err(io::ErrorKind::NotFound.into())
            }
        }

        fn display(&self, path: &Path) -> String {
            path.display().to_string()
        }

        fn packages(&self) -> Option<&'static [&'static str]> {
            Some(IMPLICIT_PACKAGES)
        }
    }

    fn uses(source: &'static str) -> Vec<String> {
        let mut sources = SourceMap::default();
        let (diags, compilation) = project::compile(
            &Source(source),
            &mut sources,
            None,
            &[PathBuf::from("/Main.fl")],
        );
        assert!(diags.is_empty(), "{diags:?}");
        missing(&compilation, Service::HttpListener)
            .iter()
            .map(|d| format!("{} {}", d.code, &source[d.span.expect("a span").range()]))
            .collect()
    }

    #[test]
    fn a_vm_without_http_rejects_the_servers_of_a_program_at_their_call() {
        let found = uses(
            "module App.Main exposing (main)\n\nimport Http.ServerError\nimport Http.Server\nimport Http.ServerResponse\n\n\
             main : Unit ->{Async; Http.ServerError.ServeError} Unit\n\
             let main () = scope s {\n  \
               let _ = Http.Server.serve { host = \"127.0.0.1\"; port = 0; gracefulShutdownTimeout = None } (fun _ -> Http.ServerResponse.text \"ok\" Http.ServerResponse.defaults)\n  \
               ()\n}\n",
        );
        assert_eq!(found, ["FLICK-P012 Http.Server.serve"]);
        assert!(
            uses("module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n")
                .is_empty()
        );
    }

    #[test]
    fn a_vm_without_ffi_rejects_native_c_bindings_at_their_declaration_span() {
        let source = "module App.Main exposing (main)\n\n\
                      abs_i32 : Int -> Int\n\
                      foreign pure abs_i32 from \"libc\" \"abs\"\n\n\
                      main : Unit -> Int\n\
                      let main () = abs_i32 (-5)\n";
        let mut sources = SourceMap::default();
        let (diags, compilation) = project::compile(
            &Source(source),
            &mut sources,
            None,
            &[PathBuf::from("/Main.fl")],
        );
        assert!(diags.is_empty(), "{diags:?}");
        let found: Vec<String> = missing(&compilation, Service::NativeFfi)
            .iter()
            .map(|d| format!("{} {}", d.code, &source[d.span.expect("a span").range()]))
            .collect();
        assert_eq!(
            found,
            ["FLICK-P012 foreign pure abs_i32 from \"libc\" \"abs\""]
        );

        let wit_source = "module App.Main exposing (main)\n\n\
                          parse_expr : Int -> Result String Int\n\
                          foreign pure parse_expr from \"wit:flick:plugin/compiler@0.7.0\" \"parse-expr\"\n\n\
                          main : Unit -> Int\n\
                          let main () = 0\n";
        let mut wit_sources = SourceMap::default();
        let (wit_diags, wit_compilation) = project::compile(
            &Source(wit_source),
            &mut wit_sources,
            None,
            &[PathBuf::from("/Main.fl")],
        );
        assert!(wit_diags.is_empty(), "{wit_diags:?}");
        assert!(missing(&wit_compilation, Service::NativeFfi).is_empty());
    }
}
