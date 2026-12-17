//! The VM target's check of what this `flick` build's VM cannot run, so a
//! program is rejected before it starts rather than when it gets there.

use flick_core::diagnostics::{Diagnostic, codes};
use flick_core::project::Compilation;
use flick_core::source::{FileId, Span};
use flick_ir::{Expr, ExprKind, ItemKind};
#[cfg(feature = "vm")]
use flick_vm::is_ffi_enabled;

#[cfg(not(feature = "vm"))]
const fn is_ffi_enabled() -> bool {
    false
}

/// The diagnostics of the VM target for `compilation`.
pub(crate) fn check_target(compilation: &Compilation) -> Vec<Diagnostic> {
    check_target_with_features(compilation, cfg!(feature = "http"), is_ffi_enabled())
}

pub(crate) fn check_target_with_features(
    compilation: &Compilation,
    http_enabled: bool,
    ffi_enabled: bool,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    if !http_enabled {
        diagnostics.extend(http_server_uses(compilation));
    }
    if !ffi_enabled {
        diagnostics.extend(native_c_ffi_uses(compilation));
    }
    diagnostics
}

fn native_c_ffi_uses(compilation: &Compilation) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for module in &compilation.modules {
        if !compilation.module_available(&module.name) {
            continue;
        }
        for item in &module.ir.items {
            let ItemKind::Foreign(f) = &item.kind else {
                continue;
            };
            let Some((from_module, _)) = f.binding.module_export() else {
                continue;
            };
            if from_module.starts_with("flick:")
                || from_module.starts_with("plugin:")
                || from_module.starts_with("wit:")
            {
                continue;
            }
            diagnostics.push(Diagnostic::error(
                codes::P012,
                format!(
                    "foreign binding `{}.{}` requires native C FFI support (`ffi` feature on a \
                     native `flick-vm` target), and this `flick` build was compiled without it",
                    module.name, f.name
                ),
                Span::new(
                    FileId::new(item.span.file.index()),
                    item.span.start,
                    item.span.end,
                ),
            ));
        }
    }
    diagnostics
}

/// Each call of `Http.Server.serve` outside its own module: a VM built
/// without the `http` feature has no HTTP server to start.
fn http_server_uses(compilation: &Compilation) -> Vec<Diagnostic> {
    let mut spans = Vec::new();
    for module in &compilation.modules {
        if module.name == "Http.Server" || !compilation.module_available(&module.name) {
            continue;
        }
        for item in &module.ir.items {
            item.each_body(&mut |body| serve_spans(body, &mut spans));
        }
    }
    spans
        .into_iter()
        .map(|span: flick_ir::Span| {
            Diagnostic::error(
                codes::P012,
                "`Http.Server.serve` needs the VM's HTTP server, and this `flick` was built \
                 without it: build `flick` with the `http` feature, or run on another target",
                Span::new(FileId::new(span.file.index()), span.start, span.end),
            )
        })
        .collect()
}

fn serve_spans(expr: &Expr, spans: &mut Vec<flick_ir::Span>) {
    if let ExprKind::Global { module, name, .. } = &expr.kind
        && module == "Http.Server"
        && name == "serve"
    {
        spans.push(expr.span);
    }
    expr.each_child(&mut |child| serve_spans(child, spans));
}

#[cfg(test)]
mod tests {
    use std::io;
    use std::path::{Path, PathBuf};

    use flick_core::implicit_packages::IMPLICIT_PACKAGES;
    use flick_core::project;
    use flick_core::source::SourceMap;

    use super::{check_target_with_features, http_server_uses};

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
        http_server_uses(&compilation)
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
        let found: Vec<String> = check_target_with_features(&compilation, true, false)
            .iter()
            .map(|d| format!("{} {}", d.code, &source[d.span.expect("a span").range()]))
            .collect();
        assert_eq!(
            found,
            ["FLICK-P012 foreign pure abs_i32 from \"libc\" \"abs\""]
        );

        let wit_source = "module App.Main exposing (main)\n\n\
                          parse_expr : Int -> Result String Int\n\
                          foreign pure parse_expr from \"wit:flick:plugin/compiler@0.6.0\" \"parse-expr\"\n\n\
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
        assert!(check_target_with_features(&wit_compilation, true, false).is_empty());
    }
}
