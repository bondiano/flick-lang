//! The VM target's check of what this `flick` build's VM cannot run, so a
//! program is rejected before it starts rather than when it gets there.

use flick_core::diagnostics::{Diagnostic, codes};
use flick_core::project::Compilation;
use flick_core::source::{FileId, Span};
use flick_ir::{Expr, ExprKind};

/// The diagnostics of the VM target for `compilation`.
pub(crate) fn check_target(compilation: &Compilation) -> Vec<Diagnostic> {
    if cfg!(feature = "http") {
        Vec::new()
    } else {
        http_server_uses(compilation)
    }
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

    use flick_core::project;
    use flick_core::source::SourceMap;

    use super::http_server_uses;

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
            "module App.Main exposing (main)\n\n\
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
}
