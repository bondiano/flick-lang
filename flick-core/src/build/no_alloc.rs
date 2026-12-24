//! The refusal of `@no_alloc` where the emitted code cannot be confirmed.

use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;

/// `backend` cannot confirm the `@no_alloc` at `span`, with what stands in
/// the way there.
pub fn unconfirmed_no_alloc(backend: &str, span: Span) -> Diagnostic {
    let why = match backend {
        "flick/js" => "the JavaScript engine decides what it puts on the heap",
        "flick/go" => "the Go compiler decides what it puts on the heap",
        "flick/vm" => "the VM allocates working memory while it runs a function",
        _ => "the backend does not advertise `memory.no-alloc`",
    };
    Diagnostic::error(
        codes::T145,
        format!("the `{backend}` backend cannot confirm `@no_alloc`: {why}"),
        span,
    )
}
