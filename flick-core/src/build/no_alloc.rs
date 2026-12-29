//! The refusal of `@no_alloc` where the emitted code cannot be confirmed.

use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;

/// `backend` cannot confirm the `@no_alloc` at `span`, with what stands in
/// the way there.
pub fn unconfirmed_no_alloc(backend: &str, span: Span) -> Diagnostic {
    let why = match backend {
        "flick/js" => "the JavaScript engine decides what it puts on the heap",
        "flick/go" => "the Go compiler decides what it puts on the heap",
        _ => "the backend does not advertise `memory.no-alloc`",
    };
    Diagnostic::error(
        codes::T145,
        format!("the `{backend}` backend cannot confirm `@no_alloc`: {why}"),
        span,
    )
}

/// `backend` cannot certify physical host stack placement (`memory.host-stack`,
/// `#2038`) at `span`, naming why the target is refused instead of silently
/// promoting to heap or scratch storage.
pub fn unconfirmed_host_stack(backend: &str, span: Span) -> Diagnostic {
    let why = match backend {
        "flick/js" => "JavaScript local bindings cannot certify physical host stack placement",
        "flick/go" => {
            "Go fixed arrays and escape analysis cannot certify physical host stack placement"
        }
        "flick/wasm" => {
            "WebAssembly linear memory scratch cannot certify physical host stack placement"
        }
        "flick/vm" => {
            "VM frames and heap-backed frame vectors cannot certify physical host stack placement; use `Buffer.Frame` for bounded VM frame storage"
        }
        "flick/native" => {
            "this target profile (WebAssembly linear scratch) cannot certify physical host stack placement"
        }
        _ => "the backend does not advertise `memory.host-stack`",
    };
    Diagnostic::error(
        codes::T150,
        format!("the `{backend}` backend cannot certify physical host stack placement: {why}"),
        span,
    )
}
