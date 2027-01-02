//! Structured source-to-memory lowering errors.

use std::{error, fmt};

use crate::ir::memory::{self, CodeId, Name};
use crate::source::Span;

use super::super::Error as OwnershipError;

#[derive(Debug)]
pub enum LowerError {
    Declarations(String),
    Unsupported {
        form: String,
        span: Span,
    },
    /// A `@no_alloc` the memory representation cannot confirm.
    NoAlloc {
        why: &'static str,
        span: Span,
    },
    /// A `Buffer.Stack` physical host stack request that the VM cannot certify (`#2038`).
    HostStack {
        why: &'static str,
        span: Span,
    },
    /// A storage capability the memory representation does not have.
    Capability {
        name: &'static str,
        span: Span,
    },
    UnboundLocal {
        name: String,
        span: Span,
    },
    UnknownGlobal {
        name: Name,
        span: Option<Span>,
    },
    DuplicateGlobal(Name),
    Limit(Span),
    Ownership {
        code: CodeId,
        error: OwnershipError,
    },
    Pattern {
        error: memory::Error,
        span: Span,
    },
    Program(memory::Error),
    TypedProgram(memory::TypedMemoryError),
}

impl fmt::Display for LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Declarations(message) => {
                write!(f, "invalid counted declaration context: {message}")
            }
            Self::Unsupported { form, span } => {
                write!(f, "memory lowering does not yet support {form} at {span:?}")
            }
            Self::NoAlloc { why, .. } => write!(f, "cannot confirm `@no_alloc`: {why}"),
            Self::HostStack { why, .. } => {
                write!(f, "cannot certify physical host stack placement: {why}")
            }
            Self::Capability { name, .. } => {
                write!(f, "backend lacks required capability `{name}`")
            }
            Self::UnboundLocal { name, span } => {
                write!(f, "unbound memory source local {name} at {span:?}")
            }
            Self::UnknownGlobal { name, .. } => write!(
                f,
                "unknown memory source global {}.{}",
                name.module, name.name
            ),
            Self::DuplicateGlobal(name) => write!(
                f,
                "duplicate memory source global {}.{}",
                name.module, name.name
            ),
            Self::Limit(span) => write!(
                f,
                "memory lowering exceeds 2^32 code/local identities at {span:?}"
            ),
            Self::Ownership { code, error } => {
                write!(f, "ownership insertion in memory code {code}: {error}")
            }
            Self::Pattern { error, span } => {
                write!(f, "invalid memory source pattern at {span:?}: {error}")
            }
            Self::Program(error) => error.fmt(f),
            Self::TypedProgram(error) => error.fmt(f),
        }
    }
}

impl error::Error for LowerError {}

pub(super) fn unsupported(form: impl Into<String>, span: Span) -> LowerError {
    LowerError::Unsupported {
        form: form.into(),
        span,
    }
}
