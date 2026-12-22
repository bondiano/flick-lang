//! Default responses for commands unavailable on the active engine or host.

use std::fmt::Display;

use super::EngineResponse;

pub(super) fn error(message: String) -> EngineResponse {
    EngineResponse::Error {
        stdout: String::new(),
        message,
    }
}

pub(super) fn host(command: impl Display) -> EngineResponse {
    error(format!("{command} is not supported by this REPL host"))
}

pub(super) fn engine(command: impl Display) -> EngineResponse {
    error(format!("`{command}` is not supported by this REPL engine"))
}

pub(super) fn unavailable(backend: &str) -> EngineResponse {
    error(format!("not available on {backend}"))
}

pub(super) fn image(backend: &str) -> EngineResponse {
    error(format!(
        "`:image` is only available on vm (active backend: {backend})"
    ))
}
