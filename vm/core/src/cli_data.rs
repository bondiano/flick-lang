//! Pure heap data definitions for CLI command specifications (`Data::CliSpec`).

use crate::heap::Value;

/// Multiplicity of a CLI parameter (`Cli.required`, `Cli.optional`, `Cli.many`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CliMultiplicity {
    Required,
    Optional,
    Many,
}

/// One flag or positional argument specification inside a [`CliSpec`].
#[derive(Debug)]
pub struct CliParam {
    pub flag: bool,
    pub label: String,
    pub aliases: Vec<String>,
    pub help: String,
    pub multi: CliMultiplicity,
    pub dictionary: Value,
}

/// Immutable CLI command specification owning its parameter parser dictionaries
/// and optional handler closure as reference-counted heap [`Value`] tokens.
#[derive(Debug)]
pub struct CliSpec {
    pub name: String,
    pub description: String,
    pub params: Vec<CliParam>,
    pub subcommands: Vec<(Self, String)>,
    pub handler: Option<Value>,
}

impl CliSpec {
    /// Pushes every owned heap [`Value`] contained in this spec tree into `out`.
    pub fn drain_values(self, out: &mut Vec<Value>) {
        for param in self.params {
            out.push(param.dictionary);
        }
        if let Some(handler) = self.handler {
            out.push(handler);
        }
        for (sub, _) in self.subcommands {
            sub.drain_values(out);
        }
    }

    /// Deterministic inline byte-size estimate for heap limit accounting.
    #[must_use]
    pub fn byte_size(&self) -> usize {
        let mut total = self.name.len().saturating_add(self.description.len());
        for param in &self.params {
            total = total
                .saturating_add(param.label.len())
                .saturating_add(param.help.len())
                .saturating_add(param.aliases.iter().map(String::len).sum())
                .saturating_add(32);
        }
        if self.handler.is_some() {
            total = total.saturating_add(16);
        }
        for (sub, help) in &self.subcommands {
            total = total
                .saturating_add(help.len())
                .saturating_add(sub.byte_size());
        }
        total
    }
}
