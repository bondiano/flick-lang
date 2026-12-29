//! A compact view of a module or of one definition for tools that read
//! rather than edit: signatures, types, effect rows and direct dependencies
//! with their places, never the bodies. `flick agent context` prints it.
//! Beside it, what one definition requires and who is affected by it.

mod body;
mod carried;
mod describe;
mod effects;
mod graph;
mod impact;
mod reader;
mod row;
mod select;

use serde::ser::SerializeStruct;
use serde::{Serialize, Serializer};

use crate::types::Range;

pub use body::HandledBy;
pub use effects::{Conflict, Effects, Handled, Reason, Requirement, Step, Unknown};
pub use graph::{Definition, Graph, Module, Name, NameKind};
pub use impact::{Dependencies, Dependency, Impact, Reached, Reaching, Requiring};
pub use row::{Effect, EffectKind, EffectRow};

/// How far the checker's answer for a declaration can be trusted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Standing {
    Checked,
    /// The type is as written, but an error in the body, or in what it
    /// uses, leaves it unconfirmed.
    Unconfirmed,
    /// The type is inferred through an error: what is missing from the
    /// signature and the row is not known to be absent.
    Unknown,
}

/// A place in a source file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Place {
    pub path: String,
    /// UTF-8 byte offsets, the end exclusive.
    #[serde(serialize_with = "start_and_end")]
    pub range: Range,
    /// 1-based, in lines and characters.
    pub line: u32,
    pub column: u32,
}

/// A name as an answer writes it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Reference {
    pub module: String,
    pub name: String,
    pub kind: NameKind,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct Declaration {
    #[serde(flatten)]
    pub reference: Reference,
    /// Whether importers of its module see it.
    pub exposed: bool,
    /// `name : type`, or the declaration of a type without its comments;
    /// `None` when the analysis has none.
    pub signature: Option<String>,
    /// Whether the type is written in the source rather than inferred.
    pub annotated: bool,
    pub standing: Standing,
    /// `None` for what has no type of a value.
    pub effects: Option<EffectRow>,
    /// `None` for a built-in module, whose source is in the compiler.
    pub place: Option<Place>,
    /// What it uses directly, the project's own first.
    pub uses: Vec<Reference>,
    /// How many more it uses.
    pub omitted_uses: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct ModuleContext {
    pub module: String,
    pub path: String,
    /// Whether errors leave any part of the answer unconfirmed or unknown.
    pub partial: bool,
    pub declarations: Vec<Declaration>,
    /// What the declarations use, by distance, then the project's own first.
    pub dependencies: Vec<Declaration>,
    /// How many more were reached.
    pub omitted_dependencies: usize,
}

#[derive(Debug, Clone, Copy)]
pub struct ContextOptions<'a> {
    /// One declaration rather than the whole module: `dispatch`, `Order`,
    /// `Mail.send`, with or without its module.
    pub symbol: Option<&'a str>,
    /// How many steps of dependencies to describe.
    pub depth: usize,
    /// No list of dependencies is longer.
    pub limit: usize,
}

/// Why a name does not select one module or declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Miss {
    /// With the nearest names.
    Unknown(Vec<String>),
    /// With each candidate as it can be asked for.
    Ambiguous(Vec<String>),
}

/// `range` as JSON diagnostics write theirs.
#[allow(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde passes a reference; the lint asks for a value on 64 bits only"
)]
fn start_and_end<S: Serializer>(range: &Range, serializer: S) -> Result<S::Ok, S::Error> {
    let mut out = serializer.serialize_struct("Range", 2)?;
    out.serialize_field("start", &range.0)?;
    out.serialize_field("end", &range.1)?;
    out.end()
}

/// Keeps the first `limit` of `items`; how many that leaves out.
fn cut<T>(items: &mut Vec<T>, limit: usize) -> usize {
    let omitted = items.len().saturating_sub(limit);
    items.truncate(limit);
    omitted
}

/// Where `range` of `text` is.
pub fn place(path: &str, text: &str, range: Range) -> Place {
    let before = text.get(..range.0 as usize).unwrap_or(text);
    let line = before.rfind('\n').map_or(0, |i| i + 1);
    let count = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
    Place {
        path: path.to_owned(),
        range,
        line: count(before.matches('\n').count() + 1),
        column: count(before[line..].chars().count() + 1),
    }
}
