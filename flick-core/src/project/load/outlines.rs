//! What earlier processes found in the texts of a project's modules: enough
//! to load a module, and to tell that nothing in it needs its tree.

use std::collections::HashMap;
use std::sync::Arc;

use serde::{Deserialize, Serialize};

use super::tree::{Kinds, Tree};
use crate::query::Fingerprint;
use crate::resolve::ModuleSyntax;
use crate::source::FileId;
use crate::syntax::HeadCatalog;

/// How many times the outlines are saved without a run that loads a text
/// before its own leaves.
const MOST_IDLE: u8 = 15;

/// The outlines of the texts that parse without a diagnostic, by the
/// fingerprint of the text. Their places are in file 0.
#[derive(Default)]
pub(super) struct Outlines {
    of: HashMap<Fingerprint, Outline>,
    /// Texts were outlined that no saved outlines have.
    grown: bool,
}

#[derive(Serialize, Deserialize)]
struct Outline {
    idle: u8,
    kinds: Kinds,
    syntax: ModuleSyntax,
}

impl Outlines {
    /// Names the outlines of the texts parsed with `catalog`, among those of
    /// one project and compiler.
    pub(super) fn name(salt: &str, project: &str, catalog: &HeadCatalog) -> String {
        let catalog = format!("{catalog:?}");
        let parts = ["outlines", salt, project, &catalog].map(str::as_bytes);
        Fingerprint::of_parts(parts).to_string()
    }

    /// The outlines [`Self::save`] gave `bytes` of; none when it did not.
    pub(super) fn restore(bytes: &[u8]) -> Self {
        let saved: Vec<(Fingerprint, Outline)> = serde_json::from_slice(bytes).unwrap_or_default();
        Self {
            of: (saved.into_iter())
                .map(|(text, outline)| {
                    let idle = outline.idle.saturating_add(1);
                    (text, Outline { idle, ..outline })
                })
                .collect(),
            grown: false,
        }
    }

    /// The outlines for a later process, when it would find more than this
    /// one did.
    pub(super) fn save(&self) -> Option<Vec<u8>> {
        let mut kept: Vec<_> = (self.of.iter())
            .filter(|(_, outline)| outline.idle <= MOST_IDLE)
            .collect();
        kept.sort_by_key(|(text, _)| **text);
        self.grown.then(|| serde_json::to_vec(&kept).ok()).flatten()
    }

    /// The module `text`, whose fingerprint is `of`, as `file`, unparsed.
    pub(super) fn take(
        &mut self,
        of: Fingerprint,
        text: &str,
        file: FileId,
        catalog: &Arc<HeadCatalog>,
    ) -> Option<(Tree, ModuleSyntax)> {
        let outline = self.of.get_mut(&of)?;
        outline.idle = 0;
        let mut syntax = outline.syntax.clone();
        syntax.place_in(file);
        Some((
            Tree::of_outlined(outline.kinds, text, file, catalog),
            syntax,
        ))
    }

    /// Outlines the text whose fingerprint is `of`, unless a later process
    /// has to parse it anyway.
    pub(super) fn add(&mut self, of: Fingerprint, tree: &Tree, syntax: &ModuleSyntax) {
        if !tree.diagnostics.is_empty() || !syntax.is_only_names() {
            return;
        }
        let mut syntax = syntax.clone();
        syntax.place_in(FileId::default());
        let outline = Outline {
            idle: 0,
            kinds: tree.kinds(),
            syntax,
        };
        self.of.insert(of, outline);
        self.grown = true;
    }
}
