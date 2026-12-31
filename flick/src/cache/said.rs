//! The warnings of a cached build, with the text of the files they point
//! into: a build taken from the cache says what the run that made it said.

use std::collections::BTreeMap;

use flick_core::diagnostics::{Diagnostic, Severity};
use flick_core::source::{FileId, SourceMap};
use serde::{Deserialize, Serialize};

#[derive(Debug, Default, Serialize, Deserialize)]
pub struct Said {
    /// The path and the text of each file the spans name by its place here.
    files: Vec<(String, String)>,
    diagnostics: Vec<Diagnostic>,
}

impl Said {
    /// What to keep of `diagnostics`; `None` when one is an error, since a
    /// failed build is not cached.
    pub fn new<'a>(
        sources: &SourceMap,
        diagnostics: impl IntoIterator<Item = &'a Diagnostic>,
    ) -> Option<Self> {
        let mut said = Said::default();
        let mut places = BTreeMap::new();
        for diagnostic in diagnostics {
            if diagnostic.severity == Severity::Error {
                return None;
            }
            let mut diagnostic = diagnostic.clone();
            diagnostic.each_span_mut(&mut |span| {
                span.file = *places.entry(span.file).or_insert_with(|| {
                    let file = sources.get(span.file);
                    said.files.push((file.path.clone(), file.text.clone()));
                    place(said.files.len() - 1)
                });
            });
            said.diagnostics.push(diagnostic);
        }
        Some(said)
    }

    pub fn is_empty(&self) -> bool {
        self.diagnostics.is_empty()
    }

    /// The diagnostics, with their files added to `sources`.
    pub fn restore(self, sources: &mut SourceMap) -> Vec<Diagnostic> {
        let files: Vec<FileId> = (self.files.into_iter())
            .map(|(path, text)| sources.add(path, text))
            .collect();
        let mut diagnostics = self.diagnostics;
        for diagnostic in &mut diagnostics {
            diagnostic.each_span_mut(&mut |span| span.file = files[span.file.index() as usize]);
        }
        diagnostics
    }
}

fn place(index: usize) -> FileId {
    FileId::new(u32::try_from(index).expect("fewer files than a source map holds"))
}
