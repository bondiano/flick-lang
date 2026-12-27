//! Module paths of a source replaced by the ids of the modules they mean.

use std::mem;
use std::sync::Arc;

use super::{Ids, Import, ImportEntry, ModuleSyntax};
use crate::types;

impl ModuleSyntax {
    /// The syntax with `id_of` each module path it imports, where that is
    /// another; the path stays the qualifier.
    pub fn with_ids(self: Arc<Self>, id_of: &dyn Fn(&str) -> Option<String>) -> Arc<Self> {
        let mut paths: Vec<&str> = (self.imports.iter())
            .chain(&self.inline_imports)
            .map(|i| i.module.as_str())
            .collect();
        paths.sort_unstable();
        paths.dedup();
        let ids: Ids = (paths.into_iter())
            .filter_map(|path| Some((path.to_owned(), id_of(path)?)))
            .collect();
        self.with_known_ids(&ids)
    }

    /// [`Self::with_ids`] of a source read again, whose `ids` are known.
    pub fn with_known_ids(self: Arc<Self>, ids: &Ids) -> Arc<Self> {
        if ids.is_empty() {
            return self;
        }
        let mut syntax = self;
        let changed = Arc::make_mut(&mut syntax);
        changed.ids = Arc::clone(ids);
        let id_of = |path: &str| known_id(ids, path).map(str::to_owned);
        for import in changed
            .imports
            .iter_mut()
            .chain(&mut changed.inline_imports)
        {
            if let Some(id) = id_of(&import.module) {
                let path = mem::replace(&mut import.module, id);
                import.alias.get_or_insert_with(|| qualifier(&path));
            }
        }
        for (path, _) in changed.header.iter_mut().flat_map(|h| &mut h.modules) {
            if let Some(id) = id_of(path) {
                *path = id;
            }
        }
        syntax
    }

    /// Lets generated code reach the official module `path`, whose path is
    /// the qualifier of another import.
    pub fn import_official(&mut self, path: &str) {
        let span = self.header.as_ref().map(|h| h.span);
        self.implicit.push(Import {
            module: path.to_owned(),
            span: span.unwrap_or(self.imports[0].span),
            alias: Some(types::official_qualifier(path)),
            exposing: Vec::new(),
            plugins: Vec::new(),
        });
    }
}

fn known_id<'i>(ids: &'i Ids, path: &str) -> Option<&'i str> {
    let found = ids.iter().find(|(written, _)| written == path);
    found.map(|(_, id)| id.as_str())
}

impl ImportEntry<'_> {
    /// The entry with the id of its module, whose path stays the qualifier.
    #[must_use]
    pub fn with_id(mut self, ids: &Ids) -> Self {
        if let Some(id) = known_id(ids, &self.module) {
            let path = mem::replace(&mut self.module, id.to_owned());
            self.alias.get_or_insert_with(|| qualifier(&path));
        }
        self
    }
}

/// The qualifier of an import of `path` without `as`.
fn qualifier(path: &str) -> String {
    let module = types::packaged(path).map_or(path, |(_, module)| module);
    types::written(module).into_owned()
}

impl Import {
    /// Whether importers of the module may reach the imported one by its
    /// path: no `as` gave it another name.
    pub fn plain(&self) -> bool {
        (self.alias.as_deref()).is_none_or(|alias| alias == types::written(&self.module))
    }
}
