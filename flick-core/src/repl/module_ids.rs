//! Modules as phrases write them and by their ids: `Duration` of a project
//! beside the one of `std`.

use std::borrow::Cow;
use std::sync::Arc;

use super::Session;
use crate::resolve::ModuleSyntax;
use crate::types;

impl Session {
    /// The id of the module a phrase names `path`, when it is another text.
    pub(super) fn module_id(&self, path: &str) -> Option<String> {
        if let Some(module) = types::official_module(path) {
            return Some(module.to_owned());
        }
        let (package, module) = match types::packaged(path) {
            Some((package, module)) => (Some(package), module),
            None => (None, path),
        };
        let loaded = |id: &String| {
            (self.loaded_modules.get(id)).is_some_and(|m| m.package.as_deref() == package)
        };
        (Some(types::own_id(module)).filter(loaded))
            .or_else(|| package.and(Some(module.to_owned())).filter(loaded))
    }

    /// What an import of the module `id` writes.
    pub(super) fn import_path<'m>(&self, id: &'m str) -> Cow<'m, str> {
        let path = types::written(id);
        if path == id {
            let own = self.loaded_modules.get(&types::own_id(id));
            return match own.filter(|m| m.package.is_none()) {
                Some(_) => types::reference(id),
                None => path,
            };
        }
        match self.loaded_modules.get(id).and_then(|m| m.package.as_ref()) {
            Some(package) => Cow::Owned(format!("{package}.{path}")),
            None => path,
        }
    }

    /// The imports of a phrase by module ids.
    pub(super) fn with_ids(&self, syntax: ModuleSyntax) -> ModuleSyntax {
        let ids = Arc::new(syntax).with_ids(&|path| self.module_id(path));
        Arc::unwrap_or_clone(ids)
    }
}
