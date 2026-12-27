impl Env<'_> {
    /// Brings what the imports a module does not write expose, `Std.Prelude`
    /// in a project that declares `std`: its names below the module's own
    /// imports, and its path and the modules it exposes as `module M` as
    /// qualifiers, unless the module's imports already take them. Name
    /// resolution does not see these imports, so they are not the module's
    /// imports: the checker reports a name such a module does not export.
    fn import_implicit(
        &mut self,
        syntax: &ModuleSyntax,
        imported: &dyn Fn(&str) -> Option<Interface>,
    ) {
        for import in &syntax.implicit {
            let Some(interface) = imported(&import.module) else {
                continue;
            };
            if import.exposing.iter().any(|i| i.kind == ItemKind::All) {
                for export in &interface.exports {
                    let key = (export.entity.namespace, export.entity.name.clone());
                    self.implicit.entry(key).or_insert_with(|| export.entity.clone());
                }
            }
            let paths = [import.module.clone()].into_iter();
            for path in paths.chain(interface.qualifiers.iter().cloned()) {
                if import.alias.is_none() && self.qualifiers.contains_key(&*written(&path)) {
                    continue;
                }
                if !matches!(self.interfaces.get(&path), Some(Some(_))) {
                    let found = if path == import.module {
                        Some(interface.clone())
                    } else {
                        imported(&path)
                    };
                    let Some(found) = found else {
                        continue;
                    };
                    if let Err(error) = self.learn(&found) {
                        self.support_errors.push(error);
                    }
                    self.interfaces.insert(path.clone(), Some(found));
                }
                let alias = import.alias.as_deref().filter(|_| path == import.module);
                let qualifier = alias.map_or_else(|| written(&path).into_owned(), str::to_owned);
                self.qualifiers.insert(qualifier, path);
            }
        }
    }
}
