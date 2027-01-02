impl Env<'_> {
    /// Binds each module an import exposes as `module M` under its path, as
    /// `import M` would, unless an import of the module itself takes the
    /// qualifier. A module the lookup cannot see stays unknown here.
    fn import_reexported(
        &mut self,
        syntax: &ModuleSyntax,
        imported: &dyn Fn(&str) -> Option<Interface>,
    ) {
        let mut paths: Vec<String> = (syntax.imports.iter())
            .filter_map(|import| self.interfaces.get(&import.module)?.as_ref())
            .flat_map(|interface| interface.qualifiers.iter().cloned())
            .collect();
        paths.sort_unstable();
        paths.dedup();
        for path in paths {
            let qualifier = written(&path).into_owned();
            if self.qualifiers.contains_key(&qualifier) {
                continue;
            }
            if !matches!(self.interfaces.get(&path), Some(Some(_))) {
                let Some(interface) = imported(&path) else {
                    continue;
                };
                if let Err(error) = self.learn(&interface) {
                    self.support_errors.push(error);
                }
                self.interfaces.insert(path.clone(), Some(interface));
            }
            self.imported.insert(qualifier.clone());
            self.qualifiers.insert(qualifier, path);
        }
    }
}
