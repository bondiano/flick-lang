impl Env<'_> {
    /// Whether a qualifier reaches the built-in module `module` without an
    /// import: one of the language package does; one of an official package
    /// needs its `import`, or an imported module that exposes it, unless code
    /// a plugin generated names it or it is the module's own name.
    fn sees(&self, module: &str) -> bool {
        implicit_package_of(module).is_none()
            || self.generated.contains(module)
            || module == self.module
    }

    /// Lets the code plugins generated, `text`, name the modules of official
    /// packages it names by their paths without an import of each, as a
    /// macro's absolute paths do: a `deriving` or a block names modules of
    /// its package the module need not import.
    // shortcut: the module's own code, and the user's code in a block's
    // holes, reach those modules too; scope them to generated code once the
    // checker tells a hole from the code around it
    pub fn reach_from_generated(&mut self, text: &str) {
        self.generated
            .extend(official_modules_named(text).map(str::to_owned));
    }

    /// Whether `module` is a built-in module of an official package that no
    /// import brings, or a module of one the run does not build in.
    pub fn hides(&self, module: &str) -> bool {
        !self.qualifiers.contains_key(module)
            && ((self.builtins.interfaces.contains_key(module) && !self.sees(module))
                || absent_package_of(module).is_some())
    }

    /// Import qualifiers that actually export this value. The loader already
    /// restricted these interfaces to the modules visible to this package.
    pub(super) fn imported_values(&self, name: &str) -> impl Iterator<Item = &str> {
        self.imported.iter().filter_map(move |qualifier| {
            let (_, interface) = self.qualified_module(qualifier)?;
            interface?.find(Namespace::Value, name)?;
            Some(qualifier.as_str())
        })
    }

    /// The shortest qualifier that names `module`.
    pub fn qualifier_of(&self, module: &str) -> Option<&str> {
        let builtin = self
            .builtins
            .interfaces
            .get_key_value(module)
            .filter(|(q, i)| !i.private && !self.qualifiers.contains_key(*q) && self.sees(q))
            .map(|(q, _)| q.as_str());
        self.qualifiers
            .iter()
            .filter(|(_, m)| *m == module)
            .map(|(q, _)| q.as_str())
            .chain(builtin)
            .min_by_key(|q| (q.len(), *q))
    }

    /// The shortest accessible qualifier through which `module.name` resolves
    /// as a type constructor (direct qualifier, import alias, re-exporting
    /// module, static parameter view, or nested child module), skipping any
    /// qualifier shadowed by `shadowed`.
    pub fn type_qualifier(
        &self,
        module: &str,
        name: &str,
        shadowed: &dyn Fn(&str) -> bool,
    ) -> Option<String> {
        fn visit(
            env: &Env<'_>,
            qualifier: &str,
            iface: &Interface,
            exports: &dyn Fn(&Interface) -> bool,
            shadowed: &dyn Fn(&str) -> bool,
            best: &mut Option<String>,
        ) {
            if !shadowed(qualifier)
                && exports(iface)
                && let Some((_, Some(resolved))) = env.qualified_module(qualifier)
                && resolved.module == iface.module
            {
                let shorter = best
                    .as_ref()
                    .is_none_or(|b| (qualifier.len(), qualifier) < (b.len(), b.as_str()));
                if shorter {
                    *best = Some(qualifier.to_owned());
                }
            }
            for (child_name, child_iface) in &iface.modules {
                let child = format!("{qualifier}.{child_name}");
                visit(env, &child, child_iface, exports, shadowed, best);
            }
        }
        let exports = |iface: &Interface| {
            iface
                .find(Namespace::Type, name)
                .is_some_and(|e| e.entity.module == module && e.entity.name == name)
        };
        if let Some(q) = self.qualifier_of(module)
            && !shadowed(q)
            && let Some((_, Some(iface))) = self.qualified_module(q)
            && exports(iface)
        {
            return Some(q.to_owned());
        }
        let mut best = None;
        for q in self.qualifiers.keys() {
            if let Some((_, Some(iface))) = self.qualified_module(q) {
                visit(self, q, iface, &exports, shadowed, &mut best);
            }
        }
        for (q, iface) in &self.builtins.interfaces {
            if !iface.private && !self.qualifiers.contains_key(q) && self.sees(q) {
                visit(self, q, iface.as_ref(), &exports, shadowed, &mut best);
            }
        }
        best
    }
}
