/// What a run did with a module: reused what an earlier run kept, or
/// checked it again for the input that differs from what was kept.
#[derive(Clone, Debug, PartialEq)]
enum Reason {
    Reused,
    Restored,
    /// A store keeps no module whose inputs no answer stands for.
    NotStorable,
    /// Checked; the first read that is not as it was, as a person reads
    /// it, and none when nothing was kept.
    Changed(Option<String>),
}

/// How deep an explanation follows imports that changed; `…` stands for the
/// rest of a deeper chain.
const CHAIN: usize = 32;

/// Why each module was checked in the last run of `graph`, by name.
fn reasons(graph: &Graph, modules: &[Loaded], stores: bool) -> Vec<(String, Reason)> {
    let ran: HashMap<(String, String), Ran> = (graph.ran().into_iter())
        .filter(|ran| ran.gave != Gave::Returned)
        .filter(|ran| ran.query == queries::CHECKED || ran.query == queries::LOWERED)
        .map(|ran| ((ran.query.clone(), ran.key.clone()), ran))
        .collect();
    (modules.iter())
        .filter(|module| module.scope_of.is_none())
        .map(|module| {
            let ran = |query: &str| ran.get(&(query.to_owned(), look::path_key(module)));
            let reason = match (ran(queries::CHECKED), ran(queries::LOWERED)) {
                (Some(ran), _) => match &ran.because {
                    Some((query, key)) => changed(module, query, key, stores),
                    None => Reason::Changed(
                        (ran.gave != Gave::First).then(|| "value not kept".to_owned()),
                    ),
                },
                // an earlier run checked it and did not lower it
                (None, Some(ran)) if ran.because.is_none() => {
                    Reason::Changed(Some(facts::MODE.to_owned()))
                }
                _ if stores => Reason::Restored,
                _ => Reason::Reused,
            };
            (module.name.clone(), reason)
        })
        .collect()
}

/// The reason to check `module` again after its read of `query` and `key`
/// changed.
fn changed(module: &Loaded, query: &str, key: &str, stores: bool) -> Reason {
    let import = |name: &str| {
        let syntax = &module.syntax;
        let imports = (syntax.imports.iter())
            .chain(&syntax.inline_imports)
            .chain(&syntax.implicit)
            .any(|import| import.module == name);
        if imports {
            format!("import {name}")
        } else {
            "observed interface".to_owned()
        }
    };
    let part = key.rsplit(facts::SEP).next().unwrap_or(key);
    Reason::Changed(Some(match query {
        "untold" if stores => return Reason::NotStorable,
        "untold" | "proof item" | "lemmas" => "proof inputs".to_owned(),
        "setting" => key.to_owned(),
        "world" => facts::WORLD.to_owned(),
        "foreign" => facts::CONFIG.to_owned(),
        "shape" if module.virtual_of.is_some() => "module arguments".to_owned(),
        "shape" if module.expansion.is_none() => "REPL imports".to_owned(),
        "shape" => "plugin output".to_owned(),
        "exported" | "private" | "named" => import(part),
        "owner" | "site" | "before" => "project modules".to_owned(),
        _ => query.to_owned(),
    }))
}

impl ModuleCache {
    /// Whether later runs record what they do with each module, for
    /// [`ModuleCache::reasons`] and [`ModuleCache::report`].
    pub fn explain(&mut self, on: bool) {
        self.explain = on;
    }

    /// Keeps what the last run of `graph` did, if asked to.
    pub(super) fn tell(&mut self, graph: &Graph, modules: &[Loaded]) {
        self.reasons.clear();
        if !self.explain {
            return;
        }
        self.reasons = reasons(graph, modules, self.stores());
        #[cfg(feature = "native-project")]
        {
            let values = (self.store.as_ref()).map(|store| &*store.values as &dyn Values);
            self.report = Some(CheckReport::of(graph, modules, values));
        }
    }

    /// What the last run did, when it was asked to explain. `None` too for a
    /// run without a graph, as one of modules that import each other.
    #[cfg(feature = "native-project")]
    pub fn report(&self) -> Option<&CheckReport> {
        self.report.as_ref()
    }

    /// What the last run did with each module, by name, when it was asked
    /// to explain (else nothing): `reused`, `taken
    /// from the store`, `not storable`, `no earlier entry`, or the input
    /// that changed, an import followed to the change behind it
    /// (`import A.Base ← source`). Inputs are named, never their values.
    pub fn reasons(&self) -> Vec<(String, String)> {
        let mut reasons: Vec<(String, String)> = (self.reasons.iter())
            .map(|(module, _)| (module.clone(), self.explained(module, 0)))
            .collect();
        sort_str_pairs(&mut reasons);
        reasons
    }

    fn explained(&self, module: &str, depth: usize) -> String {
        let of = |module: &str| {
            let found = self.reasons.iter().find(|(name, _)| name == module);
            found.map(|(_, reason)| reason)
        };
        match of(module) {
            None => String::new(),
            Some(Reason::Reused) => "reused".to_owned(),
            Some(Reason::Restored) => "taken from the store".to_owned(),
            Some(Reason::NotStorable) => "not storable".to_owned(),
            Some(Reason::Changed(None)) => "no earlier entry".to_owned(),
            Some(Reason::Changed(Some(label))) => {
                let behind = (label.strip_prefix("import "))
                    .filter(|import| matches!(of(import), Some(Reason::Changed(Some(_)))))
                    .map(|import| {
                        if depth < CHAIN {
                            self.explained(import, depth + 1)
                        } else {
                            "…".to_owned()
                        }
                    });
                match behind {
                    Some(behind) => format!("{label} ← {behind}"),
                    None => label.clone(),
                }
            }
        }
    }
}
