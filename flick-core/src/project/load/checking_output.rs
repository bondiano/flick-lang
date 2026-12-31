/// What checking a module reads of the loader; shared by parallel checks.
#[allow(clippy::struct_excessive_bools, reason = "one per way a run checks")]
struct Checking<'a> {
    modules: &'a [Loaded],
    sources: &'a SourceMap,
    by_name: &'a BTreeMap<String, usize>,
    from_packages: &'a BTreeMap<String, Shared>,
    project: Option<&'a Project>,
    stages_by_class: bool,
    env_ctx: &'a super::environment::EnvironmentContext,
    #[cfg(not(slim))]
    package_when: &'a BTreeMap<String, String>,
    #[cfg(not(slim))]
    own_package_when: Option<&'a str>,
    /// The name of the project in the ecosystem of its backend.
    own_package: Option<&'a str>,
    /// The run lowers its modules, after an error too with `lower_failed`.
    lower: bool,
    lower_failed: bool,
    whole: Whole,
    #[cfg(all(feature = "ide", not(slim)))]
    observe_proofs: bool,
    /// The run has proofs or selected contracts: its modules keep their IR for them.
    proving: bool,
    /// Whether this run verifies contracts (`Mode::Prove`, `Mode::Evidence`, `prove_file`).
    prove_contracts: bool,
    /// When `Some`, only modules whose normalized path is in this set have
    /// their contracts verified.
    selected: Option<&'a HashSet<PathBuf>>,
    /// Every `(module, name)` declared with a contract across all loaded modules.
    all_contracted: &'a HashSet<(String, String)>,
    /// Whether a contract that is not verified is left to its verdict, and
    /// is no error of the module.
    keeps_verdicts: bool,
    cached_ir: CachedIr,
    lower_packages_only: bool,
    known: &'a Known,
    precompiled: &'a Precompiled,
    cache: Option<&'a ModuleCache>,
    /// Set when nobody waits for the run any more.
    stop: Option<&'a AtomicBool>,
    /// The plugins that watch names of every module.
    watching: &'a [super::plugins::Watching],
    /// Every name they watch, which the checker collects.
    watched: &'a types::Watched,
    /// Plugins that project post-check target-facing facts for checked modules.
    projecting: &'a [Projecting],
    /// Active validated plugin-declared custom `@attributes`.
    plugin_attributes: &'a Arc<[types::PluginAttribute]>,
    /// All that modules outside the run declare, for a REPL inside them.
    privates: &'a BTreeMap<String, Arc<Interface>>,
    /// Per-REPL-module private-view grants (`repl_module -> focused_module`).
    repl_private_access: &'a BTreeMap<String, String>,
}

impl Checking<'_> {
    #[cfg(feature = "contracts")]
    fn proves_contracts(&self, loaded: &Loaded) -> bool {
        self.prove_contracts
            && loaded.has_contracts()
            && self.selected.is_none_or(|s| s.contains(&loaded.path))
    }

    #[cfg(not(feature = "contracts"))]
    fn proves_contracts(&self, _: &Loaded) -> bool {
        let _ = (self.prove_contracts, self.selected);
        false
    }

    /// The package of a module, which names the tags of its constructors: its
    /// source package, else the project's.
    fn package_of<'l>(&'l self, loaded: &'l Loaded) -> Option<&'l str> {
        match &loaded.root {
            Root::Package(name) => Some(name),
            _ => self.own_package,
        }
    }

    fn lowers(&self, loaded: &Loaded) -> bool {
        #[cfg(feature = "native-project")]
        let saved = self.precompiled.saves(&loaded.root);
        #[cfg(not(feature = "native-project"))]
        let saved = matches!(loaded.root, Root::Package(_));
        self.lowering() && (!self.lower_packages_only || saved)
    }

    /// [`Checking::check`], logging how long it took.
    fn timed(
        &self,
        loaded: &Loaded,
        look: &dyn Look,
        lookup: &dyn Fn(&str) -> Option<Interface>,
        contracts: &dyn Fn(&str) -> Option<Interface>,
    ) -> Output {
        let (output, elapsed) = timed(|| self.check(loaded, look, lookup, contracts));
        debug!(module = %loaded.name, ?elapsed, micros = micros(elapsed), "module checked");
        output
    }

    /// The text checking reads: the module's own, followed by the code of
    /// its plugin blocks.
    fn text_of<'l>(&'l self, loaded: &'l Loaded) -> &'l str {
        loaded
            .expansion
            .as_ref()
            .map_or(&self.sources.get(loaded.file).text, |e| &e.text)
    }

    fn is_module_template(loaded: &Loaded) -> bool {
        loaded
            .syntax
            .header
            .as_ref()
            .is_some_and(|header| !header.parameters.is_empty())
    }

    fn module_template(loaded: &Loaded) -> Output {
        // A parsed `InlineModuleDecl` always carries the parser's `ModulePath`,
        // so this is a defensive recovery: the structure it would check is
        // gone. Mark what importers see incomplete exactly when parsing failed,
        // as `check` does on the ordinary path, so they trust names the parser
        // may have lost. Do not fabricate exports or a parameterized signature.
        let interface = Arc::new(Interface {
            module: loaded.name.clone(),
            ..Interface::default()
        });
        Output {
            diagnostics: loaded.parse.diagnostics.clone(),
            refused: Vec::new(),
            lowering: false,
            #[cfg(feature = "ide")]
            typing: Arc::new(types::Typing::default()),
            #[cfg(feature = "ide")]
            inline_ide: Vec::new(),
            exported: Arc::new(Interface {
                incomplete: !loaded.parse.diagnostics.is_empty(),
                ..(*interface).clone()
            }),
            interface: Arc::clone(&interface),
            ir: None,
            kept: Arc::default(),
            declarations: interface,
            proofs: Vec::new(),
            contracts: Vec::new(),
            projections: Vec::new(),
        }
    }

    /// Adds to `checked` what the watching plugins find wrong with the places
    /// of `loaded` that call the names each watches, at spans of the module's
    /// own text; a plugin gets what it collected from this module's blocks,
    /// if any. Its answer about a row that does not allow what is asked
    /// stands for the compiler's refusal there.
    fn watched_calls(
        &self,
        loaded: &Loaded,
        typing: &types::Typing,
        checked: &mut Vec<Diagnostic>,
    ) {
        if typing.call_sites.is_empty() {
            return;
        }
        let expansion = loaded.expansion.as_deref();
        let sites = plugin_calls::placed_sites(&typing.call_sites, expansion, loaded.file);
        let answers: Vec<Diagnostic> = (self.watching.iter())
            .flat_map(|w| {
                // Each block of a collected group holds the same state,
                // already collected from all its blocks, not just this one.
                let state = (loaded.editing.iter())
                    .find(|e| e.plugin.id() == w.plugin.id())
                    .map(|e| Arc::clone(&e.state));
                let state = state.as_deref().unwrap_or(&[]);
                plugin_calls::check_calls(
                    w.plugin.as_ref(),
                    &w.package,
                    &w.watched,
                    &sites,
                    state,
                    loaded.file,
                )
            })
            .collect();
        plugin_calls::answered(checked, &answers, &typing.call_sites, &sites, loaded.file);
        checked.extend(answers);
    }

    /// Collects versioned target-facing [`flick_plugin::ProjectionFact`]s for
    /// `loaded` from every projecting plugin that expanded at least one block
    /// or watched at least one call site in this module, validating schema
    /// names, versions, declarations, and per-module uniqueness.
    fn project_facts(
        &self,
        loaded: &Loaded,
        typing: &types::Typing,
        checked: &mut Vec<Diagnostic>,
    ) -> Vec<flick_plugin::ProjectionFact> {
        if self.projecting.is_empty() {
            return Vec::new();
        }
        let placed_calls = if typing.call_sites.is_empty() {
            Vec::new()
        } else {
            plugin_calls::placed_sites(&typing.call_sites, loaded.expansion.as_deref(), loaded.file)
        };
        let module_span = loaded
            .syntax
            .header
            .as_ref()
            .map_or_else(|| Span::new(loaded.file, 0, 0), |h| h.span);
        let mut out = Vec::new();
        let mut seen: HashMap<String, String> = HashMap::new();
        for p in self.projecting {
            let Some(input) = self.module_facts_for(p, loaded, typing, &placed_calls) else {
                continue;
            };
            match p.plugin.project_facts(&input) {
                Ok(facts) => validate_projected_facts(
                    p,
                    &loaded.name,
                    module_span,
                    facts,
                    &mut seen,
                    &mut out,
                    checked,
                ),
                Err(why) => checked.push(Diagnostic::error(
                    codes::P036,
                    format!("plugin `{}` failed projecting facts: {why}", p.package),
                    module_span,
                )),
            }
        }
        out.sort_by(|a, b| a.schema.cmp(&b.schema).then_with(|| a.version.cmp(&b.version)));
        out
    }

    fn module_facts_for(
        &self,
        p: &Projecting,
        loaded: &Loaded,
        typing: &types::Typing,
        placed_calls: &[flick_plugin::CallSite],
    ) -> Option<flick_plugin::ModuleFacts> {
        let expansion = loaded.expansion.as_deref();
        let mut editors: Vec<_> = (loaded.editing.iter())
            .filter(|e| e.plugin.id() == p.plugin.id())
            .collect();
        editors.sort_by_key(|e| (e.start, e.block.head.as_str(), e.block.text.as_str()));
        let state = editors
            .first()
            .map_or(&[][..], |e| e.state.as_ref())
            .to_vec();
        let blocks: Vec<flick_plugin::BlockFacts> = editors
            .into_iter()
            .map(|e| {
                let facts = expansion
                    .map_or_else(Vec::new, |exp| exp.facts(e.start, &typing.wildcards));
                flick_plugin::BlockFacts {
                    block: e.block.clone(),
                    facts,
                }
            })
            .collect();
        let calls: Vec<flick_plugin::CallSite> = self
            .watching
            .iter()
            .find(|w| w.plugin.id() == p.plugin.id())
            .map_or_else(Vec::new, |w| {
                placed_calls
                    .iter()
                    .filter(|c| match &c.tagged {
                        Some(tagged) => w.watched.tag(&tagged.tag),
                        None => w.watched.holds(&c.module, &c.name),
                    })
                    .cloned()
                    .collect()
            });
        if blocks.is_empty() && calls.is_empty() {
            return None;
        }
        Some(flick_plugin::ModuleFacts {
            module: loaded.name.clone(),
            blocks,
            state,
            calls,
        })
    }
}

fn validate_projected_facts(
    p: &Projecting,
    module_name: &str,
    module_span: Span,
    facts: Vec<flick_plugin::ProjectionFact>,
    seen: &mut HashMap<String, String>,
    out: &mut Vec<flick_plugin::ProjectionFact>,
    checked: &mut Vec<Diagnostic>,
) {
    for fact in facts {
        let error = if !plugin_metadata::is_valid_projection_schema(&fact.schema) {
            Some(format!(
                "plugin `{}` projected invalid schema `{}`: expected a dot-separated lowercase schema name such as `pkg.facts`",
                p.package, fact.schema
            ))
        } else if plugin_metadata::is_reserved_projection_schema(&fact.schema) {
            Some(format!(
                "plugin `{}` cannot project reserved compiler schema `{}`",
                p.package, fact.schema
            ))
        } else if !p.schemas.iter().any(|s| s == &fact.schema) {
            Some(format!(
                "plugin `{}` projected undeclared schema `{}`: declare it in `PluginMetadata.projections`",
                p.package, fact.schema
            ))
        } else if !plugin_metadata::is_valid_projection_version(&fact.version) {
            Some(format!(
                "plugin `{}` projected schema `{}` with invalid version `{}`: expected strict SemVer `major.minor.patch`",
                p.package, fact.schema, fact.version
            ))
        } else if let Some(owner) = seen.get(&fact.schema) {
            Some(format!(
                "duplicate projection schema `{}` for module `{module_name}` (already projected by plugin `{owner}`)",
                fact.schema
            ))
        } else {
            None
        };
        if let Some(msg) = error {
            checked.push(Diagnostic::error(codes::P036, msg, module_span));
            continue;
        }
        seen.insert(fact.schema.clone(), p.package.clone());
        out.push(fact);
    }
}
/// What checking one module produces.
struct Output {
    diagnostics: Vec<Diagnostic>,
    /// Why it was not lowered.
    refused: Vec<Diagnostic>,
    /// The run asked to lower it.
    lowering: bool,
    #[cfg(feature = "ide")]
    typing: Arc<types::Typing>,
    #[cfg(feature = "ide")]
    inline_ide: Vec<Analyzed>,
    /// The checked interface, which editors see.
    interface: Arc<Interface>,
    /// What importers see: without types when the module has errors.
    exported: Arc<Interface>,
    /// The IR while the check still works on it, and once it is done.
    ir: Option<Arc<ir::Module>>,
    kept: Arc<Kept>,
    /// Every top-level entity with its type, for the reference model.
    declarations: Arc<Interface>,
    /// The proofs it declares, which a proof of an importer replays.
    proofs: Vec<ir::Proven>,
    /// The contracts of this module that this run checked.
    contracts: Vec<ir::CheckedContract>,
    /// Target-facing facts projected by plugins for this module.
    projections: Vec<flick_plugin::ProjectionFact>,
}

impl Output {
    /// All it reports in a run that asked for all of it.
    fn reported(&self) -> Vec<Diagnostic> {
        self.diagnostics.iter().chain(&self.refused).cloned().collect()
    }
}

/// What importers see of a module with errors, which show all of a clean
/// one: the exports and instances checking finished, typed, and the others
/// by name alone. One error then costs its importers what it broke, not
/// every type of the module.
fn exported(interface: &Interface) -> Interface {
    // a type left open holds variables of the module's own store, which no
    // interface writes and no importer may read with its own
    let mut out = interface.clone();
    for export in &mut out.exports {
        if !closed::export_is_closed(export) {
            (export.scheme, export.definition) = (None, None);
        }
    }
    out.instances.retain(closed::instance_is_closed);
    out
}

/// The names editors find and rename: those of the module's own text, and
/// those a plugin's code writes where the user wrote them, as a table
/// `Users` of a query that stands for `Users.table`, or a constructor.
#[cfg(feature = "ide")]
fn editor_names(
    mut typing: types::Typing,
    expansion: &Expansion,
    file: FileId,
    own: &str,
) -> types::Typing {
    let written: Vec<_> = (typing.names.iter())
        .filter(|((start, _), _)| *start >= expansion.len)
        .filter_map(|(&(start, end), r)| {
            let at = expansion.place(Span::new(file, start, end));
            let word = own.get(at.start as usize..at.end as usize)?;
            let named = match r {
                types::Ref::Value { name, .. } => name
                    .split_once('$')
                    .map_or(name.as_str(), |(owner, _)| owner),
                types::Ref::Constructor(con) => con.name.as_str(),
                _ => return None,
            };
            let last = word.rsplit('.').next().unwrap_or(word);
            let start = at.end - u32::try_from(last.len()).ok()?;
            (at.end <= expansion.len && last == named).then(|| ((start, at.end), r.clone()))
        })
        .collect();
    typing.names.retain(|&(start, _), _| start < expansion.len);
    typing.names.extend(written);
    typing
        .type_names
        .retain(|&(start, _), _| start < expansion.len);
    typing
}
