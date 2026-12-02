impl Checking<'_> {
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
}
/// What checking one module produces.
#[derive(Clone)]
struct Output {
    proof_reads: Option<Arc<ProofReads>>,
    diagnostics: Vec<Diagnostic>,
    #[cfg(feature = "ide")]
    typing: Arc<types::Typing>,
    #[cfg(feature = "ide")]
    inline_ide: Vec<Analyzed>,
    /// The checked interface, which editors see.
    interface: Interface,
    /// What importers see: without types when the module has errors.
    exported: Interface,
    ir: Option<Arc<ir::Module>>,
    /// Every top-level entity with its type, for the reference model.
    declarations: Arc<Interface>,
    /// The proofs it declares, which a proof of an importer replays.
    proofs: Vec<ir::Proven>,
    /// The verified contracts certified for this module in this run.
    contracts: Vec<ir::ProvenContract>,
}

/// What importers see of a module: all of a clean one; of one with errors,
/// the exports and instances checking finished, typed, and the others by
/// name alone. One error then costs its importers what it broke, not every
/// type of the module.
fn exported(interface: &Interface, clean: bool) -> Interface {
    // a type left open holds variables of the module's own store, which no
    // interface writes and no importer may read with its own
    let mut out = interface.clone();
    if clean {
        return out;
    }
    for export in &mut out.exports {
        if !closed::export_is_closed(export) {
            (export.scheme, export.definition) = (None, None);
        }
    }
    out.instances.retain(closed::instance_is_closed);
    out
}

/// `interface` as a cache key compares it: without where its names are
/// declared and their docs, which checking does not read.
fn comparable_copy(interface: &Interface) -> Arc<Interface> {
    let mut copy = interface.clone();
    for export in &mut copy.exports {
        export.at = None;
    }
    copy.docs.clear();
    Arc::new(copy)
}

/// The names editors find and rename: those of the module's own text, and
/// those a plugin's code writes where the user wrote them, as a table
/// `Users` of a query that stands for `Users.table`.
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
            let types::Ref::Value { name, .. } = r else {
                return None;
            };
            let named = name
                .split_once('$')
                .map_or(name.as_str(), |(owner, _)| owner);
            let last = word.rsplit('.').next().unwrap_or(word);
            (at.end <= expansion.len && last == named).then(|| ((at.start, at.end), r.clone()))
        })
        .collect();
    typing.names.retain(|&(start, _), _| start < expansion.len);
    typing.names.extend(written);
    typing
        .type_names
        .retain(|&(start, _), _| start < expansion.len);
    typing
}
