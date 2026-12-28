impl ModuleCache {
    /// Refresh the package keys before checking any importer. Like source
    /// modules, packages can change between editor runs. Keep the allocation
    /// of an unchanged key so reused and rechecked modules still share it.
    fn refresh_package_keys(&mut self, packages: &BTreeMap<String, Interface>) {
        #[cfg(feature = "native-project")]
        if self.store.is_some() {
            return;
        }
        self.package_keys
            .retain(|name, _| packages.contains_key(name));
        for (name, interface) in packages {
            let key = comparable_copy(interface);
            if self.package_keys.get(name) != Some(&key) {
                self.package_keys.insert(name.clone(), key);
            }
        }
    }

    #[cfg(all(test, feature = "ide"))]
    pub(super) fn cached_imports(&self, module: &str) -> Vec<&Arc<Interface>> {
        self.entries
            .values()
            .flat_map(|(key, _, _)| &key.imports)
            .filter_map(|(import, _)| import.as_ref().filter(|i| i.module == module))
            .collect()
    }
}

impl Checking<'_> {
    fn repl_imports(&self, loaded: &Loaded) -> Option<&ReplSchemes> {
        self.cache?.repl_imports.get(&loaded.name)
    }

    /// Only the importer sees the replacement. Keep the defining module's
    /// source, IR, and the types captured by earlier phrases intact.
    fn imported_interface(&self, loaded: &Loaded, source: &Interface) -> Interface {
        let mut interface = source.clone();
        if let Some(schemes) = self
            .repl_imports(loaded)
            .and_then(|imports| imports.get(&source.module))
        {
            for export in &mut interface.exports {
                if export.entity.namespace == Namespace::Value
                    && let Some(scheme) = schemes.get(&export.entity.name)
                {
                    export.scheme = Some(scheme.clone());
                }
            }
        }
        interface
    }

    fn package_key(&self, name: &str) -> Option<Arc<Interface>> {
        self.cache?.package_keys.get(name).cloned()
    }

    /// Resolves, checks and, when asked and clean, lowers module `i` against
    /// the interfaces known so far, or reuses the cached output; with a
    /// cache, also the key to cache it by.
    fn module(
        &self,
        i: usize,
        interfaces: &[Option<Interface>],
        comparable: &[Option<Arc<Interface>>],
        digests: &[Option<String>],
    ) -> Outcome {
        let loaded = &self.modules[i];
        let known = |name: &str| self.visible_interface(loaded, interfaces, name);
        let lookup = |name: &str| known(name).map(|view| self.imported_interface(loaded, view));
        let contracts = |name: &str| self.raw_interface(interfaces, name).cloned();
        let check = |recorder: Option<&Recorder>| {
            let tracked = |name: &str| {
                if let Some(recorder) = recorder {
                    recorder.record(View::Visible, name);
                }
                lookup(name)
            };
            let raw = |name: &str| {
                if let Some(recorder) = recorder {
                    recorder.record(View::Raw, name);
                }
                contracts(name)
            };
            let mut output = self.timed(loaded, &tracked, &raw);
            if loaded.scope_of.is_some() {
                output = lexical_scope_output(output);
            }
            output
                .diagnostics
                .extend(self.namespace_import_errors(loaded, interfaces));
            output
        };
        // The in-memory proof path records unfolded definitions. Imported
        // certificates, selected contracts, and law bundles still need a
        // fresh run because the module key does not encode those premises.
        let fresh = (loaded.has_proofs() && !self.can_reuse_proof(loaded))
            || (self.proving && loaded.has_laws())
            || self.proves_contracts(loaded);
        let Some(cache) = self.cache.filter(|_| !fresh) else {
            return (check(None), None, None, Reason::Changed(Vec::new()));
        };
        let recorder = Recorder::default();
        #[cfg(feature = "native-project")]
        if let Some(store) = &cache.store {
            let (output, digest, reason) =
                self.stored(loaded, store, interfaces, digests, &recorder, || {
                    check(Some(&recorder))
                });
            return (output, None, digest, reason);
        }
        #[cfg(not(feature = "native-project"))]
        let _ = digests;
        let mut key = self.memory_key(loaded, interfaces, comparable, &lookup, &contracts);
        // an output that was lowered serves a run that would not lower: an
        // error in another module changes nothing the module reads
        let entry = cache.entries.get(&loaded.path);
        key.lower |= entry.is_some_and(|(cached, _, _)| cached.lower);
        let read = |input: &trace::Lookup| {
            self.observe(loaded, interfaces, input, |interface| {
                // A private or ascribed view may have the same name as
                // a package interface without exposing the same members.
                if self
                    .from_packages
                    .get(&input.module)
                    .is_some_and(|raw| ptr::eq(raw, interface))
                {
                    self.package_key(&input.module)
                } else {
                    Some(comparable_copy(interface))
                }
            })
        };
        match entry {
            Some((cached, output, reads))
                if (*cached == key
                    && reads.valid(read)
                    && output.proof_reads.as_deref().is_none_or(|proof| proof.valid(self)))
                    || stale_reuse(cache, cached, &key) =>
            {
                let mut output = output.clone();
                // re-exported names are declared where their module now says
                for import in loaded.syntax.imports.iter().chain(&loaded.syntax.implicit) {
                    if let Some(interface) = known(&import.module) {
                        redeclare(&mut output.interface, interface);
                        redeclare(&mut output.exported, interface);
                    }
                }
                debug!(module = %loaded.name, "module reused");
                (output, Some((key, reads.clone())), None, Reason::Reused)
            }
            _ => {
                let imports = (loaded.syntax.imports.iter())
                    .chain(&loaded.syntax.inline_imports)
                    .chain(&loaded.syntax.implicit)
                    .map(|i| i.module.as_str());
                let changed = entry.filter(|_| cache.explain).map_or_else(Vec::new, |(cached, _, _)| {
                    if *cached == key {
                        let input = if loaded.has_proofs() { "proof inputs" } else { "observed interface" };
                        vec![input.to_owned()]
                    } else {
                        cached.differs(&key, imports)
                    }
                });
                key.lower = self.lowers(loaded);
                let output = check(Some(&recorder));
                let keep = if loaded.has_proofs() && output.proof_reads.is_none() {
                    None
                } else {
                    recorder.observe(read).map(|reads| (key, reads))
                };
                (output, keep, None, Reason::Changed(changed))
            }
        }
    }
}
