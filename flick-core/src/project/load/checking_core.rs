impl Checking<'_> {
    #[allow(clippy::too_many_lines)]
    fn check(
        &self,
        loaded: &Loaded,
        look: &dyn Look,
        lookup: &dyn Fn(&str) -> Option<Interface>,
        contracts: &dyn Fn(&str) -> Option<Interface>,
    ) -> Output {
        let tree = loaded
            .expansion
            .as_ref()
            .map_or(&loaded.parse.tree, |e| &e.tree);
        if let Some((index, inline)) = tree.nodes().enumerate().find(|(_, n)| {
            n.kind == K::InlineModuleDecl && !n.nodes().any(|n| n.kind == K::ModuleParamGroup)
        }) {
            return self.check_inline(loaded, tree, index, inline, look, lookup, contracts);
        }
        let (mut projections, mut local_dictionaries, contract_errors) =
            Self::virtual_contracts(loaded, lookup, contracts);
        let mut projected_syntax = (*loaded.syntax).clone();
        let (lexical, mut lexical_dictionaries) =
            self.lexical_environment(loaded, look, lookup, &mut projected_syntax);
        projections.extend(lexical);
        lexical_dictionaries.append(&mut local_dictionaries);
        let local_dictionaries = lexical_dictionaries;
        let projected_lookup = |name: &str| projections.get(name).cloned().or_else(|| lookup(name));
        let result_signature = Self::virtual_result_signature(loaded, lookup, contracts);
        for import in &mut projected_syntax.imports {
            let key = Self::binding_view_name(loaded, import.qualifier());
            if projections.contains_key(&key) {
                import.module = key;
            }
        }
        let module = resolve::Module {
            name: &loaded.name,
            file: loaded.file,
            text: self.text_of(loaded),
            tree,
            syntax: &projected_syntax,
            generated: loaded
                .expansion
                .as_ref()
                .map_or(resolve::NO_GENERATED, |e| e.len),
        };
        let (mut interface, mut resolved) = resolve::resolve(&module, &projected_lookup);
        resolved.retain(|diagnostic| {
            diagnostic.code != codes::R012
                || !loaded.virtual_of.as_ref().is_some_and(|context| {
                    loaded
                        .syntax
                        .imports
                        .iter()
                        .enumerate()
                        .any(|(index, import)| {
                            (Some(import.span) == diagnostic.span
                                || (index < context.capture.inherited_imports
                                    && import
                                        .exposing
                                        .iter()
                                        .chain(&import.plugins)
                                        .any(|item| Some(item.span) == diagnostic.span)))
                                && (index < context.capture.inherited_imports
                                    || context
                                        .capture
                                        .bindings
                                        .iter()
                                        .any(|b| import.alias.as_ref() == Some(&b.alias)))
                        })
                })
        });
        // a library's modules are another package's: they own their own instances
        // a saved module of the same package is as local as its source
        let local = |name: &str| {
            name == loaded.name
                || (look.owner(name))
                    .is_some_and(|owner| owner.package.as_deref() == loaded.definition_package())
        };
        let read = (self.project).map_or_else(Checked::default, |p| p.config.checked());
        let foreign_backend = self.foreign_backend_for(loaded);
        let options = types::Options {
            local: &local,
            limits: read.limits,
            no_let_assert: read.no_let_assert,
            thresholds: read.thresholds,
            watched: self.watched,
            stages_by_class: self.stages_by_class,
            foreign_backend: &foreign_backend,
            validate_foreign_metadata: self.env_ctx.validate_foreign_metadata,
            native_overrides: Some(self.env_ctx.native_overrides()),
            plugin_attributes: self.plugin_attributes,
        };
        let builtins = self.builtins_for(loaded);
        let mut diagnostics = loaded.parse.diagnostics.clone();
        let resolved_cleanly = !resolved.iter().any(|d| d.severity == Severity::Error);
        diagnostics.extend(resolved);
        diagnostics.extend(contract_errors);
        let broken = !loaded.parse.diagnostics.is_empty();
        let witnesses: Vec<_> = loaded
            .virtual_of
            .iter()
            .flat_map(|v| {
                v.capture.bindings.iter().map(|b| &b.argument).chain(
                    v.capture
                        .callee
                        .iter()
                        .flat_map(CalleeOrigin::contract_arguments),
                )
            })
            .filter_map(|argument| Self::argument_interface(argument, lookup, contracts))
            .collect();
        #[cfg_attr(slim, allow(unused_mut))]
        let ((mut checked, mut typing), check_elapsed) = timed(|| {
            types::check_typed_with_static_context(
                &module,
                &projected_lookup,
                &builtins,
                options,
                &mut interface,
                types::StaticContext {
                    max_params_by_function: read.max_params_by_function,
                    dictionaries: &local_dictionaries,
                    witnesses: &witnesses,
                    #[cfg(not(slim))]
                    ir_lookup: Some(lookup),
                    #[cfg(not(slim))]
                    module_file: Some(&|name| look.source(name).map(|i| self.modules[i].file)),
                    expansion: loaded.expansion.as_deref(),
                    skip_ir_types: !self.lowering()
                        || (self.cache.is_some() && self.cached_ir != CachedIr::Kept),
                    logic_types: self.keeps_verdicts,
                },
            )
        });
        debug!(micros = micros(check_elapsed), "frontend check");
        // types it cannot compile, which only a run that lowers looks for: why
        // the module is not lowered, and nothing a check says
        let mut refused: Vec<_> = (checked.extract_if(.., |d| d.code == codes::P012)).collect();
        if let Some(mut expected) = result_signature {
            if let Some(context) = &loaded.virtual_of {
                // Publish equalities using the caller-visible transparent
                // definitions; the body was checked through abstract imports.
                Self::virtual_result_errors(
                    &mut expected,
                    &interface,
                    context,
                    &witnesses,
                    &mut checked,
                );
            }
            interface = if loaded
                .virtual_of
                .as_ref()
                .is_some_and(|v| v.capture.arguments.is_empty())
            {
                expected.project(&interface)
            } else {
                expected.seal(&interface, &loaded.name)
            };
            if interface.parameterized.is_some() {
                interface.signature_explicit = loaded
                    .virtual_of
                    .as_ref()
                    .is_some_and(|v| Self::callee_signature_explicit(v, lookup, contracts));
            }
        }
        // what the plugins find from the types of their code stops lowering too
        if let Some(expansion) = &loaded.expansion {
            checked.extend(expansion.check_blocks(
                &loaded.editing,
                &typing.wildcards,
                options.thresholds,
            ));
        }
        if self.env_ctx.validate_foreign_metadata {
            self.validate_official_foreigns(&foreign_backend, &module, &typing, &mut checked);
        }
        self.watched_calls(loaded, &typing, &mut checked);
        let mut checked = types::beside_syntax_errors(tree, checked);
        let mut clean = !broken
            && resolved_cleanly
            && !checked.iter().any(|d| d.severity == Severity::Error)
            && !diagnostics.iter().any(|d| d.severity == Severity::Error);
        let projections = if clean {
            let projected = self.project_facts(loaded, &typing, &mut checked);
            clean = !checked.iter().any(|d| d.severity == Severity::Error);
            projected
        } else {
            Vec::new()
        };
        interface.private = loaded.syntax.header.as_ref().is_some_and(|h| h.private);
        interface.member_of.clone_from(&loaded.member_of);
        #[cfg(feature = "native-project")]
        if clean && interface.parameterized.is_some() {
            interface.template = Some(ModuleTemplate {
                source: self.text_of(loaded).to_owned(),
                materialized_body: loaded
                    .syntax
                    .header
                    .as_ref()
                    .and_then(|header| header.materialized_body.clone()),
                capture: loaded.virtual_of.as_ref().map(|v| v.capture.clone()),
            });
        }
        diagnostics.extend(checked);
        // a module that loaded and checked is the only one whose proofs or contracts are
        // about something
        let whole = clean && !self.known.unloaded.contains(&loaded.file);
        let mut proofs = Vec::new();
        let mut checked_contracts = Vec::new();
        #[cfg(all(feature = "ide", not(slim)))]
        let mut proof_evidence = Vec::new();
        #[cfg(all(feature = "ide", not(slim)))]
        let mut evidence = self.observe_proofs.then_some(&mut proof_evidence);
        #[cfg(all(not(feature = "ide"), not(slim)))]
        let mut evidence = None;
        #[cfg(not(slim))]
        let recovering_proofs = evidence.is_some() && !typing.proofs.is_empty();
        #[cfg(slim)]
        let recovering_proofs = false;
        if whole || recovering_proofs {
            use crate::project::builtins::builtin_laws;
            let stages = self.stages_by_class;
            let run = ir::Run {
                builtins: &|| builtin_modules_of(stages),
                builtin_laws: &|| builtin_laws(stages),
                project: &|name| self.lowered(name),
                proven: &|name| {
                    look.proof_module(name);
                    let proofs = self.proofs_of(name);
                    // what a proof takes of a certificate no answer stands for
                    if proofs.is_some_and(|proofs| !proofs.is_empty()) {
                        look.untracked();
                    }
                    proofs
                },
                all_contracted: self.all_contracted,
                contracts: &|name| {
                    self.by_name
                        .get(name)
                        .and_then(|&i| self.known.outputs[i].get())
                        .map_or(&[], |output| output.contracts.as_slice())
                },
            };
            #[cfg(not(slim))]
            let search = self
                .cache
                .and_then(|cache| cache.proof_search(&loaded.path));
            if whole {
                let record = |kind, module: &str, name: &str, item: Option<&ir::Item>| {
                    let _ = item;
                    look.proof_item(kind, module, name);
                };
                let (found, proven) = ir::check_proofs_with_reads(
                    &module,
                    &typing,
                    &run,
                    #[cfg(not(slim))]
                    evidence.take(),
                    #[cfg(not(slim))]
                    self.project.is_some_and(|p| p.config.unused_proof_premises),
                    #[cfg(not(slim))]
                    search,
                    self.can_reuse_proof(loaded).then_some(&record as &_),
                );
                diagnostics.extend(found);
                proofs = proven;
                let certified = self.certificate_uses(loaded, &typing, look, lookup, contracts);
                diagnostics.extend(ir::replay_certificates(&certified, &run));
            }
            #[cfg(not(slim))]
            if !whole && let Some(evidence) = evidence {
                ir::observe_proofs(&module, &typing, &run, &diagnostics, evidence, search);
            }
            let verify = self.proves_contracts(loaded);
            if whole && (verify || self.keeps_verdicts) {
                checked_contracts = ir::check_contracts(&module, &typing, &run, verify);
                if !self.keeps_verdicts {
                    let found = checked_contracts.iter();
                    diagnostics.extend(found.filter_map(ir::CheckedContract::diagnostic));
                }
            }
        }
        #[cfg(all(feature = "ide", not(slim)))]
        {
            typing.proof_evidence = proof_evidence;
        }
        interface.proofs = typing.proofs.iter().map(|p| p.name.clone()).collect();
        interface.lemmas = (typing.proofs.iter())
            .filter_map(|p| Some((p.name.clone(), p.lemma()?)))
            .collect();
        interface.certificates = certificates(&typing.proofs);
        let mut declarations = typing.declarations.clone();
        let mut ir = self.lower_if_clean(
            loaded,
            &module,
            &typing,
            whole && interface.parameterized.is_none() && refused.is_empty(),
            &mut declarations,
            &mut refused,
        );
        #[cfg(not(slim))]
        typing.clear_ir_types();
        if let Some(ir) = &mut ir {
            for scope in self.scopes_of(loaded) {
                if let Some(prefix) = lookup(&scope.key()) {
                    let mut bindings: Vec<_> = prefix
                        .exports
                        .iter()
                        .filter(|e| {
                            e.entity.namespace != Namespace::Type || e.decl == Decl::Service
                        })
                        .map(|e| e.entity.name.clone())
                        .collect();
                    bindings.extend(
                        prefix
                            .instances
                            .iter()
                            .filter(|i| i.module == loaded.name)
                            .map(|i| i.name.clone()),
                    );
                    sort_strings(&mut bindings);
                    bindings.dedup();
                    ir.initialization.prefixes.push(flick_ir::Prefix {
                        before: scope.before,
                        bindings,
                    });
                }
            }
            sort_unstable_dyn(&mut ir.initialization.prefixes, &mut |a, b| {
                a.before.cmp(&b.before)
            });
            ir.initialization.prefixes.dedup_by_key(|p| p.before);
        }
        if let Some(expansion) = &loaded.expansion {
            expansion.restore(&mut diagnostics, ir.as_mut());
            expansion.restore(&mut refused, None);
            expansion.place_interface(&mut interface);
            for contract in &mut checked_contracts {
                contract.each_span_mut(&mut |span| *span = expansion.place(*span));
            }
        }
        #[cfg(feature = "ide")]
        let typing = match &loaded.expansion {
            Some(expansion) => {
                let own = &self.sources.get(loaded.file).text;
                editor_names(typing, expansion, loaded.file, own)
            }
            None => typing,
        };
        if !(diagnostics.is_empty() && refused.is_empty()) && loaded.has_proofs() {
            look.untracked();
        }
        let interface = Arc::new(interface);
        Output {
            diagnostics,
            refused,
            lowering: false,
            #[cfg(feature = "ide")]
            typing: Arc::new(typing),
            #[cfg(feature = "ide")]
            inline_ide: Vec::new(),
            exported: if clean {
                Arc::clone(&interface)
            } else {
                Arc::new(Interface {
                    incomplete: broken,
                    ..exported(&interface)
                })
            },
            interface,
            ir: ir
                .filter(|_| {
                    self.cache.is_none() || self.cached_ir != CachedIr::Dropped || self.proving
                })
                .map(Arc::new),
            kept: Arc::default(),
            declarations,
            proofs,
            contracts: checked_contracts,
            projections,
        }
    }

    /// Whether a proof's reads tell a later run that it still holds: only
    /// in memory, where the IR it unfolds is at hand.
    fn can_reuse_proof(&self, loaded: &Loaded) -> bool {
        self.proving
            && self.cache.is_some_and(ModuleCache::asks_as_others)
            && !self.stores()
            && self.cached_ir == CachedIr::Kept
            && self.lowers(loaded)
            && loaded.has_proofs()
            && loaded.expansion.is_none()
            && loaded.scope_of.is_none()
            && loaded.virtual_of.is_none()
            && !loaded
                .parse
                .tree
                .nodes()
                .any(|n| n.kind == K::InlineModuleDecl)
    }
}

include!("checking_lower.rs");

include!("checking_foreign.rs");

include!("checking_inline_values.rs");

include!("checking_visibility.rs");

#[cfg(test)]
#[path = "checking_core_tests.rs"]
mod template_fallback_tests;
