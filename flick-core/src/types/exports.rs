//! The types and kinds of a module's exports, as `.iface` stores them.

use std::collections::BTreeMap;

use super::Checker;
use super::env::{Abi, Form, ModuleSignature, TypeDef};
use super::regions;
use super::services::Operation;
use super::ty::Type;
use crate::diagnostics::codes;
#[cfg(not(target_arch = "wasm32"))]
use crate::doc;
use crate::iface::{self, Decl, Entity, Export, Interface, Namespace};
use crate::sort::sort_dyn;
use crate::source::Span;
use crate::syntax::ts_mark;

#[cfg(test)]
mod capture_tests;
mod captures;
mod support;

impl Checker<'_> {
    /// Reports `FLICK-T064` for any exported value without an explicit
    /// signature whose inferred type leaks an abstract existential witness.
    pub(super) fn check_public_witnesses(&mut self, module: &str, interface: &Interface) {
        for export in &interface.exports {
            if export.entity.module == module
                && export.entity.namespace == Namespace::Value
                && !self.top.has_signature(&export.entity.name)
                && self
                    .env
                    .value(&export.entity)
                    .is_some_and(|ty| ty.contains(&mut |part| matches!(part, Type::Exists { .. })))
            {
                let span = export.at.map_or_else(
                    || Span::new(self.file, 0, 0),
                    |[start, end]| Span::new(self.file, start, end),
                );
                self.error(
                    codes::T064,
                    span,
                    format!(
                        "public value `{}` contains an abstract module witness; write an explicit `exists K : Sig. T` signature immediately above its definition",
                        export.entity.name
                    ),
                );
            }
        }
    }

    /// Stores the types and kinds of this module's exports.
    pub fn fill(&self, interface: &mut Interface) {
        // built-in instances are known to every module without an interface
        interface.instances = self
            .env
            .own_instances()
            .map(|i| self.exported_instance(i))
            .collect();
        self.export_companions(interface);
        self.export_invariants(interface);
        let exported: Vec<&str> = interface
            .exports
            .iter()
            .filter(|e| {
                e.entity.module == self.env.module && e.entity.namespace == Namespace::Value
            })
            .map(|e| e.entity.name.as_str())
            .collect();
        interface.suspended = (self.typing.suspended.iter())
            .filter(|(name, _)| exported.contains(&name.as_str()))
            .cloned()
            .collect();
        interface.passes = (self.typing.passes.iter())
            .filter(|(name, _)| exported.contains(&name.as_str()))
            .cloned()
            .collect();
        interface.lends = (self.top.lends.iter())
            .filter(|(name, ..)| exported.contains(&name.as_str()))
            .cloned()
            .collect();
        interface.pure_impls = (self.typing.pure_impls.iter())
            .filter(|(name, _)| exported.contains(&name.as_str()))
            .cloned()
            .collect();
        interface.params = (exported.iter())
            .map(|&name| (name.to_owned(), self.written_params(name)))
            .filter(|(_, params)| *params > 0)
            .collect();
        let makers = support::tagged(&self.typing.makers, &exported, |_| Vec::new());
        let servers = support::tagged(&self.typing.servers, &exported, Vec::clone);
        let tags = [(iface::MAKER, makers), (iface::SERVER, servers)];
        // inserted one by one, as the tags below are: `collect` would compile a
        // sort and a bulk build of its own
        interface.tags = BTreeMap::new();
        interface.tags.extend(
            (tags.into_iter())
                .filter(|(_, marked)| !marked.is_empty())
                .map(|(tag, marked)| (tag.to_owned(), marked)),
        );
        for export in &mut interface.exports {
            let entity = &export.entity;
            if entity.module != self.env.module {
                continue;
            }
            match entity.namespace {
                Namespace::Value | Namespace::Constructor => {
                    export.scheme = self.env.value(entity).map(|t| self.exported(t));
                }
                Namespace::Type => {
                    export.definition = self.env.type_def(&entity.module, &entity.name).map(|d| {
                        Box::new(self.exported_def(
                            (&entity.module, &entity.name),
                            d,
                            Some(export.decl),
                        ))
                    });
                }
            }
        }
        let cells = self.exported_cells(interface);
        if !cells.is_empty() {
            interface.tags.insert(iface::CELL.to_owned(), cells);
        }
        self.fill_type_tags(interface);
    }

    fn fill_type_tags(&self, interface: &mut Interface) {
        // the labelled types an importer may name, each with its kind
        let exported = |name: &str| {
            (interface.exports.iter()).any(|e| {
                e.entity.module == self.env.module
                    && e.entity.namespace == Namespace::Type
                    && e.entity.name == name
            })
        };
        let labels: Vec<(String, Vec<String>)> = (self.own_labels())
            .filter(|(name, _)| exported(name))
            .map(|(name, kind)| (name.clone(), vec![kind.clone()]))
            .collect();
        if !labels.is_empty() {
            interface.tags.insert(iface::LABEL.to_owned(), labels);
        }
        let mut forms = self.ts_forms();
        forms.retain(|(name, _)| exported(name));
        if !forms.is_empty() {
            interface.tags.insert(ts_mark::TAG.to_owned(), forms);
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            let mut c_forms = self.c_forms();
            c_forms.retain(|(name, _)| exported(name));
            if !c_forms.is_empty() {
                interface.tags.insert(iface::C_FORM.to_owned(), c_forms);
            }
        }
        let owners: Vec<(String, Vec<String>)> = (self.typing.owner_services.iter())
            .filter(|name| exported(name))
            .map(|name| (name.clone(), Vec::new()))
            .collect();
        if !owners.is_empty() {
            interface.tags.insert(iface::OWNER.to_owned(), owners);
        }
        let (sync, sync_readers) = self.exported_sync(interface);
        if !sync.is_empty() {
            interface.tags.insert(iface::SYNC.to_owned(), sync);
        }
        if !sync_readers.is_empty() {
            interface
                .tags
                .insert(iface::SYNC_READER.to_owned(), sync_readers);
        }
        let mut derived_types: Vec<(String, Vec<String>)> = self
            .derived
            .iter()
            .filter(|d| {
                exported(&d.class)
                    && !matches!(
                        self.env
                            .type_def(&self.env.module, &d.class)
                            .map(|t| &t.form),
                        Some(Form::Class { .. })
                    )
            })
            .map(|d| (d.class.clone(), Vec::new()))
            .collect();
        sort_dyn(&mut derived_types, &mut |a, b| a.cmp(b));
        derived_types.dedup();
        if !derived_types.is_empty() {
            interface
                .tags
                .insert(iface::DERIVE.to_owned(), derived_types);
        }
    }

    /// The types marked `@cell` an importer learns of: those the module
    /// exports, and those of other modules that its exports mention, each
    /// with its module, as the importer may not import that one. A built-in
    /// module is known to all.
    fn exported_cells(&self, interface: &Interface) -> Vec<(String, Vec<String>)> {
        let own = &self.env.module;
        let mut cells = Vec::new();
        let mut mentioned = |t: &Type| {
            if let Type::Con { module, name } = t
                && module != own
                && !self.env.is_builtin(module)
                && self.cell(module, name)
            {
                cells.push((name.to_string(), vec![module.to_string()]));
            }
        };
        for export in interface.exports.iter().filter(|e| e.entity.module == *own) {
            if let Some(scheme) = &export.scheme {
                scheme.visit(&mut mentioned);
            }
            if let Some(Form::Alias { body, .. }) = export.definition.as_ref().map(|d| &d.form) {
                body.visit(&mut mentioned);
            }
        }
        let exported = |name: &&String| {
            let entity =
                |e: &Export| e.entity.namespace == Namespace::Type && e.entity.name == **name;
            interface
                .exports
                .iter()
                .any(|e| e.entity.module == *own && entity(e))
        };
        cells.extend(
            (self.typing.cells.iter())
                .filter(exported)
                .map(|name| (name.clone(), Vec::new())),
        );
        sort_dyn(&mut cells, &mut |a, b| a.cmp(b));
        cells.dedup();
        cells
    }

    /// A type definition as importers see it: an opaque alias, and an ADT
    /// exported opaque, are nominal. `export: None` is the module's own view.
    fn exported_def(
        &self,
        (module, name): (&str, &str),
        d: &TypeDef,
        export: Option<Decl>,
    ) -> TypeDef {
        let nominal = match (&d.form, export) {
            (Form::Alias { opaque, .. }, Some(_)) => *opaque,
            (Form::Adt { .. }, Some(decl)) => decl == Decl::Opaque,
            _ => false,
        };
        // an importer cannot see the fields, so it is told the type hides
        let hidden = nominal
            && matches!(d.form, Form::Adt { .. })
            && self.opaque_stores_hidden(&Type::Con {
                module: module.into(),
                name: name.into(),
            });
        let variance = if matches!(d.form, Form::Alias { .. }) {
            Vec::new()
        } else {
            self.exported_variance(module, name, d)
        };
        // an importer reads the capabilities of a representation it cannot see
        let capabilities = if nominal || (export.is_some() && matches!(d.form, Form::Error)) {
            self.derived_contracts((module, name), d)
        } else {
            d.capabilities.clone()
        };
        let mut d = d.clone();
        d.variance = variance;
        d.capabilities = capabilities;
        d.waits = d.waits.iter().map(|w| self.exported(w)).collect();
        d.form = match d.form {
            // an opaque enum keeps what its values are: its literals
            Form::Adt {
                abi: Abi::Literal(literals),
                ..
            } if nominal => Form::Nominal { literals, hidden },
            _ if nominal => Form::Nominal {
                literals: Vec::new(),
                hidden,
            },
            Form::Alias { params, body, .. } => Form::Alias {
                params,
                body: self.exported(&body),
                opaque: false,
            },
            Form::Service {
                params,
                operations,
                effect,
            } => Form::Service {
                params,
                operations: operations
                    .into_iter()
                    .map(|o| Operation {
                        ty: self.exported(&o.ty),
                        name: o.name,
                        class: o.class,
                    })
                    .collect(),
                effect,
            },
            Form::Class {
                params,
                param_ownership,
                supers,
                methods,
                fundeps,
                defaults,
                default_sigs,
                derive,
            } => Form::Class {
                params,
                param_ownership,
                supers: supers.iter().map(|s| self.settle_arrow_stages(s)).collect(),
                methods,
                fundeps,
                defaults,
                default_sigs: default_sigs
                    .into_iter()
                    .map(|(n, ty)| (n, self.settle_arrow_stages(&ty)))
                    .collect(),
                derive,
            },
            Form::ModuleContract { requirements } => {
                // Value bodies can solve contract holes after the nominal
                // snapshots were completed. Publish the final solutions too.
                let mut signature = ModuleSignature::Structure { requirements };
                signature.map_types(&mut |ty| self.exported(ty));
                let ModuleSignature::Structure { requirements } = signature else {
                    unreachable!()
                };
                Form::ModuleContract { requirements }
            }
            Form::ModuleSignature { mut signature } => {
                signature.map_types(&mut |ty| self.exported(ty));
                Form::ModuleSignature { signature }
            }
            form => form,
        };
        d
    }

    /// Every value, constructor and type the module declares, exported or
    /// not, typed as [`Checker::fill`] types an export but with opaque
    /// types open: what the reference model (`flick-model`) checks the
    /// module against.
    pub fn declarations(&self) -> Interface {
        let value = |(entity, t): (&Entity, &Type)| Export {
            entity: entity.clone(),
            decl: if entity.namespace == Namespace::Constructor {
                Decl::Constructor
            } else {
                Decl::Let
            },
            parent: self.env.parent(entity).map(|(_, ty)| ty),
            scheme: Some(self.exported(t)),
            definition: None,
            blocked: None,
            at: None,
            #[cfg(not(target_arch = "wasm32"))]
            via: Vec::new(),
        };
        let ty = |(name, d): (&str, &TypeDef)| Export {
            entity: self.env.entity(Namespace::Type, name),
            decl: match d.form {
                Form::Nominal { .. } => Decl::Abstract,
                Form::Adt { .. } => Decl::Adt,
                Form::Error => Decl::Error,
                Form::Alias { .. } => Decl::Alias,
                Form::ModuleContract { .. } | Form::ModuleSignature { .. } => Decl::ModuleType,
                Form::Service { .. } => Decl::Service,
                Form::Class { .. } => Decl::Class,
                Form::Kind { .. } => Decl::Kind,
                Form::KindMember => Decl::KindMember,
                Form::TypeLet { .. } => Decl::TypeLet,
            },
            parent: None,
            scheme: None,
            definition: Some(Box::new(self.exported_def(
                (&self.env.module, name),
                d,
                None,
            ))),
            blocked: None,
            at: None,
            #[cfg(not(target_arch = "wasm32"))]
            via: Vec::new(),
        };
        let mut exports: Vec<Export> = self.env.own_values().map(value).collect();
        exports.extend(self.env.own_types().map(ty));
        if exports.len() > 1 {
            let order = flick_ir::sort_indices(exports.len(), &|i, j| {
                exports[i].entity.cmp(&exports[j].entity)
            });
            flick_ir::apply_order(&mut exports, order);
        }
        #[cfg(not(target_arch = "wasm32"))]
        let tags = {
            let mut tags = BTreeMap::new();
            let c_forms = self.c_forms();
            if !c_forms.is_empty() {
                tags.insert(iface::C_FORM.to_owned(), c_forms);
            }
            tags
        };
        #[cfg(target_arch = "wasm32")]
        let tags = BTreeMap::new();
        Interface {
            module: self.env.module.clone(),
            exports,
            instances: self
                .env
                .own_instances()
                .map(|i| self.exported_instance(i))
                .collect(),
            tags,
            passes: self.typing.passes.clone(),
            lends: self.top.lends.clone(),
            pure_impls: self.typing.pure_impls.clone(),
            #[cfg(not(target_arch = "wasm32"))]
            docs: doc::comments(self.text).into_iter().collect(),
            ..Interface::default()
        }
    }

    /// Companions of exported types and values (`T$member`, `f$member`):
    /// generated top-level companions and compiler-synthesized enum companions.
    fn export_companions(&self, interface: &mut Interface) {
        let own = |namespace: Namespace| -> Vec<String> {
            (interface.exports.iter())
                .filter(|e| e.entity.namespace == namespace && e.entity.module == self.env.module)
                .map(|e| e.entity.name.clone())
                .collect()
        };
        let types = own(Namespace::Type);
        let values = own(Namespace::Value);
        let mut declared: Vec<&Entity> = (self.env.own_values())
            .map(|(e, _)| e)
            .filter(|e| {
                e.namespace == Namespace::Value
                    && (e.name.split_once('$')).is_some_and(|(owner, _)| {
                        types.iter().any(|t| t == owner)
                            || (self.top.declares(&e.name) && values.iter().any(|v| v == owner))
                    })
                    && !interface.exports.iter().any(|x| x.entity == **e)
            })
            .collect();
        sort_dyn(&mut declared, &mut |a, b| a.cmp(b));
        for entity in declared {
            interface.exports.push(Export {
                entity: entity.clone(),
                decl: Decl::Let,
                parent: None,
                scheme: None,
                definition: None,
                blocked: None,
                at: None,
                #[cfg(not(target_arch = "wasm32"))]
                via: Vec::new(),
            });
        }
    }

    /// A type as importers see it: transparent aliases expanded, so they
    /// need no alias of a module they do not import.
    pub(super) fn exported(&self, t: &Type) -> Type {
        let t = self.settle_arrow_stages(&self.zonk(t));
        // a use elides `Live` again from the signature (`regions/live.rs`)
        let t = if regions::has_live(&t) {
            regions::strip_live(&t)
        } else {
            t
        };
        self.settle_arrow_stages(&self.without_aliases(&t))
    }

    /// `t`, whose arrows are settled, with its transparent aliases expanded.
    fn without_aliases(&self, t: &Type) -> Type {
        let (head, args) = t.spine();
        if let Type::Con { module, name } = head
            && let Some(Form::Alias {
                params,
                body,
                opaque: false,
            }) = self.env.type_def(module, name).map(|d| &d.form)
            && args.len() >= params.len()
        {
            let subst: Vec<(String, Type)> = params
                .iter()
                .cloned()
                .zip(args.iter().map(|a| (*a).clone()))
                .collect();
            let rest = args[params.len()..].iter().map(|a| (*a).clone());
            return self.exported(&Type::apps(body.substitute(&subst), rest));
        }
        match t.map_children(&mut |c| self.without_aliases(c)) {
            Type::Captured {
                ty,
                captures,
                value,
                elided,
            } => Type::Captured {
                ty,
                captures: Box::new(self.exported_capture_bound(&captures)),
                value,
                elided,
            },
            Type::Bounded { ty, captures } => Type::Bounded {
                ty,
                captures: Box::new(self.exported_capture_bound(&captures)),
            },
            other => other,
        }
    }
}
