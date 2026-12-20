//! Lowering module type declarations, constructor field types, and solved
//! typing tables into IR types after type checking finishes.

use std::collections::{BTreeSet, HashSet};
use std::mem;

use flick_ir::{ConstructorDecl, IrType, Rep, TypeDecl, TypeRef};

use super::Checker;
use super::env::Form;
use super::gadt::scheme::built;
pub(super) use super::ir_type_decl_helpers::collect_free_vars;
use super::ir_type_decl_helpers::{
    fun_params, lower_adt_lift_fields, variant_record_labels_written,
};
use super::ir_types::{IrTypeLower, is_layout_kind, kind_params, peel_scheme};
use super::kinds::Kind;
use super::lang::{self, Lang};
use super::options::ModuleLookup;
use super::ty::Type;
use super::typing::{IndexWorker, Ref, Typing};
use super::variance::decl_param_names;
use crate::diagnostics::codes;
use crate::iface::{Entity, Namespace};
use crate::source::Span;
use crate::syntax::cst::{Node, foreign_group_entries};
use crate::syntax::kind::SyntaxKind as K;

impl Checker<'_> {
    /// Populates the IR type tables on `typing` once the module is fully solved.
    #[allow(clippy::too_many_lines)]
    pub(super) fn finish_ir_types(
        &mut self,
        typing: &mut Typing,
        ir_lookup: Option<ModuleLookup<'_>>,
    ) {
        let pending_ir = mem::take(&mut typing.pending_ir_values);
        let pending_args = mem::take(&mut typing.pending_type_args);
        let pending_cons = mem::take(&mut typing.pending_con_uses);
        let pending_locals = mem::take(&mut typing.pending_ir_local_schemes);
        let pending_coercions = mem::take(&mut typing.pending_coercion_targets);
        let pending_data_lifts = mem::take(&mut typing.pending_data_lift_targets);

        let mut lower = IrTypeLower::with_lookup(self, ir_lookup);
        let mut waiting = Vec::new();
        lower.storage_regions = typing
            .scope_skolems
            .iter()
            .filter_map(|(id, at)| Some((*id, typing.storage_blocks.get(at)?.clone())))
            .collect();
        lower
            .storage_regions
            .extend(typing.borrow_regions.iter().map(|(&id, n)| (id, n.clone())));
        lower.erased_skolems.clone_from(&typing.erased.skolems);

        for (at, ty) in pending_ir.iter().chain(&typing.pending_types) {
            if typing.ir_values.contains_key(at) {
                continue;
            }
            if let Some(ir_ty) = lower.lower(ty) {
                typing.ir_values.insert(*at, ir_ty);
            }
        }
        for (at, ty) in &pending_coercions {
            if let Some(ir_ty) = lower.lower(ty) {
                typing.ir_coercion_targets.insert(*at, ir_ty);
            }
        }
        for (at, ty) in &pending_data_lifts {
            if let Some(ir_ty) = lower.lower(ty) {
                typing.ir_data_lift_targets.insert(*at, ir_ty);
            }
        }
        for dl in typing
            .data_lifts
            .values_mut()
            .chain(typing.hole_body_data_lifts.values_mut())
        {
            lower_adt_lift_fields(&mut lower, dl);
        }
        for coercion in &mut typing.dict_coercions {
            for method in &mut coercion.methods {
                method.source_ir = lower.lower(&method.source_ty);
                method.target_ir = lower.lower(&method.target_ty);
                if let Some(dl) = &mut method.lift {
                    lower_adt_lift_fields(&mut lower, dl);
                }
            }
        }
        for (at, args) in &pending_args {
            let scheme = || {
                if let Some((module, name)) = typing.pure_impl_dispatch.get(at) {
                    return self.env.value(&Entity {
                        module: module.clone(),
                        namespace: Namespace::Value,
                        name: name.clone(),
                    });
                }
                if let Some(worker) = typing.builtin_index.get(at) {
                    let lang = match worker {
                        IndexWorker::ListGet => Lang::ListItemAt,
                        IndexWorker::LocalArrayGet => Lang::LocalArrayGetOption,
                        IndexWorker::LocalArrayMut => Lang::LocalArraySet,
                    };
                    return lang::table().find(lang).and_then(|e| {
                        self.env.value(&Entity {
                            module: e.module.clone(),
                            namespace: Namespace::Value,
                            name: e.name.clone(),
                        })
                    });
                }
                match typing.names.get(at) {
                    Some(Ref::Value { module, name } | Ref::Method { module, name }) => {
                        self.env.value(&Entity {
                            module: module.clone(),
                            namespace: Namespace::Value,
                            name: name.clone(),
                        })
                    }
                    _ => None,
                }
            };
            if let Some(lowered) = lower.lower_instantiation(args, scheme) {
                typing.ir_type_args.entry(*at).or_insert(lowered);
            }
        }
        for (at, entity, args) in &pending_cons {
            let scheme = self.env.value(entity);
            if let Some(mut type_args) = lower.lower_instantiation(args, || scheme) {
                if let Some(scheme) = scheme {
                    let (vars, _, body) = peel_scheme(scheme);
                    // the answers its type's hidden parameters take here
                    let subst: Vec<(String, Type)> = (vars.iter().zip(args))
                        .map(|(v, (_, ty))| (v.name.clone(), ty.clone()))
                        .collect();
                    let built_here = built(body).substitute(&subst);
                    let answers = self.waits_of(&built_here).unwrap_or_default();
                    for answer in answers {
                        type_args.extend(lower.lower(&answer));
                    }
                }
                typing.ir_type_args.entry(*at).or_insert(type_args.clone());
                if let Some(scheme) = scheme {
                    let (vars, _, body) = peel_scheme(scheme);
                    let mut layout_vars = lower.scheme_params(&vars, body);
                    layout_vars.extend(lower.hidden_names(built(body)));
                    let raw_fields = fun_params(body);
                    let decl_fields: Option<Vec<TypeRef>> =
                        raw_fields.iter().map(|f| lower.lower(f)).collect();
                    if let Some(decl_fields) = decl_fields {
                        if layout_vars.len() == type_args.len() {
                            let subst: Vec<(&str, &TypeRef)> = layout_vars
                                .iter()
                                .map(String::as_str)
                                .zip(type_args.iter())
                                .collect();
                            let inst: Vec<TypeRef> = decl_fields
                                .iter()
                                .map(|f| f.substitute(&subst, &mut lower.interner))
                                .collect();
                            typing.ir_con_fields.insert(*at, inst);
                        } else if layout_vars.is_empty() {
                            typing.ir_con_fields.insert(*at, decl_fields);
                        }
                    }
                }
            }
        }
        for (at, scheme) in &pending_locals {
            if let Some(lowered) = lower.lower_scheme(scheme) {
                typing.ir_local_schemes.insert(*at, lowered);
            }
        }

        // Top-level value, foreign and class-default schemes.
        let top_entities: Vec<(String, Type)> = self
            .env
            .local_values()
            .map(|(n, t)| (n.to_owned(), t.clone()))
            .collect();
        for (name, scheme) in &top_entities {
            if let Some(lowered) = lower.lower_scheme(scheme) {
                typing.ir_top_schemes.insert(name.clone(), lowered);
            }
        }

        // Module type declarations and constructor field types.
        self.collect_ir_type_decls(&mut lower, typing, &mut waiting);
        drop(lower);
        self.refuse_waiting(waiting);
    }

    /// P012 for each type declaration whose fields or body wait on a
    /// type-level call that no hidden parameter of it answers: one over a
    /// GADT index or an existential, or a type that takes such parameters
    /// applied to fewer arguments than it takes.
    // shortcut: those calls are refused; a constructor's own hidden parameters would answer them
    fn refuse_waiting(&mut self, waiting: Vec<((u32, u32), String)>) {
        for ((start, end), shown) in waiting {
            self.error(
                codes::P012,
                Span::new(self.file, start, end),
                format!(
                    "a field or the body of `{shown}` waits on a type-level call that no parameter of `{shown}` answers, which this compiler cannot compile yet: write a type that reduces"
                ),
            );
        }
    }

    /// Lowers only the top-level schemes of `foreign` declarations when full
    /// IR type lowering is skipped (for example during `CachedIr::Untyped`
    /// target preflight), so backends always have `Foreign.ty`.
    pub(super) fn finish_foreign_ir_types(
        &self,
        typing: &mut Typing,
        ir_lookup: Option<ModuleLookup<'_>>,
    ) {
        let Some(root) = self.root else { return };
        let mut lower = IrTypeLower::with_lookup(self, ir_lookup);
        for decl in root.nodes() {
            if decl.kind == K::ForeignDecl {
                if let Some(name) = super::toplevel::foreign_name(decl, self.text) {
                    self.lower_foreign_top_scheme(&mut lower, typing, name);
                }
            } else if decl.kind == K::ForeignGroup {
                for entry in foreign_group_entries(decl) {
                    if let Some(name) = super::toplevel::foreign_name(entry, self.text) {
                        self.lower_foreign_top_scheme(&mut lower, typing, name);
                    }
                }
            } else if decl.kind == K::LetDecl
                && typing
                    .native_overrides
                    .iter()
                    .any(|(r, _)| *r == decl.range())
            {
                if let Some(name) = super::bindings::let_parts(decl, self.text).name {
                    self.lower_foreign_top_scheme(&mut lower, typing, &name);
                }
            } else if decl.kind == K::RecGroup {
                for member in decl
                    .nodes()
                    .filter(|n| n.kind == K::Members)
                    .flat_map(Node::nodes)
                {
                    if member.kind == K::LetDecl
                        && typing
                            .native_overrides
                            .iter()
                            .any(|(r, _)| *r == member.range())
                        && let Some(name) = super::bindings::let_parts(member, self.text).name
                    {
                        self.lower_foreign_top_scheme(&mut lower, typing, &name);
                    }
                }
            }
        }
    }

    fn lower_foreign_top_scheme(
        &self,
        lower: &mut IrTypeLower<'_, '_>,
        typing: &mut Typing,
        name: &str,
    ) {
        let entity = self.env.entity(Namespace::Value, name);
        if let Some(scheme) = self.env.value(&entity)
            && let Some(lowered) = lower.lower_scheme(scheme)
        {
            typing.ir_top_schemes.insert(name.to_owned(), lowered);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "lowers module type/error declarations, foreign type forms, and constructor layouts"
    )]
    fn collect_ir_type_decls(
        &self,
        lower: &mut IrTypeLower<'_, '_>,
        typing: &mut Typing,
        waiting: &mut Vec<((u32, u32), String)>,
    ) {
        let Some(root) = self.root else { return };
        let module = &self.env.module;
        let mut seen = HashSet::new();
        let mut pending_attrs: Vec<&Node> = Vec::new();
        for decl in root.nodes() {
            if decl.kind == K::Attribute {
                pending_attrs.push(decl);
                continue;
            }
            let attrs = mem::take(&mut pending_attrs);
            if !matches!(decl.kind, K::TypeDecl | K::ErrorDecl) {
                continue;
            }
            let Some(name_tok) = decl.child_tokens().find(|t| t.kind == K::Con) else {
                continue;
            };
            let name = name_tok.text(self.text).to_owned();
            if !seen.insert(name.clone()) {
                continue;
            }
            let Some(def) = self.env.type_def(module, &name) else {
                continue;
            };
            if matches!(def.form, Form::Alias { opaque: false, .. })
                || super::lang::table().row_operation(module, &name).is_some()
            {
                continue;
            }
            let foreign_forms = self.collect_foreign_type_forms(&attrs);
            lower.waiting.clear();
            lower.unanswered = false;
            let kinds = kind_params(&def.kind);
            let written_names = decl_param_names(root, self.text, &name);
            let names: Vec<String> = (0..kinds.len())
                .map(|i| {
                    written_names
                        .as_ref()
                        .and_then(|ns| ns.get(i))
                        .cloned()
                        .unwrap_or_else(|| format!("a{i}"))
                })
                .collect();
            let mut params: Vec<String> = (names.iter().zip(&kinds))
                .filter(|(_, k)| is_layout_kind(k))
                .map(|(n, _)| n.clone())
                .collect();
            let written = Type::apps(Type::con(module, &name), names.into_iter().map(Type::Var));
            params.extend(lower.hidden_names(&written));
            let error = matches!(def.form, Form::Error);
            let alias = match &def.form {
                Form::Alias {
                    body, opaque: true, ..
                } => lower.lower(body),
                _ => None,
            };
            let mut constructors = Vec::new();
            let variants: Vec<&Node> = decl.nodes().filter(|n| n.kind == K::Variant).collect();
            let abi = typing.abis.get(&name).cloned().unwrap_or_default();
            for (i, variant) in variants.iter().enumerate() {
                let Some(cname_tok) = variant.child_tokens().find(|t| t.kind == K::Con) else {
                    continue;
                };
                let cname = cname_tok.text(self.text).to_owned();
                let rep = abi.rep(i);
                #[cfg(not(target_arch = "wasm32"))]
                let (record, record_written) = {
                    let written = variant_record_labels_written(variant, self.text);
                    let sorted = written.as_ref().map(|labels| {
                        let mut s = labels.clone();
                        flick_ir::sort_strings_utf16(&mut s);
                        s
                    });
                    (sorted, written)
                };
                #[cfg(target_arch = "wasm32")]
                let record = variant_record_labels_written(variant, self.text).map(|mut labels| {
                    flick_ir::sort_strings_utf16(&mut labels);
                    labels
                });
                if let Some(cdecl) = self.build_ctor_decl(
                    lower,
                    &name,
                    &params,
                    &kinds,
                    &cname,
                    rep,
                    record,
                    #[cfg(not(target_arch = "wasm32"))]
                    record_written,
                ) {
                    typing.ir_ctor_fields.insert(cname, cdecl.fields.clone());
                    constructors.push(cdecl);
                }
            }
            if error
                && variants.is_empty()
                && let Some(cdecl) = self.build_ctor_decl(
                    lower,
                    &name,
                    &params,
                    &kinds,
                    &name,
                    Rep::Tagged,
                    None,
                    #[cfg(not(target_arch = "wasm32"))]
                    None,
                )
            {
                typing
                    .ir_ctor_fields
                    .insert(name.clone(), cdecl.fields.clone());
                constructors.push(cdecl);
            }
            if lower.unanswered || lower.waiting.iter().any(|n| !params.contains(n)) {
                waiting.push((decl.range(), name.clone()));
            }
            typing.ir_type_decls.push(TypeDecl {
                name,
                params,
                error,
                constructors,
                alias,
                foreign_forms,
            });
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn build_ctor_decl(
        &self,
        lower: &mut IrTypeLower<'_, '_>,
        type_name: &str,
        decl_params: &[String],
        decl_kinds: &[&Kind],
        ctor_name: &str,
        rep: Rep,
        record: Option<Vec<String>>,
        #[cfg(not(target_arch = "wasm32"))] record_written_order: Option<Vec<String>>,
    ) -> Option<ConstructorDecl> {
        let entity = self.env.entity(Namespace::Constructor, ctor_name);
        let scheme = self.env.value(&entity)?;
        let (vars, raw_constraints, body) = peel_scheme(scheme);
        let hidden = lower.hidden_names(built(body));
        let mut type_params = lower.scheme_params(&vars, body);
        type_params.extend(hidden.iter().cloned());
        let constraints = lower.lower_constraints(&raw_constraints);
        let raw_fields = fun_params(body);
        let fields: Vec<TypeRef> = raw_fields
            .iter()
            .map(|f| lower.lower(f))
            .collect::<Option<_>>()?;
        let (res_head, res_args) = built(body).spine();
        let ir_res_args: Option<Vec<TypeRef>> = if matches!(
            res_head,
            Type::Con { module, name } if *module == self.env.module && name == type_name
        ) {
            let written: Option<Vec<TypeRef>> = (res_args.iter().enumerate())
                .filter(|(i, _)| decl_kinds.get(*i).is_none_or(|k| is_layout_kind(k)))
                .map(|(_, a)| lower.lower(a))
                .collect();
            written.map(|mut args| {
                args.extend(hidden.iter().map(|h| lower.interner.var(h)));
                args
            })
        } else {
            None
        };
        let is_plain = ir_res_args.as_ref().is_some_and(|args| {
            args.len() == decl_params.len()
                && type_params == decl_params
                && args
                    .iter()
                    .zip(decl_params)
                    .all(|(a, p)| matches!(&**a, IrType::Var(v) if v == p))
        });
        let result_args = if is_plain { None } else { ir_res_args.clone() };
        let mut free_in_res = BTreeSet::new();
        if let Some(args) = &ir_res_args {
            for a in args {
                collect_free_vars(a, &mut free_in_res);
            }
        }
        let existentials: Vec<String> = type_params
            .iter()
            .filter(|v| !free_in_res.contains(v.as_str()))
            .cloned()
            .collect();
        Some(ConstructorDecl {
            name: ctor_name.to_owned(),
            rep,
            type_params,
            existentials,
            constraints,
            fields,
            record,
            #[cfg(not(target_arch = "wasm32"))]
            record_written_order,
            result_args,
        })
    }
}
