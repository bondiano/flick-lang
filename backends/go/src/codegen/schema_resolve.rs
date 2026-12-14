//! Compile-time resolution of closed `Schema` / `Codec.json` IR expressions
//! into typed [`SchemaPlan`] trees.

use std::collections::HashSet;

use flick_ir::{Constructor, Expr, ExprKind, IrType, ItemKind, Lang, Lit};

use super::Gen;
use super::adt::AdtSlot;
use super::arith::Native;
use super::go_type::{GoType, OptPayload, OptRepr, unfold_head};
use super::once::canonical_key_cmp;
use super::schema_plan::{AdtPlanVariant, SchemaJsonOps, SchemaPlan};

const MAX_PLAN_DEPTH: usize = 16;
const MAX_BITMASK_FIELDS: usize = 64;

#[derive(Clone)]
enum ExpectedGo {
    Any,
    Exact(Option<GoType>),
}

impl ExpectedGo {
    fn matches(&self, got: Option<&GoType>) -> bool {
        match self {
            Self::Any => true,
            Self::Exact(want) => want.as_ref() == got,
        }
    }
}

fn opt_payload_go_type(p: &OptPayload) -> Option<GoType> {
    match p {
        OptPayload::Int => Some(GoType::Scalar(Native::Int)),
        OptPayload::Float => Some(GoType::Scalar(Native::Float)),
        OptPayload::String => Some(GoType::Scalar(Native::String)),
        OptPayload::BigInt => Some(GoType::Scalar(Native::BigInt)),
        OptPayload::Ordering => Some(GoType::Ordering),
        OptPayload::Value => None,
        OptPayload::Adt(a) => Some(GoType::Adt((**a).clone())),
        OptPayload::Record(r) => Some(GoType::Record((**r).clone())),
        OptPayload::Tuple(t) => Some(GoType::Tuple((**t).clone())),
        OptPayload::List(elem) => Some(GoType::List(elem.clone())),
        OptPayload::Nested(inner) => Some(GoType::Opt((**inner).clone())),
    }
}

pub(super) fn strip_trivial_block(mut e: &Expr) -> &Expr {
    while let ExprKind::Block(stmts, res) = &e.kind {
        if stmts.is_empty() {
            e = res;
        } else {
            break;
        }
    }
    e
}

fn extract_ctor(e: &Expr) -> Option<&Constructor> {
    let e = strip_trivial_block(e);
    match &e.kind {
        ExprKind::Con(c) => Some(c),
        ExprKind::Lambda { body, .. } => {
            let body = strip_trivial_block(body);
            let (head, _) = body.spine();
            match &head.kind {
                ExprKind::Con(c) => Some(c),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn global_call(e: &Expr) -> Option<(&str, &str, Vec<&Expr>)> {
    let e = strip_trivial_block(e);
    let (head, args) = e.spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    Some((
        module.as_str(),
        name.as_str(),
        args.into_iter().map(|(a, _)| a).collect(),
    ))
}

impl<'a> Gen<'a> {
    /// Registers `plan` with requested `ops` so `schema_json.go` emits them.
    pub(super) fn register_schema_json(&mut self, plan: &SchemaPlan, ops: SchemaJsonOps) {
        plan.visit_go_types(&mut |gt| self.register_go_type(gt));
        self.schema_json_plans
            .entry(plan.clone())
            .or_default()
            .merge(ops);
    }

    fn find_value_body(&self, module: &str, name: &str) -> Option<&'a Expr> {
        let m = self
            .input
            .own
            .iter()
            .chain(self.input.builtins.iter())
            .copied()
            .find(|m| m.name == module)?;
        for item in &m.items {
            if let ItemKind::Value {
                name: n,
                dicts,
                body,
                ..
            } = &item.kind
                && n == name
                && dicts.is_empty()
            {
                return Some(body);
            }
        }
        None
    }

    fn unwrap_schema_arg_ty(&self, ty: Option<&IrType>) -> Option<IrType> {
        let decls = self.decls?;
        let unfolded = unfold_head(decls, ty?).ok()?;
        let IrType::Named { module, name, args } = &*unfolded else {
            return None;
        };
        if self.input.lang.is(Lang::Schema, module, name) && args.len() == 1 {
            Some((*args[0]).clone())
        } else {
            None
        }
    }

    /// Resolves a static JSON `Codec` / `PureCodec` expression (`Codec.json s`,
    /// `Codec.general c`, `Codec.list c`, or a local/global binding to one).
    pub(super) fn resolve_codec_plan(&self, e: &Expr) -> Option<SchemaPlan> {
        let mut visiting = HashSet::new();
        self.resolve_codec_rec(e, 0, &mut visiting)
    }

    fn resolve_codec_rec(
        &self,
        e: &Expr,
        depth: usize,
        visiting: &mut HashSet<(String, String)>,
    ) -> Option<SchemaPlan> {
        if depth > MAX_PLAN_DEPTH {
            return None;
        }
        let e = strip_trivial_block(e);
        match &e.kind {
            ExprKind::Local(name) => self.local_codecs.get(name).cloned(),
            ExprKind::Global { module, name, .. } => {
                if module == "Codec" && name == "bool" {
                    return Some(SchemaPlan::Bool);
                }
                if module == "BigDecimal" && name == "json" {
                    return Some(SchemaPlan::Decimal);
                }
                if module == "BigInt" && name == "json" {
                    return Some(SchemaPlan::BigInt);
                }
                let key = (module.clone(), name.clone());
                if !visiting.insert(key.clone()) {
                    return None;
                }
                let body = self.find_value_body(module, name);
                let out = body.and_then(|b| self.resolve_codec_rec(b, depth + 1, visiting));
                visiting.remove(&key);
                out
            }
            ExprKind::App { .. } => {
                let (module, name, args) = global_call(e)?;
                match (module, name, args.as_slice()) {
                    ("Codec", "json", [schema_e]) => {
                        self.resolve_schema_rec(schema_e, &ExpectedGo::Any, depth + 1, visiting)
                    }
                    ("Codec", "general", [inner]) => {
                        self.resolve_codec_rec(inner, depth + 1, visiting)
                    }
                    ("Codec", "list", [inner]) => {
                        let item = self.resolve_codec_rec(inner, depth + 1, visiting)?;
                        Some(SchemaPlan::List(Box::new(item)))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Resolves a static `Schema` expression into a [`SchemaPlan`].
    pub(super) fn resolve_schema_plan(&self, e: &Expr) -> Option<SchemaPlan> {
        let mut visiting = HashSet::new();
        self.resolve_schema_rec(e, &ExpectedGo::Any, 0, &mut visiting)
    }

    fn resolve_schema_rec(
        &self,
        e: &Expr,
        expected: &ExpectedGo,
        depth: usize,
        visiting: &mut HashSet<(String, String)>,
    ) -> Option<SchemaPlan> {
        if depth > MAX_PLAN_DEPTH {
            return None;
        }
        let e = strip_trivial_block(e);
        let plan = match &e.kind {
            ExprKind::Local(name) => self.local_schemas.get(name).cloned()?,
            ExprKind::Global { module, name, .. } => {
                if module == "Schema" {
                    match name.as_str() {
                        "number" => SchemaPlan::Number,
                        "float32" => SchemaPlan::Float32,
                        "int" => SchemaPlan::Int,
                        "int8" => SchemaPlan::Int8,
                        "int16" => SchemaPlan::Int16,
                        "int64" => SchemaPlan::Int64,
                        "uint8" => SchemaPlan::UInt8,
                        "uint16" => SchemaPlan::UInt16,
                        "uint32" => SchemaPlan::UInt32,
                        "uint64" => SchemaPlan::UInt64,
                        "string" => SchemaPlan::String,
                        "bool" => SchemaPlan::Bool,
                        "bigint" => SchemaPlan::BigInt,
                        "decimal" => SchemaPlan::Decimal,
                        "unit" => SchemaPlan::Unit,
                        _ => return None,
                    }
                } else {
                    let key = (module.clone(), name.clone());
                    if !visiting.insert(key.clone()) {
                        return None;
                    }
                    let body = self.find_value_body(module, name);
                    let res = body
                        .and_then(|b| self.resolve_schema_rec(b, expected, depth + 1, visiting));
                    visiting.remove(&key);
                    return res;
                }
            }
            ExprKind::App { .. } => {
                let (module, name, args) = global_call(e)?;
                if module != "Schema" {
                    return None;
                }
                match (name, args.as_slice()) {
                    ("suspend", [_, thunk]) => {
                        let ExprKind::Lambda { body, .. } = &strip_trivial_block(thunk).kind else {
                            return None;
                        };
                        return self.resolve_schema_rec(body, expected, depth + 1, visiting);
                    }
                    ("unsafe_unboxed", [inner]) => {
                        return self.resolve_schema_rec(inner, expected, depth + 1, visiting);
                    }
                    ("list", [inner]) => {
                        let elem_expected = match expected {
                            ExpectedGo::Any => ExpectedGo::Any,
                            ExpectedGo::Exact(Some(GoType::List(elem))) => {
                                ExpectedGo::Exact(Some((**elem).clone()))
                            }
                            ExpectedGo::Exact(None) => ExpectedGo::Exact(None),
                            ExpectedGo::Exact(Some(_)) => return None,
                        };
                        let item =
                            self.resolve_schema_rec(inner, &elem_expected, depth + 1, visiting)?;
                        SchemaPlan::List(Box::new(item))
                    }
                    ("option", [inner]) => {
                        self.resolve_option_plan(e, inner, expected, depth, visiting)?
                    }
                    ("result", [err_e, ok_e]) => {
                        self.resolve_result_plan(e, err_e, ok_e, expected, depth, visiting)?
                    }
                    ("unsafe_record", [fields_e]) => {
                        self.resolve_record_plan(e, fields_e, expected, depth, visiting)?
                    }
                    ("unsafe_tuple", [items_e]) => {
                        self.resolve_tuple_plan(e, items_e, expected, depth, visiting)?
                    }
                    ("unsafe_adt", [_, cases_e]) => {
                        self.resolve_adt_plan(e, cases_e, expected, depth, visiting)?
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        if !expected.matches(plan.go_type().as_ref()) {
            return None;
        }
        Some(plan)
    }

    fn resolve_option_plan(
        &self,
        e: &Expr,
        inner: &Expr,
        expected: &ExpectedGo,
        depth: usize,
        visiting: &mut HashSet<(String, String)>,
    ) -> Option<SchemaPlan> {
        let repr = match expected {
            ExpectedGo::Exact(Some(GoType::Opt(r))) => Some(r.clone()),
            ExpectedGo::Exact(None) => None,
            ExpectedGo::Exact(Some(_)) => return None,
            ExpectedGo::Any => self
                .unwrap_schema_arg_ty(e.ty.as_deref())
                .and_then(|ty| self.opt_repr_of(Some(&ty))),
        };
        let inner_expected = match &repr {
            None | Some(OptRepr::RefSentinel) => ExpectedGo::Any,
            Some(OptRepr::BoolSentinel) => ExpectedGo::Exact(Some(GoType::Scalar(Native::Bool))),
            Some(OptRepr::Flag(p)) => ExpectedGo::Exact(opt_payload_go_type(p)),
        };
        let inner_plan = self.resolve_schema_rec(inner, &inner_expected, depth + 1, visiting)?;
        if matches!(repr, Some(OptRepr::BoolSentinel)) && !matches!(inner_plan, SchemaPlan::Bool) {
            return None;
        }
        Some(SchemaPlan::Option {
            inner: Box::new(inner_plan),
            repr,
        })
    }

    fn resolve_result_plan(
        &self,
        e: &Expr,
        err_e: &Expr,
        ok_e: &Expr,
        expected: &ExpectedGo,
        depth: usize,
        visiting: &mut HashSet<(String, String)>,
    ) -> Option<SchemaPlan> {
        let shape = match expected {
            ExpectedGo::Exact(Some(GoType::Adt(s))) if s.is_result => Some(s.clone()),
            ExpectedGo::Exact(None) => None,
            ExpectedGo::Exact(Some(_)) => return None,
            ExpectedGo::Any => self
                .unwrap_schema_arg_ty(e.ty.as_deref())
                .and_then(|ty| self.adt_shape_of(Some(&ty)))
                .filter(|s| s.is_result),
        };
        let (err_exp, ok_exp) = if let Some(ref s) = shape {
            let err_v = s.variants.iter().find(|v| v.name == "Err")?;
            let ok_v = s.variants.iter().find(|v| v.name == "Ok")?;
            let err_slot = err_v.fields.first()?;
            let ok_slot = ok_v.fields.first()?;
            (
                ExpectedGo::Exact(err_slot.slot.to_go_type()),
                ExpectedGo::Exact(ok_slot.slot.to_go_type()),
            )
        } else {
            (ExpectedGo::Any, ExpectedGo::Any)
        };
        let err_plan = self.resolve_schema_rec(err_e, &err_exp, depth + 1, visiting)?;
        let ok_plan = self.resolve_schema_rec(ok_e, &ok_exp, depth + 1, visiting)?;
        Some(SchemaPlan::Result {
            shape,
            err: Box::new(err_plan),
            ok: Box::new(ok_plan),
        })
    }

    fn resolve_record_plan(
        &self,
        e: &Expr,
        fields_e: &Expr,
        expected: &ExpectedGo,
        depth: usize,
        visiting: &mut HashSet<(String, String)>,
    ) -> Option<SchemaPlan> {
        let ExprKind::List(items) = &strip_trivial_block(fields_e).kind else {
            return None;
        };
        if items.len() > MAX_BITMASK_FIELDS {
            return None;
        }
        let shape = match expected {
            ExpectedGo::Exact(Some(GoType::Record(s))) => s.clone(),
            ExpectedGo::Any => self
                .unwrap_schema_arg_ty(e.ty.as_deref())
                .and_then(|ty| self.record_shape_of(Some(&ty)))?,
            ExpectedGo::Exact(_) => return None,
        };
        if shape.fields.len() != items.len() {
            return None;
        }
        let mut parsed: Vec<(String, &Expr)> = Vec::with_capacity(items.len());
        for item in items {
            let (m, n, args) = global_call(item)?;
            if m != "Schema" || n != "field" || args.len() != 2 {
                return None;
            }
            let ExprKind::Lit(Lit::String(label)) = &strip_trivial_block(args[0]).kind else {
                return None;
            };
            parsed.push((label.clone(), args[1]));
        }
        parsed.sort_by(|a, b| canonical_key_cmp(&a.0, &b.0));
        let mut fields = Vec::with_capacity(parsed.len());
        for ((label, field_e), (shape_label, slot)) in parsed.into_iter().zip(shape.fields.iter()) {
            if label != *shape_label {
                return None;
            }
            let f_exp = ExpectedGo::Exact(slot.to_go_type());
            let f_plan = self.resolve_schema_rec(field_e, &f_exp, depth + 1, visiting)?;
            fields.push((label, f_plan));
        }
        Some(SchemaPlan::Record { shape, fields })
    }

    fn resolve_tuple_plan(
        &self,
        e: &Expr,
        items_e: &Expr,
        expected: &ExpectedGo,
        depth: usize,
        visiting: &mut HashSet<(String, String)>,
    ) -> Option<SchemaPlan> {
        let ExprKind::List(items) = &strip_trivial_block(items_e).kind else {
            return None;
        };
        let shape = match expected {
            ExpectedGo::Exact(Some(GoType::Tuple(s))) => Some(s.clone()),
            ExpectedGo::Exact(None) => None,
            ExpectedGo::Exact(Some(_)) => return None,
            ExpectedGo::Any => self
                .unwrap_schema_arg_ty(e.ty.as_deref())
                .and_then(|ty| self.tuple_shape_of(Some(&ty))),
        };
        if let Some(ref s) = shape
            && s.fields.len() != items.len()
        {
            return None;
        }
        let mut out = Vec::with_capacity(items.len());
        for (i, item) in items.iter().enumerate() {
            let (m, n, args) = global_call(item)?;
            if m != "Schema" || n != "item" || args.len() != 1 {
                return None;
            }
            let exp = match &shape {
                Some(s) => ExpectedGo::Exact(Some(s.fields[i].to_go_type())),
                None => ExpectedGo::Any,
            };
            out.push(self.resolve_schema_rec(args[0], &exp, depth + 1, visiting)?);
        }
        Some(SchemaPlan::Tuple { shape, items: out })
    }

    fn resolve_adt_plan(
        &self,
        e: &Expr,
        cases_e: &Expr,
        expected: &ExpectedGo,
        depth: usize,
        visiting: &mut HashSet<(String, String)>,
    ) -> Option<SchemaPlan> {
        let ExprKind::List(cases) = &strip_trivial_block(cases_e).kind else {
            return None;
        };
        let shape = match expected {
            ExpectedGo::Exact(Some(GoType::Adt(s))) if !s.is_result && !s.is_pointer() => s.clone(),
            ExpectedGo::Any => self
                .unwrap_schema_arg_ty(e.ty.as_deref())
                .and_then(|ty| self.adt_shape_of(Some(&ty)))
                .filter(|s| !s.is_result && !s.is_pointer())?,
            ExpectedGo::Exact(_) => return None,
        };
        if cases.len() != shape.variants.len() {
            return None;
        }
        let mut ordered: Vec<Option<AdtPlanVariant>> = vec![None; shape.variants.len()];
        for case in cases {
            let (m, n, args) = global_call(case)?;
            if m != "Schema" || n != "unsafe_case" || args.len() != 2 {
                return None;
            }
            let ctor = extract_ctor(args[0])?;
            let vi = shape.variant_index(ctor)?;
            if ordered[vi].is_some() {
                return None;
            }
            let ExprKind::List(items) = &strip_trivial_block(args[1]).kind else {
                return None;
            };
            let v_shape = &shape.variants[vi];
            if items.len() != v_shape.fields.len() || items.len() > MAX_BITMASK_FIELDS {
                return None;
            }
            let mut fields = Vec::with_capacity(items.len());
            for (item, af) in items.iter().zip(v_shape.fields.iter()) {
                let (im, iname, iargs) = global_call(item)?;
                if im != "Schema" || iname != "item" || iargs.len() != 1 {
                    return None;
                }
                let exp = match &af.slot {
                    AdtSlot::Unit => ExpectedGo::Exact(None),
                    slot => ExpectedGo::Exact(slot.to_go_type()),
                };
                let fp = self.resolve_schema_rec(iargs[0], &exp, depth + 1, visiting)?;
                if matches!(af.slot, AdtSlot::Unit) && !matches!(fp, SchemaPlan::Unit) {
                    return None;
                }
                fields.push(fp);
            }
            ordered[vi] = Some(AdtPlanVariant {
                name: v_shape.name.clone(),
                fields,
            });
        }
        let variants: Option<Vec<AdtPlanVariant>> = ordered.into_iter().collect();
        Some(SchemaPlan::Adt {
            shape,
            variants: variants?,
        })
    }
}
