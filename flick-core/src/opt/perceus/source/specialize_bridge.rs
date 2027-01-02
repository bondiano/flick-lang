//! Materializes a `#743` [`SpecializedProgram`] back into monomorphized
//! [`flick_ir::Module`] items so Perceus source lowering (#744) sees concrete
//! instantiated types in specialized bodies while keeping original signatures
//! on fallback definitions.

mod parts;

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};

use flick_backend_support::specialize::{
    DefMode, SpecDict, SpecExpr, SpecExprKind, SpecializedDef, SpecializedProgram,
    StreamSymbolIndex, SymbolId,
};
use flick_ir::{
    Exports, Expr, ExprKind, Initialization, Item, ItemKind, Module, NoAlloc, RecordField, Span,
    StorageExpr, TypeRef,
};

use super::definitions::FEW;
use crate::parallel::parallel;
use parts::{
    binder_reps_to_types, spec_arm_to_ir, spec_dict_to_ir, spec_handler_to_ir, spec_param_to_ir,
    spec_pat_to_ir, spec_stmt_to_ir,
};

pub(super) struct SymbolMap {
    defs: BTreeMap<SymbolId, (String, String)>,
    instances: BTreeMap<SymbolId, (String, String)>,
}

impl SymbolMap {
    fn from_specialized(specialized: &SpecializedProgram) -> Self {
        let mut defs = BTreeMap::new();
        for (sym, def) in &specialized.definitions {
            let target = match def.mode {
                DefMode::Fallback(_) => def.source.clone(),
                DefMode::Specialized => {
                    let prefix = format!("{}.", def.source.0);
                    let item_name = sym.0.strip_prefix(&prefix).unwrap_or(&sym.0).to_owned();
                    (def.source.0.clone(), item_name)
                }
            };
            defs.insert(sym.clone(), target);
        }
        let mut instances = BTreeMap::new();
        for (sym, inst) in &specialized.instances {
            instances.insert(sym.clone(), (inst.module.clone(), inst.name.clone()));
        }
        Self { defs, instances }
    }

    pub(super) fn resolve_def(&self, sym: &SymbolId) -> (String, String) {
        if let Some(pair) = self.defs.get(sym) {
            return pair.clone();
        }
        match sym.0.rsplit_once('.') {
            Some((m, n)) => (m.to_owned(), n.to_owned()),
            None => (String::new(), sym.0.clone()),
        }
    }

    pub(super) fn resolve_instance(
        &self,
        sym: &SymbolId,
        fallback_mod: &str,
        fallback_name: &str,
    ) -> (String, String) {
        self.instances
            .get(sym)
            .cloned()
            .unwrap_or_else(|| (fallback_mod.to_owned(), fallback_name.to_owned()))
    }
}

/// `modules` with the specialized definitions in them: each takes the place of
/// the one of its name, or follows the others. A module without any is borrowed.
pub(super) fn materialize_specialized_modules<'a>(
    modules: &[&'a Module],
    specialized: &SpecializedProgram,
) -> Vec<Cow<'a, Module>> {
    let sym_map = SymbolMap::from_specialized(specialized);
    let definitions: Vec<_> = (specialized.definitions.iter())
        .filter(|(_, def)| matches!(def.mode, DefMode::Specialized))
        .collect();
    let all: Vec<usize> = (0..definitions.len()).collect();
    let translate = |i: usize| {
        let (sym, def) = definitions[i];
        Copied::new(def, sym_map.resolve_def(sym), &sym_map)
    };
    let copies: Vec<Copied> = if all.len() < FEW {
        all.into_iter().map(translate).collect()
    } else {
        parallel(&all, translate)
    };

    let mut out: Vec<Cow<'a, Module>> = modules.iter().map(|m| Cow::Borrowed(*m)).collect();
    let mut of_module: Vec<Vec<Copied>> = modules.iter().map(|_| Vec::new()).collect();
    let mut places: HashMap<String, usize> = (modules.iter().enumerate())
        .map(|(i, m)| (m.name.clone(), i))
        .collect();
    for copy in copies {
        let at = *places.entry(copy.module.clone()).or_insert_with(|| {
            out.push(Cow::Owned(empty_module(copy.module.clone())));
            of_module.push(Vec::new());
            of_module.len() - 1
        });
        of_module[at].push(copy);
    }
    for (module, copies) in out.iter_mut().zip(of_module) {
        if !copies.is_empty() {
            *module = Cow::Owned(with_copies(module, copies));
        }
    }
    out
}

/// A specialized definition as an item of its module.
struct Copied {
    module: String,
    name: String,
    /// The function of the source it is a copy of.
    source: String,
    item: Item,
}

/// `def` as the item `name` of its module, where `symbols` are what it names.
pub(super) fn item_of(def: &SpecializedDef, name: &str, symbols: StreamSymbolIndex) -> Item {
    let StreamSymbolIndex {
        defs, instances, ..
    } = symbols;
    let names = (def.source.0.clone(), name.to_owned());
    Copied::new(def, names, &SymbolMap { defs, instances }).item
}

impl Copied {
    fn new(def: &SpecializedDef, (module, name): (String, String), sym_map: &SymbolMap) -> Self {
        let item = Item {
            span: def.span,
            kind: ItemKind::Value {
                name: name.clone(),
                type_params: Vec::new(),
                dicts: def.runtime_dicts.clone(),
                dict_constraints: Vec::new(),
                ty: def.ty.clone(),
                inline: def.inline,
                optimize: def.optimize,
                body: spec_expr_to_ir(&def.body, sym_map),
            },
        };
        Self {
            module,
            name,
            source: def.source.1.clone(),
            item,
        }
    }
}

fn empty_module(name: String) -> Module {
    Module {
        builtin: false,
        name,
        items: Vec::new(),
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
    }
}

/// `module` with `copies`, without a clone of what they replace.
fn with_copies(module: &Module, copies: Vec<Copied>) -> Module {
    let mut exports = module.exports.clone();
    // each copy of a marked function is marked
    for copy in &copies {
        let marks: Vec<_> = (exports.no_alloc.iter())
            .filter(|mark| mark.item == copy.source && mark.item != copy.name)
            .map(|mark| NoAlloc {
                item: copy.name.clone(),
                span: mark.span,
            })
            .collect();
        exports.no_alloc.extend(marks);
    }
    let (names, copies): (Vec<_>, Vec<_>) =
        (copies.into_iter().map(|copy| (copy.name, Some(copy.item)))).unzip();
    let mut copies: Vec<Option<Item>> = copies;
    let places: HashMap<&str, usize> = (names.iter().enumerate())
        .map(|(i, name)| (name.as_str(), i))
        .collect();
    let mut items = Vec::with_capacity(module.items.len() + copies.len());
    for item in &module.items {
        let copy = match &item.kind {
            ItemKind::Value { name, .. } => {
                (places.get(name.as_str())).and_then(|&i| copies[i].take())
            }
            _ => None,
        };
        items.push(copy.unwrap_or_else(|| item.clone()));
    }
    items.extend(copies.into_iter().flatten());
    Module {
        name: module.name.clone(),
        items,
        types: module.types.clone(),
        preambles: module.preambles.clone(),
        labels: module.labels.clone(),
        initialization: module.initialization.clone(),
        records: module.records.clone(),
        package: module.package.clone(),
        exports,
        builtin: module.builtin,
    }
}

fn wrap_dicts(
    base: Expr,
    dicts: &[SpecDict],
    sym_map: &SymbolMap,
    span: Span,
    ty: Option<TypeRef>,
) -> Expr {
    if dicts.is_empty() {
        return base;
    }
    let ir_dicts = dicts.iter().map(|d| spec_dict_to_ir(d, sym_map)).collect();
    Expr {
        kind: ExprKind::Dicts(Box::new(base), ir_dicts),
        span,
        ty,
    }
}

#[allow(clippy::too_many_lines)]
pub(super) fn spec_expr_to_ir(expr: &SpecExpr, sym_map: &SymbolMap) -> Expr {
    let span = expr.span;
    let ty = expr.ty.clone();
    let kind = match &expr.kind {
        SpecExprKind::Box {
            expr: inner,
            from_ty,
        } => {
            let mut e = spec_expr_to_ir(inner, sym_map);
            if e.ty.is_none() {
                e.ty = from_ty.clone().or(ty);
            }
            return e;
        }
        SpecExprKind::Unbox { expr: inner, to_ty } => {
            let mut e = spec_expr_to_ir(inner, sym_map);
            e.ty = Some(to_ty.clone());
            return e;
        }
        SpecExprKind::CallDirect { target, dicts }
        | SpecExprKind::CallFallback { target, dicts } => {
            let (module, name) = sym_map.resolve_def(target);
            let base = Expr {
                kind: ExprKind::Global {
                    module,
                    name,
                    type_args: Vec::new(),
                },
                span,
                ty: ty.clone(),
            };
            return wrap_dicts(base, dicts, sym_map, span, ty);
        }
        SpecExprKind::CallForeign {
            module,
            name,
            dicts,
            ..
        } => {
            let base = Expr {
                kind: ExprKind::Global {
                    module: module.clone(),
                    name: name.clone(),
                    type_args: Vec::new(),
                },
                span,
                ty: ty.clone(),
            };
            return wrap_dicts(base, dicts, sym_map, span, ty);
        }
        SpecExprKind::MethodCall { dict, name } => ExprKind::Method {
            dict: spec_dict_to_ir(dict, sym_map),
            name: name.clone(),
            type_args: Vec::new(),
        },
        SpecExprKind::FieldOffset {
            record,
            label,
            index,
            ..
        } => ExprKind::Field(
            Box::new(spec_expr_to_ir(record, sym_map)),
            RecordField {
                label: label.clone(),
                slot: Some(*index),
            },
        ),
        SpecExprKind::FieldByLabel { record, label } => ExprKind::Field(
            Box::new(spec_expr_to_ir(record, sym_map)),
            label.clone().into(),
        ),
        SpecExprKind::UpdateOffset { record, fields } => ExprKind::Update(
            Box::new(spec_expr_to_ir(record, sym_map)),
            fields
                .iter()
                .map(|(l, _, _, v)| (l.clone(), spec_expr_to_ir(v, sym_map)))
                .collect(),
        ),
        SpecExprKind::UpdateByLabel { record, fields } => ExprKind::Update(
            Box::new(spec_expr_to_ir(record, sym_map)),
            fields
                .iter()
                .map(|(l, v)| (l.clone(), spec_expr_to_ir(v, sym_map)))
                .collect(),
        ),
        SpecExprKind::RecordOverlay(left, right) => ExprKind::RecordOverlay(
            Box::new(spec_expr_to_ir(left, sym_map)),
            Box::new(spec_expr_to_ir(right, sym_map)),
        ),
        SpecExprKind::Construct { ctor, dicts, .. } => {
            let base = Expr {
                kind: ExprKind::Con(ctor.clone()),
                span,
                ty: ty.clone(),
            };
            return wrap_dicts(base, dicts, sym_map, span, ty);
        }
        SpecExprKind::Lit(lit) => ExprKind::Lit(lit.clone()),
        SpecExprKind::Local(name) => ExprKind::Local(name.clone()),
        SpecExprKind::Var(name) => ExprKind::Var(name.clone()),
        SpecExprKind::Perform {
            effect,
            op,
            stages,
            dicts,
        } => {
            let base = Expr {
                kind: ExprKind::Perform {
                    effect: effect.clone(),
                    op: op.clone(),
                    stages: stages.clone(),
                },
                span,
                ty: ty.clone(),
            };
            return wrap_dicts(base, dicts, sym_map, span, ty);
        }
        SpecExprKind::ServiceTag(s) => ExprKind::ServiceTag(s.clone()),
        SpecExprKind::Label(l) => ExprKind::Label(l.clone()),
        SpecExprKind::Generate {
            body,
            strict,
            sync,
            limit,
        } => ExprKind::Generate {
            body: Box::new(spec_expr_to_ir(body, sym_map)),
            strict: *strict,
            sync: *sync,
            limit: limit
                .as_ref()
                .map(|l| Box::new(spec_expr_to_ir(l, sym_map))),
        },
        SpecExprKind::Each {
            stop,
            pat,
            binder_types,
            source,
            body,
        } => ExprKind::Each {
            stop: stop.as_ref().map(|s| Box::new(spec_expr_to_ir(s, sym_map))),
            pat: spec_pat_to_ir(pat),
            binder_types: binder_reps_to_types(binder_types),
            source: Box::new(spec_expr_to_ir(source, sym_map)),
            body: Box::new(spec_expr_to_ir(body, sym_map)),
        },
        SpecExprKind::Yield(inner) => ExprKind::Yield(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Loop { condition, body } => ExprKind::Loop {
            condition: Box::new(spec_expr_to_ir(condition, sym_map)),
            body: Box::new(spec_expr_to_ir(body, sym_map)),
        },
        SpecExprKind::ControlLoop {
            id,
            condition,
            body,
            iterable,
        } => ExprKind::ControlLoop {
            id: id.clone(),
            condition: condition
                .as_ref()
                .map(|c| Box::new(spec_expr_to_ir(c, sym_map))),
            body: Box::new(spec_expr_to_ir(body, sym_map)),
            iterable: *iterable,
        },
        SpecExprKind::LoopExit { id, value } => ExprKind::LoopExit {
            id: id.clone(),
            value: value
                .as_ref()
                .map(|v| Box::new(spec_expr_to_ir(v, sym_map))),
        },
        SpecExprKind::Dicts(inner, dicts) => ExprKind::Dicts(
            Box::new(spec_expr_to_ir(inner, sym_map)),
            dicts.iter().map(|d| spec_dict_to_ir(d, sym_map)).collect(),
        ),
        SpecExprKind::Abstract(names, inner) => {
            ExprKind::Abstract(names.clone(), Box::new(spec_expr_to_ir(inner, sym_map)))
        }
        SpecExprKind::App {
            func,
            arg,
            stage,
            arg_first,
        } => ExprKind::App {
            func: Box::new(spec_expr_to_ir(func, sym_map)),
            arg: Box::new(spec_expr_to_ir(arg, sym_map)),
            stage: *stage,
            arg_first: *arg_first,
        },
        SpecExprKind::Lambda { params, body } => ExprKind::Lambda {
            params: params.iter().map(spec_param_to_ir).collect(),
            body: Box::new(spec_expr_to_ir(body, sym_map)),
        },
        SpecExprKind::Block(stmts, tail) => ExprKind::Block(
            stmts.iter().map(|s| spec_stmt_to_ir(s, sym_map)).collect(),
            Box::new(spec_expr_to_ir(tail, sym_map)),
        ),
        SpecExprKind::If(c, t, e) => ExprKind::If(
            Box::new(spec_expr_to_ir(c, sym_map)),
            Box::new(spec_expr_to_ir(t, sym_map)),
            Box::new(spec_expr_to_ir(e, sym_map)),
        ),
        SpecExprKind::Match(scrut, arms) => ExprKind::Match(
            Box::new(spec_expr_to_ir(scrut, sym_map)),
            arms.iter().map(|a| spec_arm_to_ir(a, sym_map)).collect(),
        ),
        SpecExprKind::Tuple(items) => {
            ExprKind::Tuple(items.iter().map(|i| spec_expr_to_ir(i, sym_map)).collect())
        }
        SpecExprKind::List(items) => {
            ExprKind::List(items.iter().map(|i| spec_expr_to_ir(i, sym_map)).collect())
        }
        SpecExprKind::Record { fields, .. } => ExprKind::Record(
            fields
                .iter()
                .map(|(l, v)| (l.clone(), spec_expr_to_ir(v, sym_map)))
                .collect(),
        ),
        SpecExprKind::Dictionary(fields) => ExprKind::Dictionary(
            fields
                .iter()
                .map(|(l, v)| (l.clone(), spec_expr_to_ir(v, sym_map)))
                .collect(),
        ),
        SpecExprKind::Binary(op, l, r) => ExprKind::Binary(
            *op,
            Box::new(spec_expr_to_ir(l, sym_map)),
            Box::new(spec_expr_to_ir(r, sym_map)),
        ),
        SpecExprKind::Not(inner) => ExprKind::Not(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Unwrap(inner) => ExprKind::Unwrap(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Neg(num, inner) => {
            ExprKind::Neg(*num, Box::new(spec_expr_to_ir(inner, sym_map)))
        }
        SpecExprKind::Ignore(inner) => ExprKind::Ignore(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Await(inner) => ExprKind::Await(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Task(inner) => ExprKind::Task(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Within(owner, inner) => {
            ExprKind::Within(owner.clone(), Box::new(spec_expr_to_ir(inner, sym_map)))
        }
        SpecExprKind::Storage(op, args, evidence) => ExprKind::Storage(Box::new(StorageExpr {
            evidence: evidence.clone(),
            op: op.clone(),
            operands: args
                .iter()
                .map(|arg| spec_expr_to_ir(arg, sym_map))
                .collect(),
        })),
        SpecExprKind::ReadOwnerEvidence => ExprKind::ReadOwnerEvidence,
        SpecExprKind::WithOwnerEvidence(ev, inner) => ExprKind::WithOwnerEvidence(
            Box::new(spec_expr_to_ir(ev, sym_map)),
            Box::new(spec_expr_to_ir(inner, sym_map)),
        ),
        SpecExprKind::Handle(h) => ExprKind::Handle(Box::new(spec_handler_to_ir(h, sym_map))),
        SpecExprKind::Lift(inner, lift) => {
            ExprKind::Lift(Box::new(spec_expr_to_ir(inner, sym_map)), lift.clone())
        }
    };
    Expr { kind, span, ty }
}

#[cfg(test)]
mod tests {
    use super::*;
    use flick_ir::{FileId, TypeInterner};

    #[test]
    fn boxed_and_unboxed_projections_of_the_same_type_keep_their_own_selectors() {
        let mut types = TypeInterner::new();
        let int = types.named("Core", "Int", vec![]);
        let row = types.record(
            vec![("a".into(), int.clone()), ("x".into(), int.clone())],
            None,
        );
        let span = Span::new(FileId::new(0), 0, 0);
        let symbols = SymbolMap {
            defs: BTreeMap::new(),
            instances: BTreeMap::new(),
        };
        let local = SpecExprKind::Local("r".into());
        let indexed = SpecExprKind::FieldOffset {
            record: Box::new(SpecExpr::unboxed(local.clone(), span, Some(row.clone()))),
            label: "x".into(),
            index: 1,
            offset: 8,
            size: 8,
        };
        let named = SpecExprKind::FieldByLabel {
            record: Box::new(SpecExpr::boxed(local, span, Some(row))),
            label: "x".into(),
        };
        for (kind, expected_slot) in [(indexed, Some(1)), (named, None)] {
            let projection = SpecExpr::unboxed(kind, span, Some(int.clone()));
            let ExprKind::Field(_, field) = spec_expr_to_ir(&projection, &symbols).into_kind()
            else {
                panic!("expected a record projection");
            };
            assert_eq!(field.label, "x");
            assert_eq!(field.slot, expected_slot);
        }
    }
}
