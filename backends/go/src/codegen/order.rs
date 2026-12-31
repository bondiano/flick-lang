//! Whole-program shape collection and transitive shape closure for Go codegen.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::mem;

use flick_backend_support::reach::{self, Key};
use flick_ir::{ExprKind, ItemKind, Module, STRUCTURAL};
use serde::{Deserialize, Serialize};

use super::adt::{AdtOps, AdtShape};
use super::record::RecordShape;
use super::schema_plan::{SchemaJsonOps, SchemaPlan};
use super::shape::{Shape, alias_target, builds_settled, shape, shape_with_fun};
use super::tuple::TupleShape;
use super::{Gen, Input, direct, go_type, names, own};

/// Accumulated type-level Go struct shapes and erased constructor types across modules.
#[derive(Default, Serialize, Deserialize)]
pub(super) struct TypeShapes {
    pub(super) owned: own::Owned,
    pub(super) record_shapes: BTreeMap<RecordShape, AdtOps>,
    pub(super) adt_shapes: BTreeMap<AdtShape, AdtOps>,
    pub(super) tuple_shapes: BTreeMap<TupleShape, AdtOps>,
    pub(super) schema_json_plans: BTreeMap<SchemaPlan, SchemaJsonOps>,
}

impl TypeShapes {
    pub(super) fn absorb_gen(&mut self, g: &mut Gen<'_>) {
        self.owned.extend(mem::take(&mut g.owned));
        for (shape, ops) in mem::take(&mut g.record_shapes) {
            self.record_shapes.entry(shape).or_default().merge(ops);
        }
        for (shape, ops) in mem::take(&mut g.adt_shapes) {
            merge_adt_shape(&mut self.adt_shapes, &shape, ops);
        }
        for (shape, ops) in mem::take(&mut g.tuple_shapes) {
            self.tuple_shapes.entry(shape).or_default().merge(ops);
        }
        for (plan, ops) in mem::take(&mut g.schema_json_plans) {
            self.schema_json_plans.entry(plan).or_default().merge(ops);
        }
    }

    pub(super) fn merge(&mut self, other: Self) {
        self.owned.extend(other.owned);
        for (shape, ops) in other.record_shapes {
            self.record_shapes.entry(shape).or_default().merge(ops);
        }
        for (shape, ops) in other.adt_shapes {
            merge_adt_shape(&mut self.adt_shapes, &shape, ops);
        }
        for (shape, ops) in other.tuple_shapes {
            self.tuple_shapes.entry(shape).or_default().merge(ops);
        }
        for (plan, ops) in other.schema_json_plans {
            self.schema_json_plans.entry(plan).or_default().merge(ops);
        }
    }
}

pub(super) fn collect_shapes(
    input: &Input,
    modules: &[&Module],
    decls: &go_type::TypeDecls<'_>,
    reached: &HashSet<(usize, usize)>,
) -> HashMap<Key, Shape> {
    collect_shapes_with_fun(input, modules, decls, reached, false)
}

pub(super) fn collect_shapes_with_fun(
    input: &Input,
    modules: &[&Module],
    decls: &go_type::TypeDecls<'_>,
    reached: &HashSet<(usize, usize)>,
    specialized: bool,
) -> HashMap<Key, Shape> {
    let mut shapes = HashMap::new();
    let mut alias_edges: HashMap<Key, (Key, usize)> = HashMap::new();
    for &(m, i) in reached {
        let item = &modules[m].items[i];
        let mod_name = &modules[m].name;
        for name in reach::defined(item) {
            let held = shape_with_fun(input, decls, mod_name, &item.kind, specialized);
            shapes.insert((mod_name.clone(), name), held);
        }
        if let ItemKind::Value {
            name, dicts, body, ..
        } = &item.kind
            && let Some(edge) = alias_target(mod_name, name, dicts, body, input.test)
        {
            alias_edges.insert((mod_name.clone(), name.clone()), edge);
        }
        shapes.extend(direct::shapes(input, decls, mod_name, &item.kind));
    }
    resolve_function_aliases(&mut shapes, &alias_edges);
    shapes
}

/// Follows acyclic chains of top-level function aliases to a known
/// `Shape::Func` (with `params > 0` and matching dictionary count) so callers
/// emit direct typed Go calls without `flickrt.Apply` or `V_*` wrappers.
fn resolve_function_aliases(shapes: &mut HashMap<Key, Shape>, edges: &HashMap<Key, (Key, usize)>) {
    if edges.is_empty() {
        return;
    }
    let mut resolved = Vec::new();
    for (start, (first_next, dicts_len)) in edges {
        let mut visited = HashSet::new();
        visited.insert(start.clone());
        let mut cur = first_next.clone();
        loop {
            if !visited.insert(cur.clone()) {
                break;
            }
            if let Some(Shape::Func {
                dicts,
                params,
                effects,
                types,
                alias_of: None,
            }) = shapes.get(&cur)
                && *params > 0
                && *dicts == *dicts_len
            {
                resolved.push((
                    start.clone(),
                    Shape::Func {
                        dicts: *dicts,
                        params: *params,
                        effects: *effects,
                        types: types.clone(),
                        alias_of: Some(cur),
                    },
                ));
                break;
            }
            match edges.get(&cur) {
                Some((next, next_dicts)) if *next_dicts == *dicts_len => {
                    cur = next.clone();
                }
                _ => break,
            }
        }
    }
    for (key, shape) in resolved {
        shapes.insert(key, shape);
    }
}

/// Resolves an entry point key (`main`) through acyclic top-level function
/// aliases, returning the concrete target key and its `Shape`.
pub(super) fn resolve_entry_func(
    input: &Input,
    modules: &[&Module],
    decls: &go_type::TypeDecls<'_>,
    index: &HashMap<Key, (usize, usize)>,
    start: &Key,
) -> Option<(Key, Shape)> {
    let mut visited = HashSet::new();
    let mut cur = start.clone();
    loop {
        if !visited.insert(cur.clone()) {
            return None;
        }
        let &(m, i) = index.get(&cur)?;
        let item = &modules[m].items[i];
        let held = shape(input, decls, &modules[m].name, &item.kind);
        if matches!(held, Shape::Func { params, .. } if params > 0) {
            return Some((cur, held));
        }
        let ItemKind::Value {
            name, dicts, body, ..
        } = &item.kind
        else {
            return Some((cur, held));
        };
        let Some((next, 0)) = alias_target(&modules[m].name, name, dicts, body, input.test) else {
            return Some((cur, held));
        };
        cur = next;
    }
}

pub(super) fn has_initializer(module: &str, item: &ItemKind, shapes: &HashMap<Key, Shape>) -> bool {
    match item {
        ItemKind::Value { name, .. } => matches!(
            shapes.get(&(module.to_owned(), name.clone())),
            Some(Shape::Var(_))
        ),
        ItemKind::Instance { info, .. } => info.context.is_empty(),
        ItemKind::Destructure { .. } => true,
        ItemKind::Foreign(_) | ItemKind::Constructor(_) | ItemKind::Service { .. } => false,
    }
}

/// Whether a zero-context instance's dictionary variable and initializer can
/// be omitted when no live Go code references it: every written method is a
/// pure lambda (no computed-method side effects or package variable), any
/// derived class is supported without diagnostics, and every dictionary read
/// while building it builds quietly.
pub(super) fn is_prunable_instance(
    input: &Input,
    kind: &ItemKind,
    settled: &HashSet<Key>,
    shapes: &HashMap<Key, Shape>,
) -> bool {
    let ItemKind::Instance { info, methods } = kind else {
        return false;
    };
    if !info.context.is_empty() {
        return false;
    }
    if !methods
        .iter()
        .all(|(_, expr)| matches!(expr.kind, ExprKind::Lambda { .. }))
    {
        return false;
    }
    if methods.is_empty()
        && info.derived.is_some()
        && !STRUCTURAL
            .iter()
            .any(|&l| input.lang.is(l, &info.class.0, &info.class.1))
    {
        return false;
    }
    let supers = info.supers.iter().map(|(_, d)| d);
    let derived_fields = info.derived.iter().flat_map(|(fields, _)| fields);
    let defaults_extra = info.defaults.iter().flat_map(|(_, _, extra)| extra);
    supers
        .chain(derived_fields)
        .chain(defaults_extra)
        .all(|d| builds_settled(d, settled, shapes))
}

/// Transitively marks zero-context prunable instances referenced by other live
/// prunable instances' superclasses, derived field dictionaries, or defaults.
pub(super) fn close_live_instance_dicts(
    modules: &[&Module],
    prunable_by_key: &HashMap<Key, (usize, usize)>,
    live_dicts: &mut HashSet<Key>,
) {
    let mut worklist: Vec<Key> = live_dicts
        .iter()
        .filter(|k| prunable_by_key.contains_key(*k))
        .cloned()
        .collect();
    while let Some(key) = worklist.pop() {
        let Some(&(m, i)) = prunable_by_key.get(&key) else {
            continue;
        };
        let ItemKind::Instance { info, .. } = &modules[m].items[i].kind else {
            continue;
        };
        let supers = info.supers.iter().map(|(_, d)| d);
        let derived = info.derived.iter().flat_map(|(fields, _)| fields);
        let defaults = info.defaults.iter().flat_map(|(_, _, extra)| extra);
        for d in supers.chain(derived).chain(defaults) {
            d.each_global(&mut |is_instance, module, name| {
                if is_instance {
                    let dep = (module.to_owned(), name.to_owned());
                    if prunable_by_key.contains_key(&dep) && live_dicts.insert(dep.clone()) {
                        worklist.push(dep);
                    }
                }
            });
        }
    }
}

fn derived_flags(ops: AdtOps) -> AdtOps {
    let mut out = AdtOps::default();
    if ops.has(AdtOps::ORD) {
        out = out.with(AdtOps::ORD);
    }
    if ops.has(AdtOps::HASH) {
        out = out.with(AdtOps::HASH);
    }
    if ops.has(AdtOps::SHOW) {
        out = out.with(AdtOps::SHOW);
    }
    out
}

fn child_ops(parent: AdtOps, parent_needs_eq_with: bool, child_comparable: bool) -> AdtOps {
    let mut out = derived_flags(parent);
    if parent_needs_eq_with && !child_comparable {
        out = out.with(AdtOps::EQ_WITH);
    }
    out
}

pub(super) fn merge_adt_shape(
    map: &mut BTreeMap<AdtShape, AdtOps>,
    key: &AdtShape,
    ops: AdtOps,
) -> bool {
    if let Some((mut existing_key, existing_ops)) = map.remove_entry(key) {
        let mut merged_ops = existing_ops;
        let ops_changed = merged_ops.merge(ops);
        let mut key_changed = false;
        if existing_key.variants.is_empty() && !key.variants.is_empty() {
            existing_key.variants.clone_from(&key.variants);
            existing_key.slots.clone_from(&key.slots);
            key_changed = true;
        }
        if existing_key.group.is_none() && key.group.is_some() {
            existing_key.group.clone_from(&key.group);
            existing_key.group_index = key.group_index;
            key_changed = true;
        }
        map.insert(existing_key, merged_ops);
        ops_changed || key_changed
    } else {
        map.insert(key.clone(), ops);
        true
    }
}

fn merge_entry<K: Ord + Clone>(map: &mut BTreeMap<K, AdtOps>, key: &K, ops: AdtOps) -> bool {
    let mut inserted = false;
    let entry = map.entry(key.clone()).or_insert_with(|| {
        inserted = true;
        AdtOps::default()
    });
    inserted | entry.merge(ops)
}

/// Transitively closes reached closed ADTs, closed records, concrete tuples,
/// their derived op requirements, and `own_types.go` constructor declarations.
pub(super) fn close_shapes(ts: &mut TypeShapes, records: &own::Records, fields: &own::CtorFields) {
    loop {
        let mut changed = false;
        for (_, held) in ts.owned.values() {
            if let own::Held::Record(shape) = held {
                changed |= merge_entry(&mut ts.record_shapes, shape, AdtOps::default());
            }
        }
        changed |= close_schema_json_plans(ts);
        changed |= close_records(ts);
        changed |= close_tuples(ts);
        changed |= close_adts(ts, records, fields);
        if !changed {
            break;
        }
    }
}

fn close_schema_json_plans(ts: &mut TypeShapes) -> bool {
    let mut changed = false;
    let plans: Vec<SchemaPlan> = ts.schema_json_plans.keys().cloned().collect();
    for plan in plans {
        plan.visit_go_types(&mut |gt| {
            changed |= close_go_type(ts, gt, AdtOps::default(), false);
        });
    }
    changed
}

fn close_go_type(
    ts: &mut TypeShapes,
    gt: &go_type::GoType,
    parent: AdtOps,
    parent_needs_eq_with: bool,
) -> bool {
    use go_type::GoType;
    match gt {
        GoType::Record(rec) => merge_entry(&mut ts.record_shapes, rec, derived_flags(parent)),
        GoType::Adt(adt) => {
            let prop = child_ops(parent, parent_needs_eq_with, adt.is_go_comparable());
            merge_adt_shape(&mut ts.adt_shapes, adt, prop)
        }
        GoType::Tuple(tup) => {
            let prop = child_ops(parent, parent_needs_eq_with, tup.is_go_comparable());
            merge_entry(&mut ts.tuple_shapes, tup, prop)
        }
        GoType::Opt(opt) => {
            let mut changed = false;
            opt.visit_go_types(&mut |inner| {
                changed |= close_go_type(ts, inner, parent, parent_needs_eq_with);
            });
            changed
        }
        GoType::List(elem) => close_go_type(ts, elem, parent, parent_needs_eq_with),
        GoType::Scalar(_) | GoType::Ordering | GoType::Fun(_) => false,
    }
}

fn close_records(ts: &mut TypeShapes) -> bool {
    let mut changed = false;
    let snapshot: Vec<(RecordShape, AdtOps)> = ts
        .record_shapes
        .iter()
        .map(|(s, o)| (s.clone(), *o))
        .collect();
    for (rec, ops) in snapshot {
        for (_, slot) in &rec.fields {
            if let Some(gt) = slot.to_go_type() {
                changed |= close_go_type(ts, &gt, ops, true);
            }
        }
    }
    changed
}

fn close_tuples(ts: &mut TypeShapes) -> bool {
    let mut changed = false;
    let snapshot: Vec<(TupleShape, AdtOps)> = ts
        .tuple_shapes
        .iter()
        .map(|(s, o)| (s.clone(), *o))
        .collect();
    for (tup, ops) in snapshot {
        let eq_w = ops.has(AdtOps::EQ_WITH);
        for slot in &tup.fields {
            if let Some(gt) = slot.to_go_type() {
                changed |= close_go_type(ts, &gt, ops, eq_w);
            }
        }
    }
    changed
}

fn close_adts(ts: &mut TypeShapes, records: &own::Records, fields: &own::CtorFields) -> bool {
    let mut changed = false;
    let snapshot: Vec<(AdtShape, AdtOps)> =
        ts.adt_shapes.iter().map(|(s, o)| (s.clone(), *o)).collect();
    for (shape, ops) in snapshot {
        let eq_w = ops.has(AdtOps::EQ_WITH);
        for slot in &shape.slots {
            if let Some(gt) = shape.slot_go_type(slot) {
                changed |= close_go_type(ts, &gt, ops, eq_w);
            }
        }
        if !shape.is_result {
            for variant in &shape.variants {
                let own_ty = names::own_type(&shape.module, &variant.name);
                if let Entry::Vacant(e) = ts.owned.entry(own_ty) {
                    let held = if variant.fields.is_empty() {
                        own::Held::Zero
                    } else if variant.fields.len() == 1
                        && let Some(rec) =
                            records.get(&(shape.module.clone(), variant.name.clone()))
                    {
                        own::Held::Record(rec.clone())
                    } else {
                        let slots = fields
                            .get(&(
                                shape.module.clone(),
                                shape.name.clone(),
                                variant.name.clone(),
                            ))
                            .filter(|s| s.len() == variant.fields.len())
                            .cloned()
                            .unwrap_or_else(|| vec![None; variant.fields.len()]);
                        own::Held::Fields(slots)
                    };
                    e.insert((names::string(&variant.tag), held));
                    changed = true;
                }
            }
        }
    }
    changed
}
