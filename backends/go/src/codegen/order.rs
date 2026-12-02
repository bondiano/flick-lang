//! Whole-program shape collection and transitive shape closure for Go codegen.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::mem;

use flick_backend_support::reach::{self, Key};
use flick_ir::{ItemKind, Module};

use super::adt::{AdtOps, AdtShape, AdtSlot};
use super::record::{RecordShape, RecordSlot};
use super::shape::{Shape, shape};
use super::tuple::{TupleShape, TupleSlot};
use super::{Gen, Input, direct, go_type, names, own};

/// Accumulated type-level Go struct shapes and erased constructor types across modules.
#[derive(Default)]
pub(super) struct TypeShapes {
    pub(super) owned: own::Owned,
    pub(super) record_shapes: BTreeMap<RecordShape, AdtOps>,
    pub(super) adt_shapes: BTreeMap<AdtShape, AdtOps>,
    pub(super) tuple_shapes: BTreeMap<TupleShape, AdtOps>,
}

impl TypeShapes {
    pub(super) fn absorb_gen(&mut self, g: &mut Gen<'_>) {
        self.owned.extend(mem::take(&mut g.owned));
        for (shape, ops) in mem::take(&mut g.record_shapes) {
            self.record_shapes.entry(shape).or_default().merge(ops);
        }
        for (shape, ops) in mem::take(&mut g.adt_shapes) {
            self.adt_shapes.entry(shape).or_default().merge(ops);
        }
        for (shape, ops) in mem::take(&mut g.tuple_shapes) {
            self.tuple_shapes.entry(shape).or_default().merge(ops);
        }
    }
}

pub(super) fn collect_shapes(
    input: &Input,
    modules: &[&Module],
    decls: &go_type::TypeDecls<'_>,
    reached: &HashSet<(usize, usize)>,
) -> HashMap<Key, Shape> {
    let mut shapes = HashMap::new();
    for &(m, i) in reached {
        let item = &modules[m].items[i];
        for name in reach::defined(item) {
            let held = shape(input, decls, &modules[m].name, &item.kind);
            shapes.insert((modules[m].name.clone(), name), held);
        }
        shapes.extend(direct::shapes(input, decls, &modules[m].name, &item.kind));
    }
    shapes
}

pub(super) fn has_initializer(
    input: &Input,
    decls: &go_type::TypeDecls<'_>,
    item: &ItemKind,
) -> bool {
    match item {
        ItemKind::Value { .. } => matches!(shape(input, decls, "", item), Shape::Var),
        ItemKind::Instance { info, .. } => info.context.is_empty(),
        ItemKind::Destructure { .. } => true,
        ItemKind::Foreign(_) | ItemKind::Constructor(_) | ItemKind::Service { .. } => false,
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
        changed |= close_records(ts);
        changed |= close_tuples(ts);
        changed |= close_adts(ts, records, fields);
        if !changed {
            break;
        }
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
            match slot {
                RecordSlot::Adt(adt) => {
                    let prop = child_ops(ops, true, adt.is_go_comparable());
                    changed |= merge_entry(&mut ts.adt_shapes, adt, prop);
                }
                RecordSlot::Tuple(tup) => {
                    let prop = child_ops(ops, true, tup.is_go_comparable());
                    changed |= merge_entry(&mut ts.tuple_shapes, tup, prop);
                }
                RecordSlot::Value | RecordSlot::Scalar(_) | RecordSlot::Ordering => {}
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
            match slot {
                TupleSlot::Record(rec) => {
                    changed |= merge_entry(&mut ts.record_shapes, rec, derived_flags(ops));
                }
                TupleSlot::Adt(adt) => {
                    let prop = child_ops(ops, eq_w, adt.is_go_comparable());
                    changed |= merge_entry(&mut ts.adt_shapes, adt, prop);
                }
                TupleSlot::Tuple(inner) => {
                    let prop = child_ops(ops, eq_w, inner.is_go_comparable());
                    changed |= merge_entry(&mut ts.tuple_shapes, inner, prop);
                }
                TupleSlot::Opt(opt) => {
                    opt.visit_tuples(&mut |inner| {
                        let prop = child_ops(ops, eq_w, inner.is_go_comparable());
                        changed |= merge_entry(&mut ts.tuple_shapes, inner, prop);
                    });
                }
                TupleSlot::Scalar(_) | TupleSlot::Ordering => {}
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
            match slot {
                AdtSlot::Record(rec) => {
                    changed |= merge_entry(&mut ts.record_shapes, rec, derived_flags(ops));
                }
                AdtSlot::Adt(inner) => {
                    let prop = child_ops(ops, eq_w, inner.is_go_comparable());
                    changed |= merge_entry(&mut ts.adt_shapes, inner, prop);
                }
                AdtSlot::Tuple(tup) => {
                    let prop = child_ops(ops, eq_w, tup.is_go_comparable());
                    changed |= merge_entry(&mut ts.tuple_shapes, tup, prop);
                }
                AdtSlot::Opt(opt) => {
                    opt.visit_tuples(&mut |tup| {
                        let prop = child_ops(ops, eq_w, tup.is_go_comparable());
                        changed |= merge_entry(&mut ts.tuple_shapes, tup, prop);
                    });
                }
                AdtSlot::Scalar(_) | AdtSlot::Ordering | AdtSlot::Unit => {}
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
