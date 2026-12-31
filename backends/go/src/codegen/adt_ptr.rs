//! Recursive closed ADT pointer-group resolution (`*AR_...` / `*ARI_...`),
//! back-edge stub upgrading, and structural hashing of concrete instantiations.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Arc;

use flick_backend_support::Known;
use flick_ir::{IrType, TypeDecl, TypeRef};
use serde::{Deserialize, Serialize};

use super::adt::{AdtRepr, AdtShape, AdtSlot, AdtVariant};
use super::go_type::{GoType, MAX_LAYOUT_DEPTH, OptPayload, OptRepr, TypeDecls, unfold_head};
use super::once::canonical_key_cmp;
use super::record::{RecordShape, RecordSlot};
use super::tuple::{TupleShape, TupleSlot};

/// One resolved recursive ADT entry in a [`PtrAdtGroup`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct PtrAdtEntry {
    pub(super) module: String,
    pub(super) name: String,
    pub(super) parameterized: bool,
    pub(super) repr: AdtRepr,
    pub(super) variants: Vec<AdtVariant>,
    pub(super) slots: Vec<AdtSlot>,
}

/// Shared closed group of recursive ADT layouts so nested `field_go_type`
/// and `slot_go_type` lookups can upgrade back-edge stubs without cyclic `Arc`s.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct PtrAdtGroup {
    pub(super) entries: Vec<PtrAdtEntry>,
    /// Cycle-free reachability of boxed `flickrt.Value` slots per entry.
    pub(super) has_value: Vec<bool>,
}

impl PtrAdtGroup {
    /// Whether a member holds a list whose elements hold boxed values, such as
    /// a tree with a list of its own nodes. Such a list is converted element
    /// by element where the type crosses into generic or runtime code, at
    /// every level of the tree, so the type costs less boxed throughout.
    fn lists_boxed_values(&self) -> bool {
        let boxed = |slot: &AdtSlot| matches!(slot, AdtSlot::List(elem) if go_type_has_value(elem, &self.entries, &self.has_value));
        self.entries
            .iter()
            .any(|entry| entry.slots.iter().any(boxed))
    }
}

pub(super) fn attach_group_adt(adt: &mut AdtShape, group: &Arc<PtrAdtGroup>) {
    if adt.is_pointer()
        && adt.group.is_none()
        && let Some(entry) = group.entries.get(adt.group_index)
        && entry.module == adt.module
        && entry.name == adt.name
        && entry.repr == adt.repr
    {
        if adt.variants.is_empty() {
            adt.variants.clone_from(&entry.variants);
            adt.slots.clone_from(&entry.slots);
        }
        adt.group = Some(Arc::clone(group));
        return;
    }
    if !adt.is_pointer() || adt.group.is_none() {
        for slot in &mut adt.slots {
            attach_group_adt_slot(slot, group);
        }
        for variant in &mut adt.variants {
            for field in &mut variant.fields {
                attach_group_adt_slot(&mut field.slot, group);
            }
        }
    }
}

fn attach_group_adt_slot(slot: &mut AdtSlot, group: &Arc<PtrAdtGroup>) {
    match slot {
        AdtSlot::Adt(adt) => attach_group_adt(adt, group),
        AdtSlot::Record(rec) => attach_group_record(rec, group),
        AdtSlot::Tuple(tup) => attach_group_tuple(tup, group),
        AdtSlot::Opt(opt) => attach_group_opt(opt, group),
        AdtSlot::List(elem) => attach_group_go_type(elem, group),
        AdtSlot::Value | AdtSlot::Scalar(_) | AdtSlot::Ordering | AdtSlot::Unit => {}
    }
}

pub(super) fn attach_group_go_type(gt: &mut GoType, group: &Arc<PtrAdtGroup>) {
    match gt {
        GoType::Adt(adt) => attach_group_adt(adt, group),
        GoType::Record(rec) => attach_group_record(rec, group),
        GoType::Tuple(tup) => attach_group_tuple(tup, group),
        GoType::Opt(opt) => attach_group_opt(opt, group),
        GoType::List(elem) => attach_group_go_type(elem, group),
        GoType::Scalar(_) | GoType::Ordering | GoType::Fun(_) => {}
    }
}

fn attach_group_record(rec: &mut RecordShape, group: &Arc<PtrAdtGroup>) {
    for (_, slot) in &mut rec.fields {
        match slot {
            RecordSlot::Adt(adt) => attach_group_adt(adt, group),
            RecordSlot::Record(inner) => attach_group_record(inner, group),
            RecordSlot::Tuple(tup) => attach_group_tuple(tup, group),
            RecordSlot::List(elem) => attach_group_go_type(elem, group),
            RecordSlot::Value | RecordSlot::Scalar(_) | RecordSlot::Ordering => {}
        }
    }
}

fn attach_group_tuple(tup: &mut TupleShape, group: &Arc<PtrAdtGroup>) {
    for slot in &mut tup.fields {
        match slot {
            TupleSlot::Adt(adt) => attach_group_adt(adt, group),
            TupleSlot::Record(rec) => attach_group_record(rec, group),
            TupleSlot::Tuple(inner) => attach_group_tuple(inner, group),
            TupleSlot::Opt(opt) => attach_group_opt(opt, group),
            TupleSlot::List(elem) => attach_group_go_type(elem, group),
            TupleSlot::Value | TupleSlot::Scalar(_) | TupleSlot::Ordering => {}
        }
    }
}

fn attach_group_opt(opt: &mut OptRepr, group: &Arc<PtrAdtGroup>) {
    match opt {
        OptRepr::Flag(OptPayload::Adt(adt)) => attach_group_adt(adt, group),
        OptRepr::Flag(OptPayload::Record(rec)) => attach_group_record(rec, group),
        OptRepr::Flag(OptPayload::Tuple(tup)) => attach_group_tuple(tup, group),
        OptRepr::Flag(OptPayload::List(elem)) => attach_group_go_type(elem, group),
        OptRepr::Flag(OptPayload::Nested(inner)) => attach_group_opt(inner, group),
        OptRepr::BoolSentinel | OptRepr::RefSentinel | OptRepr::Flag(_) => {}
    }
}

fn feed_concrete_ir_hash(
    decls: &TypeDecls<'_>,
    ty: &IrType,
    feed: &mut impl FnMut(&[u8]),
    depth: usize,
) {
    if depth > MAX_LAYOUT_DEPTH {
        feed(&[0xee]);
        return;
    }
    let Ok(unfolded) = unfold_head(decls, ty) else {
        feed(&[0xef]);
        return;
    };
    match &*unfolded {
        IrType::Named { module, name, args } => {
            feed(&[1]);
            feed(&(module.len() as u64).to_le_bytes());
            feed(module.as_bytes());
            feed(&(name.len() as u64).to_le_bytes());
            feed(name.as_bytes());
            feed(&(args.len() as u64).to_le_bytes());
            for arg in args {
                feed_concrete_ir_hash(decls, arg, feed, depth + 1);
            }
        }
        IrType::Tuple(items) => {
            feed(&[2]);
            feed(&(items.len() as u64).to_le_bytes());
            for item in items {
                feed_concrete_ir_hash(decls, item, feed, depth + 1);
            }
        }
        IrType::Record { fields, .. } => {
            feed(&[3]);
            let mut sorted: Vec<(&str, &TypeRef)> =
                fields.iter().map(|(l, t)| (l.as_str(), t)).collect();
            sorted.sort_by(|a, b| canonical_key_cmp(a.0, b.0));
            feed(&(sorted.len() as u64).to_le_bytes());
            for (label, fty) in sorted {
                feed(&(label.len() as u64).to_le_bytes());
                feed(label.as_bytes());
                feed_concrete_ir_hash(decls, fty, feed, depth + 1);
            }
        }
        IrType::Fun {
            param,
            stage,
            result,
        } => {
            feed(&[4, *stage as u8]);
            feed_concrete_ir_hash(decls, param, feed, depth + 1);
            feed_concrete_ir_hash(decls, result, feed, depth + 1);
        }
        _ => feed(&[0xf0]),
    }
}

pub(super) fn concrete_type_hash(
    decls: &TypeDecls<'_>,
    module: &str,
    name: &str,
    args: &[TypeRef],
) -> u64 {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0100_0000_01b3;
    let mut h = OFFSET;
    let mut feed = |bytes: &[u8]| {
        for &b in bytes {
            h ^= u64::from(b);
            h = h.wrapping_mul(PRIME);
        }
    };
    feed(&(module.len() as u64).to_le_bytes());
    feed(module.as_bytes());
    feed(&[0xff]);
    feed(&(name.len() as u64).to_le_bytes());
    feed(name.as_bytes());
    feed(&(args.len() as u64).to_le_bytes());
    for arg in args {
        feed_concrete_ir_hash(decls, arg, &mut feed, 0);
    }
    h
}

pub(super) fn select_ptr_repr(decl: &TypeDecl, type_hash: u64) -> AdtRepr {
    if decl.constructors.len() == 2 {
        let e0 = decl.constructors[0].fields.is_empty();
        let e1 = decl.constructors[1].fields.is_empty();
        if e0 != e1 {
            let (nullary_vi, payload_vi) = if e0 { (0, 1) } else { (1, 0) };
            return AdtRepr::PtrNil {
                nullary_vi,
                payload_vi,
                type_hash,
            };
        }
    }
    AdtRepr::PtrTagged { type_hash }
}

struct PtrGroupBuilder {
    active: HashMap<(String, String), u64>,
    index_of: HashMap<(String, String, u64), usize>,
    entries: Vec<Option<PtrAdtEntry>>,
}

impl PtrGroupBuilder {
    fn new() -> Self {
        Self {
            active: HashMap::new(),
            index_of: HashMap::new(),
            entries: Vec::new(),
        }
    }
}

thread_local! {
    static PTR_BUILDER: RefCell<Option<PtrGroupBuilder>> = const { RefCell::new(None) };
}

pub(super) fn in_ptr_builder() -> bool {
    PTR_BUILDER.with(|cell| cell.borrow().is_some())
}

struct TlsBuilderGuard {
    is_owner: bool,
}

impl TlsBuilderGuard {
    fn enter() -> Self {
        let is_owner = PTR_BUILDER.with(|cell| {
            let mut slot = cell.borrow_mut();
            if slot.is_none() {
                *slot = Some(PtrGroupBuilder::new());
                true
            } else {
                false
            }
        });
        Self { is_owner }
    }

    fn take_group(&self) -> Option<Arc<PtrAdtGroup>> {
        if !self.is_owner {
            return None;
        }
        PTR_BUILDER.with(|cell| {
            let builder = cell.borrow_mut().take()?;
            let entries: Option<Vec<PtrAdtEntry>> = builder.entries.into_iter().collect();
            entries.map(|entries| {
                let has_value = compute_group_has_value(&entries);
                Arc::new(PtrAdtGroup { entries, has_value })
            })
        })
    }
}

fn compute_group_has_value(entries: &[PtrAdtEntry]) -> Vec<bool> {
    let mut has_value = vec![false; entries.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for (i, entry) in entries.iter().enumerate() {
            if !has_value[i]
                && entry
                    .slots
                    .iter()
                    .any(|s| adt_slot_has_value(s, entries, &has_value))
            {
                has_value[i] = true;
                changed = true;
            }
        }
    }
    has_value
}

fn adt_shape_has_value(adt: &AdtShape, entries: &[PtrAdtEntry], has_value: &[bool]) -> bool {
    if adt.group.is_some() {
        return adt.contains_value();
    }
    if adt.is_pointer()
        && let Some(entry) = entries.get(adt.group_index)
        && entry.module == adt.module
        && entry.name == adt.name
        && entry.repr == adt.repr
    {
        return has_value[adt.group_index];
    }
    adt.slots
        .iter()
        .any(|s| adt_slot_has_value(s, entries, has_value))
}

fn adt_slot_has_value(slot: &AdtSlot, entries: &[PtrAdtEntry], has_value: &[bool]) -> bool {
    match slot {
        AdtSlot::Value => true,
        AdtSlot::Scalar(_) | AdtSlot::Ordering | AdtSlot::Unit => false,
        AdtSlot::Adt(a) => adt_shape_has_value(a, entries, has_value),
        AdtSlot::Record(r) => record_has_value(r, entries, has_value),
        AdtSlot::Tuple(t) => tuple_has_value(t, entries, has_value),
        AdtSlot::Opt(o) => opt_has_value(o, entries, has_value),
        AdtSlot::List(elem) => go_type_has_value(elem, entries, has_value),
    }
}

fn record_has_value(rec: &RecordShape, entries: &[PtrAdtEntry], has_value: &[bool]) -> bool {
    rec.fields.iter().any(|(_, s)| match s {
        RecordSlot::Value => true,
        RecordSlot::Scalar(_) | RecordSlot::Ordering => false,
        RecordSlot::Adt(a) => adt_shape_has_value(a, entries, has_value),
        RecordSlot::Record(r) => record_has_value(r, entries, has_value),
        RecordSlot::Tuple(t) => tuple_has_value(t, entries, has_value),
        RecordSlot::List(elem) => go_type_has_value(elem, entries, has_value),
    })
}

fn tuple_has_value(tup: &TupleShape, entries: &[PtrAdtEntry], has_value: &[bool]) -> bool {
    tup.fields.iter().any(|s| match s {
        TupleSlot::Value => true,
        TupleSlot::Scalar(_) | TupleSlot::Ordering => false,
        TupleSlot::Adt(a) => adt_shape_has_value(a, entries, has_value),
        TupleSlot::Record(r) => record_has_value(r, entries, has_value),
        TupleSlot::Tuple(t) => tuple_has_value(t, entries, has_value),
        TupleSlot::Opt(o) => opt_has_value(o, entries, has_value),
        TupleSlot::List(elem) => go_type_has_value(elem, entries, has_value),
    })
}

fn opt_has_value(opt: &OptRepr, entries: &[PtrAdtEntry], has_value: &[bool]) -> bool {
    match opt {
        OptRepr::RefSentinel | OptRepr::Flag(OptPayload::Value) => true,
        OptRepr::BoolSentinel
        | OptRepr::Flag(
            OptPayload::Int
            | OptPayload::Float
            | OptPayload::String
            | OptPayload::BigInt
            | OptPayload::Ordering,
        ) => false,
        OptRepr::Flag(OptPayload::Adt(a)) => adt_shape_has_value(a, entries, has_value),
        OptRepr::Flag(OptPayload::Record(r)) => record_has_value(r, entries, has_value),
        OptRepr::Flag(OptPayload::Tuple(t)) => tuple_has_value(t, entries, has_value),
        OptRepr::Flag(OptPayload::List(elem)) => go_type_has_value(elem, entries, has_value),
        OptRepr::Flag(OptPayload::Nested(inner)) => opt_has_value(inner, entries, has_value),
    }
}

fn go_type_has_value(gt: &GoType, entries: &[PtrAdtEntry], has_value: &[bool]) -> bool {
    match gt {
        GoType::Scalar(_) | GoType::Ordering => false,
        GoType::Fun(_) => true,
        GoType::Adt(a) => adt_shape_has_value(a, entries, has_value),
        GoType::Record(r) => record_has_value(r, entries, has_value),
        GoType::Tuple(t) => tuple_has_value(t, entries, has_value),
        GoType::Opt(o) => opt_has_value(o, entries, has_value),
        GoType::List(elem) => go_type_has_value(elem, entries, has_value),
    }
}

impl Drop for TlsBuilderGuard {
    fn drop(&mut self) {
        if self.is_owner {
            PTR_BUILDER.with(|cell| {
                *cell.borrow_mut() = None;
            });
        }
    }
}

struct ActiveKeyGuard {
    key: (String, String),
}

impl Drop for ActiveKeyGuard {
    fn drop(&mut self) {
        PTR_BUILDER.with(|cell| {
            if let Some(ref mut builder) = *cell.borrow_mut() {
                builder.active.remove(&self.key);
            }
        });
    }
}

enum PtrLookup {
    BackEdge(usize),
    Cached(PtrAdtEntry, usize),
    Build(usize),
}

impl AdtShape {
    #[expect(
        clippy::too_many_arguments,
        reason = "forwards unpacked declaration metadata into recursive group resolution"
    )]
    pub(super) fn of_ptr_depth(
        lang: &Known,
        decls: &TypeDecls,
        module: &str,
        name: &str,
        decl: &TypeDecl,
        package: Option<&str>,
        is_result: bool,
        repr: &AdtRepr,
        args: &[TypeRef],
        depth: usize,
        type_hash: u64,
    ) -> Option<AdtShape> {
        let guard = TlsBuilderGuard::enter();

        let lookup = PTR_BUILDER.with(|cell| {
            let mut slot = cell.borrow_mut();
            let builder = slot.as_mut().expect("TLS builder active");
            let active_key = (module.to_owned(), name.to_owned());
            if let Some(&active_hash) = builder.active.get(&active_key) {
                if active_hash != type_hash {
                    // Reject non-uniform / growing recursion.
                    return None;
                }
                let idx = builder.index_of[&(module.to_owned(), name.to_owned(), type_hash)];
                return Some(PtrLookup::BackEdge(idx));
            }
            let full_key = (module.to_owned(), name.to_owned(), type_hash);
            if let Some(&idx) = builder.index_of.get(&full_key)
                && let Some(Some(entry)) = builder.entries.get(idx)
            {
                return Some(PtrLookup::Cached(entry.clone(), idx));
            }
            let idx = builder.entries.len();
            builder.entries.push(None);
            builder.index_of.insert(full_key, idx);
            builder.active.insert(active_key, type_hash);
            Some(PtrLookup::Build(idx))
        })?;

        let (mut shape, idx) = match lookup {
            PtrLookup::BackEdge(idx) => {
                return Some(AdtShape {
                    module: module.to_owned(),
                    name: name.to_owned(),
                    parameterized: !decl.params.is_empty(),
                    is_result,
                    repr: repr.clone(),
                    variants: Vec::new(),
                    slots: Vec::new(),
                    group: None,
                    group_index: idx,
                });
            }
            PtrLookup::Cached(entry, idx) => (
                AdtShape {
                    module: entry.module,
                    name: entry.name,
                    parameterized: entry.parameterized,
                    is_result,
                    repr: entry.repr,
                    variants: Vec::new(),
                    slots: Vec::new(),
                    group: None,
                    group_index: idx,
                },
                idx,
            ),
            PtrLookup::Build(idx) => {
                let _active_guard = ActiveKeyGuard {
                    key: (module.to_owned(), name.to_owned()),
                };
                let (variants, slots) = Self::build_variants(
                    lang, decls, module, name, decl, package, is_result, args, depth,
                )?;
                let entry = PtrAdtEntry {
                    module: module.to_owned(),
                    name: name.to_owned(),
                    parameterized: !decl.params.is_empty(),
                    repr: repr.clone(),
                    variants: variants.clone(),
                    slots: slots.clone(),
                };
                PTR_BUILDER.with(|cell| {
                    if let Some(ref mut builder) = *cell.borrow_mut() {
                        builder.entries[idx] = Some(entry);
                    }
                });
                (
                    AdtShape {
                        module: module.to_owned(),
                        name: name.to_owned(),
                        parameterized: !decl.params.is_empty(),
                        is_result,
                        repr: repr.clone(),
                        variants,
                        slots,
                        group: None,
                        group_index: idx,
                    },
                    idx,
                )
            }
        };

        if guard.is_owner {
            shape.group = guard.take_group();
            if (shape.group.as_ref()).is_some_and(|group| group.lists_boxed_values()) {
                return None;
            }
            shape.group_index = idx;
        }
        Some(shape)
    }
}
