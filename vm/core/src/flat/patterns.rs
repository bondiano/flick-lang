//! Metered, zero-string-allocation two-phase pattern matching and record
//! updates on [`super::FlatHeap`].

use std::mem;

use flick_core::ir::{EnumLit, JsClass, Lit, Pat, Rep};

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::interners::{FieldId, TAG_LIST, TAG_MATCH, TAG_TUPLE, TagId, intern_field, intern_tag};
use super::layout::{
    HEADER_WORDS, OBJ_AGGREGATE, OBJ_FLAG_COLD_PAYLOAD, OBJ_TAGGED, word0_flags, word0_kind,
    word0_slot_count, word1_aux_id, word1_meta,
};
pub use super::patterns_checks::update_fields;
use super::patterns_checks::{check, materialize};
use super::val::FlatVal;
use crate::heap::{Error, charge_fuel_u64 as charge};

/// Lock-free boundary check equivalent to [`crate::heap::tagged_boundary`].
#[inline]
pub fn tagged_boundary_id(tag: TagId, ordinary: usize, physical: usize) -> Result<(), Error> {
    if ordinary > physical {
        return Err(Error::InvalidTaggedBoundary { ordinary, physical });
    }
    if ordinary != physical && (tag == TAG_TUPLE || tag == TAG_LIST || tag == TAG_MATCH) {
        return Err(Error::ReservedConstructorEvidence(tag.as_str().into()));
    }
    Ok(())
}

/// Validates that `root` is an ordinary tagged constructor (nullary nominal,
/// heap tagged, or aggregate) and returns `(tag, ordinary_fields, total_fields)`.
#[inline]
pub fn inspect_constructor_tag(
    flat: &FlatHeap,
    root: FlatVal,
) -> Result<(TagId, usize, usize), Error> {
    flat.admit_ordinary(root)?;
    if let Some(raw) = root.as_nominal_tag_id() {
        return Ok((TagId::from_raw(raw), 0, 0));
    }
    let ptr = flat
        .check_ptr(root)
        .map_err(|_| Error::PatternKind("constructor"))?;
    let k = word0_kind(flat.word0(ptr));
    if k != OBJ_TAGGED && k != OBJ_AGGREGATE {
        return Err(Error::PatternKind("constructor"));
    }
    let (tag, ord, len) = tagged_fields_info(flat, ptr)?;
    tagged_boundary_id(tag, ord, len)?;
    Ok((tag, ord, len))
}

#[derive(Clone, Debug)]
pub enum CompiledFlatLit {
    Unit,
    Bool(bool),
    Int(i32),
    Int8(i8),
    Int16(i16),
    Int64(i64),
    UInt8(u8),
    UInt16(u16),
    UInt32(u32),
    UInt64(u64),
    Float(f64),
    Float32(f32),
    BigInt(String),
    String(String),
}

impl CompiledFlatLit {
    #[must_use]
    pub fn from_lit(lit: &Lit) -> Self {
        match lit {
            Lit::Unit => Self::Unit,
            Lit::Bool(v) => Self::Bool(*v),
            Lit::Int(v) => Self::Int(*v),
            Lit::Int8(v) => Self::Int8(*v),
            Lit::Int16(v) => Self::Int16(*v),
            Lit::Int64(v) => Self::Int64(*v),
            Lit::UInt8(v) => Self::UInt8(*v),
            Lit::UInt16(v) => Self::UInt16(*v),
            Lit::UInt32(v) => Self::UInt32(*v),
            Lit::UInt64(v) => Self::UInt64(*v),
            Lit::Float(v) => Self::Float(*v),
            Lit::Float32(v) => Self::Float32(*v),
            Lit::BigInt(v) => Self::BigInt(v.clone()),
            Lit::String(v) => Self::String(v.clone()),
        }
    }
}

#[derive(Clone, Debug)]
pub enum CompiledConRep {
    Tagged,
    Literal(CompiledFlatLit),
    Unboxed,
    Typeof(JsClass),
}

#[derive(Clone, Debug)]
pub struct CompiledFlatCon {
    pub tag: TagId,
    pub tag_cost: usize,
    pub arity: usize,
    pub dicts: usize,
    pub rep: CompiledConRep,
}

#[derive(Clone, Debug)]
pub enum CompiledFlatPat {
    Wild,
    Bind(String),
    Lit(CompiledFlatLit),
    Tuple(Vec<CompiledFlatPat>),
    List(Vec<CompiledFlatPat>, Option<Box<CompiledFlatPat>>),
    Record(Vec<(FieldId, CompiledFlatPat)>),
    Con(CompiledFlatCon, Vec<CompiledFlatPat>),
    Or(Vec<CompiledFlatPat>),
    As(Box<CompiledFlatPat>, String),
}

impl CompiledFlatPat {
    #[must_use]
    pub fn compile(pat: &Pat) -> Self {
        match pat {
            Pat::Wild => Self::Wild,
            Pat::Bind(s) => Self::Bind(s.clone()),
            Pat::Lit(l) => Self::Lit(CompiledFlatLit::from_lit(l)),
            Pat::Tuple(items) => Self::Tuple(items.iter().map(Self::compile).collect()),
            Pat::List(items, rest) => Self::List(
                items.iter().map(Self::compile).collect(),
                rest.as_deref().map(|r| Box::new(Self::compile(r))),
            ),
            Pat::Record(fields) => Self::Record(
                fields
                    .iter()
                    .map(|(n, p)| (intern_field(n), Self::compile(p)))
                    .collect(),
            ),
            Pat::Con(c, items) => {
                let full_tag = format!("{}.{}.{}", c.module, c.ty, c.name);
                let rep = match &c.rep {
                    Rep::Literal(EnumLit::Int(n)) => {
                        CompiledConRep::Literal(CompiledFlatLit::Int(*n))
                    }
                    Rep::Literal(EnumLit::String(s)) => {
                        CompiledConRep::Literal(CompiledFlatLit::String(s.clone()))
                    }
                    Rep::Unboxed if c.arity == 1 && c.dicts == 0 => CompiledConRep::Unboxed,
                    Rep::Typeof(cl) if c.arity == 1 && c.dicts == 0 => CompiledConRep::Typeof(*cl),
                    _ => CompiledConRep::Tagged,
                };
                Self::Con(
                    CompiledFlatCon {
                        tag: intern_tag(&full_tag),
                        tag_cost: full_tag.len(),
                        arity: c.arity,
                        dicts: c.dicts,
                        rep,
                    },
                    items.iter().map(Self::compile).collect(),
                )
            }
            Pat::Or(alts) => Self::Or(alts.iter().map(Self::compile).collect()),
            Pat::As(inner, name) => Self::As(Box::new(Self::compile(inner)), name.clone()),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum BasePlace {
    Root,
    Tagged { ptr: u32, index: usize },
    Record { ptr: u32, index: usize },
    Tail { ptr: u32, start: usize, end: usize },
}

#[derive(Clone)]
pub(super) struct Place {
    pub(super) base: BasePlace,
    pub(super) agg_path: Vec<usize>,
}

impl Place {
    pub(super) const fn root() -> Self {
        Self {
            base: BasePlace::Root,
            agg_path: Vec::new(),
        }
    }
    pub(super) const fn tagged(ptr: u32, index: usize) -> Self {
        Self {
            base: BasePlace::Tagged { ptr, index },
            agg_path: Vec::new(),
        }
    }
    pub(super) const fn record(ptr: u32, index: usize) -> Self {
        Self {
            base: BasePlace::Record { ptr, index },
            agg_path: Vec::new(),
        }
    }
    pub(super) const fn tail(ptr: u32, start: usize, end: usize) -> Self {
        Self {
            base: BasePlace::Tail { ptr, start, end },
            agg_path: Vec::new(),
        }
    }
    pub(super) fn agg_child(&self, index: usize) -> Self {
        let mut agg_path = Vec::with_capacity(self.agg_path.len() + 1);
        agg_path.extend_from_slice(&self.agg_path);
        agg_path.push(index);
        Self {
            base: self.base,
            agg_path,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum TaggedSrc {
    Object(u32),
    Agg,
}

pub(super) enum Work<'p> {
    Check(&'p CompiledFlatPat, Place),
    EndOr,
}

struct Choice<'p> {
    alternatives: &'p [CompiledFlatPat],
    next: usize,
    place: Place,
    work: usize,
    bindings: usize,
}

type Bindings<'p> = Vec<(&'p str, Place)>;

pub fn test_only(
    flat: &FlatHeap,
    root: FlatVal,
    pattern: &Pat,
    fuel: &mut u64,
) -> Result<bool, Error> {
    let compiled = CompiledFlatPat::compile(pattern);
    test_compiled(flat, root, &compiled, fuel)
}

pub fn test_compiled(
    flat: &FlatHeap,
    root: FlatVal,
    pattern: &CompiledFlatPat,
    fuel: &mut u64,
) -> Result<bool, Error> {
    if let CompiledFlatPat::Con(con, items) = pattern
        && matches!(con.rep, CompiledConRep::Tagged)
        && items.iter().all(|p| matches!(p, CompiledFlatPat::Wild))
    {
        return test_tagged_con_wilds(flat, root, con, items.len(), fuel);
    }
    flat.admit_ordinary(root)?;
    Ok(select(flat, root, pattern, fuel)?.is_some())
}

#[inline]
pub fn test_tagged_con_wilds(
    flat: &FlatHeap,
    root: FlatVal,
    con: &CompiledFlatCon,
    item_count: usize,
    fuel: &mut u64,
) -> Result<bool, Error> {
    flat.admit_ordinary(root)?;
    charge(fuel, 1)?;
    let (tag, ord, len) = if let Some(raw) = root.as_nominal_tag_id() {
        (TagId::from_raw(raw), 0, 0)
    } else {
        let ptr = flat
            .check_ptr(root)
            .map_err(|_| Error::PatternKind("constructor"))?;
        let k = word0_kind(flat.word0(ptr));
        if k != OBJ_TAGGED && k != OBJ_AGGREGATE {
            return Err(Error::PatternKind("constructor"));
        }
        let (tag, ord, len) = tagged_fields_info(flat, ptr)?;
        tagged_boundary_id(tag, ord, len)?;
        (tag, ord, len)
    };
    let tag_bytes = if tag == con.tag {
        con.tag_cost
    } else {
        tag.byte_len()
    };
    charge(
        fuel,
        con.tag_cost.saturating_add(tag_bytes).saturating_add(2),
    )?;
    if tag != con.tag {
        return Ok(false);
    }
    if item_count != len {
        return Err(Error::PatternLayout {
            expected: item_count,
            actual: len,
        });
    }
    if ord != con.arity || len - ord != con.dicts {
        return Err(Error::PatternEvidenceLayout {
            expected_fields: con.arity,
            actual_fields: ord,
            expected_dicts: con.dicts,
            actual_dicts: len - ord,
        });
    }
    if item_count != 0 {
        charge(fuel, item_count.saturating_mul(2))?;
    }
    Ok(true)
}

pub fn execute(
    flat: &mut FlatHeap,
    root: FlatVal,
    pattern: &Pat,
    fuel: &mut u64,
    scratch: &mut Vec<FlatVal>,
) -> Result<FlatVal, Error> {
    let compiled = CompiledFlatPat::compile(pattern);
    execute_compiled(flat, root, &compiled, fuel, scratch)
}

pub fn execute_compiled(
    flat: &mut FlatHeap,
    root: FlatVal,
    pattern: &CompiledFlatPat,
    fuel: &mut u64,
    scratch: &mut Vec<FlatVal>,
) -> Result<FlatVal, Error> {
    flat.admit_ordinary(root)?;
    let Some(mut bindings) = select(flat, root, pattern, fuel)? else {
        charge(fuel, 1)?;
        return Ok(flat.construct_tagged(TAG_MATCH, 1, &[FlatVal::from_bool(false)]));
    };
    for at in 1..bindings.len() {
        let mut at = at;
        while at > 0 {
            charge(
                fuel,
                bindings[at - 1]
                    .0
                    .len()
                    .saturating_add(bindings[at].0.len())
                    .saturating_add(1),
            )?;
            if bindings[at - 1].0 <= bindings[at].0 {
                break;
            }
            bindings.swap(at - 1, at);
            at -= 1;
        }
    }
    scratch.push(FlatVal::from_bool(true));
    for (_, place) in bindings {
        materialize(flat, root, &place, fuel, scratch)?;
    }
    charge(fuel, 1)?;
    let fields = mem::take(scratch);
    let out = flat.construct_tagged(TAG_MATCH, fields.len(), &fields);
    Ok(out)
}

fn select<'p>(
    flat: &FlatHeap,
    root: FlatVal,
    pattern: &'p CompiledFlatPat,
    fuel: &mut u64,
) -> Result<Option<Bindings<'p>>, Error> {
    let mut work = vec![Work::Check(pattern, Place::root())];
    let mut choices = Vec::new();
    let mut bindings = Vec::new();
    while let Some(next) = work.pop() {
        charge(fuel, 1)?;
        let matched = match next {
            Work::EndOr => {
                choices.pop().expect("completed Or checkpoint");
                true
            }
            Work::Check(CompiledFlatPat::Wild, _) => true,
            Work::Check(CompiledFlatPat::Bind(name), place) => {
                bindings.push((name.as_str(), place));
                true
            }
            Work::Check(CompiledFlatPat::Or(alternatives), place) => {
                choices.push(Choice {
                    alternatives,
                    next: 1,
                    place: place.clone(),
                    work: work.len(),
                    bindings: bindings.len(),
                });
                work.push(Work::EndOr);
                work.push(Work::Check(&alternatives[0], place));
                true
            }
            Work::Check(CompiledFlatPat::As(inner, name), place) => {
                bindings.push((name.as_str(), place.clone()));
                work.push(Work::Check(inner, place));
                true
            }
            Work::Check(pat, place) => check(flat, root, pat, &place, fuel, &mut work)?,
        };
        if !matched && !retry(&mut choices, &mut work, &mut bindings, fuel)? {
            return Ok(None);
        }
    }
    Ok(Some(bindings))
}

fn retry<'p>(
    choices: &mut Vec<Choice<'p>>,
    work: &mut Vec<Work<'p>>,
    bindings: &mut Bindings<'p>,
    fuel: &mut u64,
) -> Result<bool, Error> {
    while let Some(choice) = choices.last_mut() {
        charge(fuel, 1)?;
        work.truncate(choice.work);
        bindings.truncate(choice.bindings);
        if let Some(pat) = choice.alternatives.get(choice.next) {
            choice.next += 1;
            work.push(Work::EndOr);
            work.push(Work::Check(pat, choice.place.clone()));
            return Ok(true);
        }
        choices.pop();
    }
    Ok(false)
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "FlatHeap identities and word indices fit within target pointer width"
)]
fn read_slot(flat: &FlatHeap, ptr: u32, w0: u64, index: usize) -> Result<FlatVal, Error> {
    use crate::heap::ObjectId;
    if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
        let sc = word0_slot_count(w0) as usize;
        if index >= sc {
            return Err(Error::MissingField {
                object: ObjectId::from_raw(flat.identity as usize, ptr as usize, 0),
                field: index,
            });
        }
        Ok(FlatVal::from_raw(
            flat.words[ptr as usize + HEADER_WORDS + index],
        ))
    } else {
        let w1 = flat.word1(ptr);
        match flat.cold_get(word1_aux_id(w1)) {
            Some(
                ColdObject::LargeTagged { fields, .. }
                | ColdObject::LargeRecord { fields, .. }
                | ColdObject::LargeAggregate { fields, .. },
            ) => fields
                .get(index)
                .copied()
                .ok_or_else(|| Error::MissingField {
                    object: ObjectId::from_raw(flat.identity as usize, ptr as usize, 0),
                    field: index,
                }),
            Some(ColdObject::CStruct(data)) => {
                data.field(index).ok_or_else(|| Error::MissingField {
                    object: ObjectId::from_raw(flat.identity as usize, ptr as usize, 0),
                    field: index,
                })
            }
            _ => Err(Error::ExpectedObject),
        }
    }
}

pub(super) fn actual(flat: &FlatHeap, root: FlatVal, place: &Place) -> Result<FlatVal, Error> {
    let mut current = match place.base {
        BasePlace::Root => root,
        BasePlace::Tagged { ptr, index } | BasePlace::Record { ptr, index } => {
            read_slot(flat, ptr, flat.word0(ptr), index)?
        }
        BasePlace::Tail { .. } => return Err(Error::PatternKind("non-list value")),
    };
    for &index in &place.agg_path {
        let ptr = flat
            .check_ptr(current)
            .map_err(|_| Error::ExpectedAggregate)?;
        let w0 = flat.word0(ptr);
        if word0_kind(w0) != OBJ_AGGREGATE {
            return Err(Error::ExpectedAggregate);
        }
        let (tag, ord, len) = tagged_fields_info(flat, ptr)?;
        tagged_boundary_id(tag, ord, len)?;
        if index >= len {
            return Err(Error::MissingAggregateField(index));
        }
        current = read_slot(flat, ptr, w0, index)?;
    }
    Ok(current)
}

pub(super) fn tagged_fields_info(
    flat: &FlatHeap,
    ptr: u32,
) -> Result<(TagId, usize, usize), Error> {
    let w0 = flat.word0(ptr);
    let w1 = flat.word1(ptr);
    if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
        Ok((
            TagId::from_raw(word1_aux_id(w1)),
            word1_meta(w1) as usize,
            word0_slot_count(w0) as usize,
        ))
    } else {
        match flat.cold_get(word1_aux_id(w1)) {
            Some(
                ColdObject::LargeTagged {
                    tag,
                    ordinary_fields,
                    fields,
                }
                | ColdObject::LargeAggregate {
                    tag,
                    ordinary_fields,
                    fields,
                },
            ) => Ok((*tag, *ordinary_fields, fields.len())),
            Some(ColdObject::CStruct(data)) => Ok((
                data.tag().ok_or(Error::ExpectedObject)?,
                data.len(),
                data.len(),
            )),
            _ => Err(Error::ExpectedObject),
        }
    }
}

pub(super) fn tagged(
    flat: &FlatHeap,
    root: FlatVal,
    place: &Place,
    kind: &'static str,
) -> Result<(TaggedSrc, TagId, usize, usize), Error> {
    let val = actual(flat, root, place)?;
    if let Some(raw_tag) = val.as_nominal_tag_id() {
        let tag = TagId::from_raw(raw_tag);
        return Ok((TaggedSrc::Agg, tag, 0, 0));
    }
    let ptr = flat.check_ptr(val).map_err(|_| Error::PatternKind(kind))?;
    let k = word0_kind(flat.word0(ptr));
    if k != OBJ_TAGGED && k != OBJ_AGGREGATE {
        return Err(Error::PatternKind(kind));
    }
    let (tag, ord, len) = tagged_fields_info(flat, ptr)?;
    tagged_boundary_id(tag, ord, len)?;
    let src = if k == OBJ_TAGGED {
        TaggedSrc::Object(ptr)
    } else {
        TaggedSrc::Agg
    };
    Ok((src, tag, ord, len))
}
