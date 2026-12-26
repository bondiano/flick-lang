//! Tests a value against a pattern and finds what the pattern binds.
//!
//! A test takes nothing: the slot keeps the value. A value that no pattern of
//! its type could meet is a bailout, which leaves the error to the interpreter.

use std::collections::BTreeMap;

use flick_core::ir::{Lit, Pat, Rep};
use flick_core::types::Constructor;
use flick_vm_core::flat::{
    FieldId, FlatVal, LIST_SLICE_WORDS, OBJ_I64, OBJ_LIST_SLICE, OBJ_RECORD, OBJ_U64, TAG_LIST,
    TAG_MATCH, TAG_TUPLE, TagId, pack_word0, pack_word1,
};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::arena::mem0;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::TAG_MASK;
use super::FN_ALLOC;
use super::counts::address;
use super::emit::{
    AUX, FIRST_SLOT, bail_if, emit_expect_object, emit_field_slot, emit_tag, emit_view_of,
};
use super::make::{emit_constructor, keep_block, push_pointer, set_pointer};
use super::strings::emit_is_literal;
use super::wide::emit_is;
use crate::opcode::{CompiledFunction, Instr};

/// Whether there is code for `pattern`.
pub(super) fn is_covered(pattern: &Pat) -> bool {
    is_tested(pattern) && names(pattern).is_some()
}

fn is_tested(pattern: &Pat) -> bool {
    match pattern {
        Pat::Wild | Pat::Bind(_) => true,
        Pat::As(inner, _) => is_tested(inner),
        Pat::Lit(lit) => {
            matches!(lit, Lit::String(_) | Lit::Int64(_) | Lit::UInt64(_))
                || constant(lit).is_some()
        }
        Pat::Or(items) | Pat::Tuple(items) => items.iter().all(is_tested),
        Pat::List(items, rest) => {
            let is_whole = |rest: &Pat| matches!(rest, Pat::Wild | Pat::Bind(_));
            items.iter().all(is_tested) && rest.as_deref().is_none_or(is_whole)
        }
        Pat::Record(fields) => fields.iter().all(|(_, field)| is_tested(field)),
        Pat::Con(con, items) => {
            matches!(con.rep, Rep::Tagged)
                && items.len() == con.arity + con.dicts
                && items.iter().all(is_tested)
        }
    }
}

/// Whether a test for `pattern` can read an object.
pub(super) fn reads_objects(pattern: &Pat) -> bool {
    match pattern {
        Pat::Wild | Pat::Bind(_) => false,
        Pat::Lit(lit) => matches!(lit, Lit::String(_)),
        Pat::As(inner, _) => reads_objects(inner),
        Pat::Or(items) => items.iter().any(reads_objects),
        Pat::Tuple(items) => !items.is_empty(),
        Pat::List(..) | Pat::Record(_) | Pat::Con(..) => true,
    }
}

/// What a name stands for.
#[derive(Clone, Copy, PartialEq)]
enum Bound {
    Value,
    /// The last items of a list.
    Rest,
}

/// The names `pattern` binds, in order; `None` when it binds one twice, or the
/// alternatives of a choice bind different ones.
fn names(pattern: &Pat) -> Option<BTreeMap<&str, Bound>> {
    let mut found = BTreeMap::new();
    match pattern {
        Pat::Wild | Pat::Lit(_) => {}
        Pat::Bind(name) => {
            found.insert(name.as_str(), Bound::Value);
        }
        Pat::As(inner, name) => {
            found = names(inner)?;
            if found.insert(name, Bound::Value).is_some() {
                return None;
            }
        }
        Pat::Or(alternatives) => {
            let mut all = alternatives.iter().map(names);
            found = all.next()??;
            if !all.all(|other| other.as_ref() == Some(&found)) {
                return None;
            }
        }
        Pat::Tuple(items) | Pat::Con(_, items) => join_names(&mut found, items)?,
        Pat::Record(fields) => join_names(&mut found, fields.iter().map(|(_, field)| field))?,
        Pat::List(items, rest) => {
            join_names(&mut found, items)?;
            if let Some(Pat::Bind(name)) = rest.as_deref()
                && found.insert(name, Bound::Rest).is_some()
            {
                return None;
            }
        }
    }
    Some(found)
}

fn join_names<'p>(
    found: &mut BTreeMap<&'p str, Bound>,
    patterns: impl IntoIterator<Item = &'p Pat>,
) -> Option<()> {
    for pattern in patterns {
        for (name, bound) in names(pattern)? {
            if found.insert(name, bound).is_some() {
                return None;
            }
        }
    }
    Some(())
}

/// The numbers `function` needs locals for to run its tests.
pub(in super::super) fn locals(function: &CompiledFunction) -> usize {
    let patterns = function
        .instructions
        .iter()
        .filter_map(|instr| match instr {
            Instr::Match { pattern, .. }
            | Instr::MatchFlag { pattern, .. }
            | Instr::MatchBranch { pattern, .. } => Some(&**pattern),
            _ => None,
        });
    patterns.map(most_locals).max().unwrap_or(0)
}

/// A local for each value inside, and two for each name.
fn most_locals(pattern: &Pat) -> usize {
    let inside = |patterns: &[Pat]| patterns.iter().map(|item| 1 + most_locals(item)).sum();
    match pattern {
        Pat::Wild | Pat::Lit(_) => 0,
        Pat::Bind(_) => 2,
        Pat::As(inner, _) => 2 + most_locals(inner),
        Pat::Or(items) | Pat::Tuple(items) | Pat::Con(_, items) => inside(items),
        Pat::List(items, rest) => {
            inside(items) + rest.as_deref().map_or(0, |rest| 1 + most_locals(rest))
        }
        Pat::Record(fields) => fields.iter().map(|(_, field)| 1 + most_locals(field)).sum(),
    }
}

/// The locals of one test.
struct Locals<'p> {
    /// The first local for each name. A rest has one more, for its place.
    names: BTreeMap<&'p str, (Bound, u32)>,
    next: u32,
}

impl Locals<'_> {
    fn take(&mut self) -> u32 {
        self.next += 1;
        self.next - 1
    }
}

/// Leaves whether the value in `object` matches `pattern`, and if so, puts what
/// the pattern binds into locals.
fn emit_test<'p>(em: &mut FnEmitter<'_, '_>, object: usize, pattern: &'p Pat) -> Locals<'p> {
    let mut locals = Locals {
        names: BTreeMap::new(),
        next: em.pattern_locals,
    };
    for (name, bound) in names(pattern).expect("a covered pattern") {
        let first = locals.take();
        if bound == Bound::Rest {
            locals.take();
        }
        locals.names.insert(name, (bound, first));
    }
    em.push_block(BlockType::Result(ValType::I32));
    em.push_block(BlockType::Empty);
    let failed = em.dispatch_depth;
    let value = em.slot(object);
    test(em, &mut locals, value, pattern, failed);
    push_ops(em, &[I::I32Const(1), I::Br(1)]);
    em.pop_end();
    em.f.instruction(&I::I32Const(0));
    em.pop_end();
    locals
}

/// Leaves whether the value in `object` matches `pattern`.
pub(super) fn emit_match(em: &mut FnEmitter<'_, '_>, object: usize, pattern: &Pat) {
    emit_test(em, object, pattern);
}

/// Makes what `Instr::Match` gives: whether `pattern` matches, then the values
/// it binds, ordered by their names.
pub(super) fn emit_bindings(em: &mut FnEmitter<'_, '_>, dst: usize, object: usize, pattern: &Pat) {
    let locals = emit_test(em, object, pattern);
    let matches = em.s_i64_0;
    push_ops(
        em,
        &[
            I::I64ExtendI32U,
            I::I64Const(FlatVal::from_bool(false).raw().cast_signed()),
            I::I64Or,
            I::LocalTee(matches),
            I::I64Const(FlatVal::from_bool(true).raw().cast_signed()),
            I::I64Eq,
        ],
    );
    em.push_if(BlockType::Empty);
    let mut fields = vec![matches];
    for &(bound, value) in locals.names.values() {
        match bound {
            Bound::Value => em.dup_value(value),
            Bound::Rest => emit_rest(em, value, value + 1),
        }
        fields.push(value);
    }
    emit_constructor(em, TAG_MATCH, fields.len(), &fields);
    em.push_else();
    emit_constructor(em, TAG_MATCH, 1, &[matches]);
    em.pop_end();
    set_pointer(em, dst);
}

/// Turns the pointer to the items of a list in the local `items` into the list
/// of those at `place`: the first of them in the low half, their count above.
pub(super) fn emit_rest(em: &mut FnEmitter<'_, '_>, items: u32, place: u32) {
    push_ops(
        em,
        &[I::LocalGet(place), I::I64Const(32), I::I64ShrU, I::I64Eqz],
    );
    em.push_if(BlockType::Empty);
    emit_constructor(em, TAG_LIST, 0, &[]);
    em.push_else();
    emit_slice(em, items, place);
    em.pop_end();
    push_pointer(em);
    em.f.instruction(&I::LocalSet(items));
}

/// Makes a slice of the items at `place`, whose address goes to `s_i32_1`.
pub(super) fn emit_slice(em: &mut FnEmitter<'_, '_>, items: u32, place: u32) {
    let cap = u16::try_from(LIST_SLICE_WORDS).expect("a small block");
    em.dup_value(items);
    push_ops(em, &[I::I32Const(i32::from(cap)), I::Call(FN_ALLOC)]);
    keep_block(em);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I64Const(pack_word0(OBJ_LIST_SLICE, 0, 1, 1).cast_signed()),
        I::I64Store(mem0(0, 3)),
    ]);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::LocalGet(place),
        I::I64Const(i64::from(u32::MAX)),
        I::I64And,
        I::I64Const(pack_word1(0, cap, 0).cast_signed()),
        I::I64Or,
        I::I64Store(mem0(AUX, 3)),
    ]);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::LocalGet(items),
        I::I64Store(mem0(FIRST_SLOT, 3)),
    ]);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::LocalGet(place),
        I::I64Const(32),
        I::I64ShrU,
        I::I64Store(mem0(FIRST_SLOT + 8, 3)),
    ]);
}

/// Goes on when the local `value` matches `pattern`, and otherwise leaves the
/// block that was entered at the depth `failed`.
fn test<'p>(
    em: &mut FnEmitter<'_, '_>,
    locals: &mut Locals<'p>,
    value: u32,
    pattern: &'p Pat,
    failed: u32,
) {
    match pattern {
        Pat::Wild => {}
        Pat::Bind(name) => bind(em, locals, name, value),
        Pat::As(inner, name) => {
            bind(em, locals, name, value);
            test(em, locals, value, inner, failed);
        }
        // the choice changes nothing for the rest of the pattern
        Pat::Or(alternatives) => {
            em.push_block(BlockType::Empty);
            for alternative in alternatives {
                em.push_block(BlockType::Empty);
                let next = em.dispatch_depth;
                test(em, locals, value, alternative, next);
                em.f.instruction(&I::Br(1));
                em.pop_end();
            }
            let failed = em.dispatch_depth - failed;
            em.f.instruction(&I::Br(failed));
            em.pop_end();
        }
        Pat::Lit(Lit::String(text)) => {
            emit_is_literal(em, value, text);
            fail_unless(em, failed);
        }
        Pat::Lit(Lit::Int64(number)) => {
            emit_is(em, value, OBJ_I64, number.cast_unsigned());
            fail_unless(em, failed);
        }
        Pat::Lit(Lit::UInt64(number)) => {
            emit_is(em, value, OBJ_U64, *number);
            fail_unless(em, failed);
        }
        Pat::Lit(lit) => {
            test_constant(em, value, constant(lit).expect("a covered literal"));
            fail_unless(em, failed);
        }
        Pat::Tuple(items) if items.is_empty() => {
            test_constant(em, value, Constant::Bits(FlatVal::UNIT));
            fail_unless(em, failed);
        }
        Pat::Tuple(items) => {
            let count = i32::try_from(items.len()).expect("items fit i32");
            emit_tag(em, value);
            push_ops(
                em,
                &[
                    I::LocalGet(em.s_i32_1),
                    I::I32Const(TAG_TUPLE.raw().cast_signed()),
                    I::I32Ne,
                    I::LocalGet(em.s_i32_3),
                    I::I32Const(count),
                    I::I32Ne,
                    I::I32Or,
                ],
            );
            bail_if(em);
            address(&mut em.f, value);
            em.f.instruction(&I::LocalSet(em.s_i32_1));
            test_items(em, locals, items, failed);
        }
        Pat::Con(con, items) => {
            test_constructor(em, value, con, failed);
            if items.iter().any(|item| !matches!(item, Pat::Wild)) {
                address(&mut em.f, value);
                em.f.instruction(&I::LocalSet(em.s_i32_1));
                test_items(em, locals, items, failed);
            }
        }
        Pat::List(items, rest) => {
            test_list(em, locals, value, items.len(), rest.as_deref(), failed);
            test_items(em, locals, items, failed);
        }
        Pat::Record(fields) => {
            em.f.instruction(&I::LocalGet(value));
            emit_expect_object(em, OBJ_RECORD);
            let read = (fields.iter())
                .filter(|(_, field)| !matches!(field, Pat::Wild))
                .map(|(name, field)| {
                    let local = locals.take();
                    emit_field_slot(em, FieldId::intern(name));
                    push_ops(em, &[I::I64Load(mem0(FIRST_SLOT, 3)), I::LocalSet(local)]);
                    (local, field)
                })
                .collect::<Vec<_>>();
            for (value, field) in read {
                test(em, locals, value, field, failed);
            }
        }
    }
}

fn bind(em: &mut FnEmitter<'_, '_>, locals: &Locals<'_>, name: &str, value: u32) {
    let (_, local) = locals.names[name];
    push_ops(em, &[I::LocalGet(value), I::LocalSet(local)]);
}

fn fail_unless(em: &mut FnEmitter<'_, '_>, failed: u32) {
    let failed = em.dispatch_depth - failed;
    push_ops(em, &[I::I32Eqz, I::BrIf(failed)]);
}

/// Tests the values from the first slot of the object at `s_i32_1` on. All are
/// read before the tests of the first take that address.
fn test_items<'p>(
    em: &mut FnEmitter<'_, '_>,
    locals: &mut Locals<'p>,
    items: &'p [Pat],
    failed: u32,
) {
    let read = ((0..).zip(items))
        .filter(|(_, item)| !matches!(item, Pat::Wild))
        .map(|(at, item)| {
            let local = locals.take();
            push_ops(
                em,
                &[
                    I::LocalGet(em.s_i32_1),
                    I::I64Load(mem0(FIRST_SLOT + 8 * at, 3)),
                    I::LocalSet(local),
                ],
            );
            (local, item)
        })
        .collect::<Vec<_>>();
    for (value, item) in read {
        test(em, locals, value, item, failed);
    }
}

fn test_constructor(em: &mut FnEmitter<'_, '_>, value: u32, con: &Constructor, failed: u32) {
    let tag = TagId::intern(&format!("{}.{}.{}", con.module, con.ty, con.name));
    emit_tag(em, value);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Const(tag.raw().cast_signed()),
            I::I32Eq,
        ],
    );
    fail_unless(em, failed);
    let ordinary = i32::try_from(con.arity).expect("arity fits i32");
    let total = i32::try_from(con.arity + con.dicts).expect("fields fit i32");
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(ordinary),
            I::I32Ne,
            I::LocalGet(em.s_i32_3),
            I::I32Const(total),
            I::I32Ne,
            I::I32Or,
        ],
    );
    bail_if(em);
}

/// Tests the length of the list in `value` for `items` of them and a `rest`, and
/// puts the address of the first item, short of a header, into `s_i32_1`.
fn test_list(
    em: &mut FnEmitter<'_, '_>,
    locals: &Locals<'_>,
    value: u32,
    items: usize,
    rest: Option<&Pat>,
    failed: u32,
) {
    let count = i32::try_from(items).expect("items fit i32");
    em.f.instruction(&I::LocalGet(value));
    emit_view_of(em);
    let backing = em.s_i64_2;
    push_ops(em, &[I::LocalGet(em.s_i32_3), I::I32Const(count)]);
    let fits = if rest.is_some() { I::I32GeU } else { I::I32Eq };
    em.f.instruction(&fits);
    fail_unless(em, failed);
    if let Some(Pat::Bind(name)) = rest {
        let (_, local) = locals.names[name.as_str()];
        push_ops(
            em,
            &[
                I::LocalGet(backing),
                I::LocalSet(local),
                I::LocalGet(em.s_i32_3),
                I::I32Const(count),
                I::I32Sub,
                I::I64ExtendI32U,
                I::I64Const(32),
                I::I64Shl,
                I::LocalGet(em.s_i32_2),
                I::I32Const(count),
                I::I32Add,
                I::I64ExtendI32U,
                I::I64Or,
                I::LocalSet(local + 1),
            ],
        );
    }
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::LocalGet(em.s_i32_2),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(em.s_i32_1),
        ],
    );
}

/// What a value is compared with.
#[derive(Clone, Copy)]
enum Constant {
    /// A value whose low half tells it from the others of its type.
    Bits(FlatVal),
    Float(f64),
    Float32(f32),
}

fn constant(lit: &Lit) -> Option<Constant> {
    Some(Constant::Bits(match *lit {
        Lit::Unit => FlatVal::UNIT,
        Lit::Bool(value) => FlatVal::from_bool(value),
        Lit::Int(value) => FlatVal::from_int(value),
        Lit::Int8(value) => FlatVal::from_int8(value),
        Lit::Int16(value) => FlatVal::from_int16(value),
        Lit::UInt8(value) => FlatVal::from_uint8(value),
        Lit::UInt16(value) => FlatVal::from_uint16(value),
        Lit::UInt32(value) => FlatVal::from_uint32(value),
        Lit::Float(value) => return Some(Constant::Float(value)),
        Lit::Float32(value) => return Some(Constant::Float32(value)),
        Lit::Int64(_) | Lit::UInt64(_) | Lit::BigInt(_) | Lit::String(_) => return None,
    }))
}

/// Leaves whether the local `value` is `constant`.
fn test_constant(em: &mut FnEmitter<'_, '_>, value: u32, constant: Constant) {
    let (bits, equal): (_, &[I<'_>]) = match constant {
        Constant::Bits(constant) => (
            constant,
            &[I::I32Const((constant.raw() as u32).cast_signed()), I::I32Eq],
        ),
        Constant::Float32(constant) => (
            FlatVal::from_float32(constant),
            &[I::F32ReinterpretI32, I::F32Const(constant.into()), I::F32Eq],
        ),
        Constant::Float(constant) => {
            let mask = TAG_MASK.cast_signed();
            push_ops(
                em,
                &[
                    I::LocalGet(value),
                    I::I64Const(mask),
                    I::I64And,
                    I::I64Const(mask),
                    I::I64Eq,
                ],
            );
            bail_if(em);
            push_ops(
                em,
                &[
                    I::LocalGet(value),
                    I::F64ReinterpretI64,
                    I::F64Const(constant.into()),
                    I::F64Eq,
                ],
            );
            return;
        }
    };
    // the high half is the type
    push_ops(
        em,
        &[
            I::LocalGet(value),
            I::I64Const(32),
            I::I64ShrU,
            I::I64Const((bits.raw() >> 32).cast_signed()),
            I::I64Ne,
        ],
    );
    bail_if(em);
    push_ops(em, &[I::LocalGet(value), I::I32WrapI64]);
    push_ops(em, equal);
}
