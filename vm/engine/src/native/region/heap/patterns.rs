//! Tests a value against a pattern and finds what the pattern binds.
//!
//! A test takes nothing: the slot keeps the value. A value that no pattern of
//! its type could meet is a bailout, which leaves the error to the interpreter.

use std::collections::BTreeMap;
use std::ops::Range;

use flick_core::ir::{EnumLit, Lit, Pat, Rep};
use flick_core::types::Constructor;
use flick_vm_core::flat::{
    FieldId, FlatVal, OBJ_I64, OBJ_RECORD, OBJ_U64, TAG_MATCH, TAG_TUPLE, TagId,
};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{TAG_MASK, TAG_PTR, mem0};
use super::FN_ITEM;
use super::bigs::emit_is_big;
use super::counts::address;
use super::emit::{
    AUX, FIRST_SLOT, INLINE_KIND, SLOTS, bail_if, emit_expect_object, emit_field_index,
    emit_has_tag, emit_no_constructor, emit_tag, emit_view_of, push_field, set_slot,
};
use super::flat_items::is_flat;
use super::item_views::{emit_find_fields, push_item_in_list};
use super::make::{emit_constructor, push_pointer};
use super::pattern_facts::{Bound, names, read_items};
use super::slices::emit_rest;
use super::strings::{emit_is_literal, emit_return_after_bailout};
use super::wide::emit_is;

/// The locals of one test.
struct Locals<'p> {
    /// The first local for each name. A rest has one more, for its place.
    names: BTreeMap<&'p str, (Bound, u32)>,
    /// The items of flat lists, which are objects of their own for the test. One
    /// that is not there yet is 0.
    items: Range<u32>,
    next: u32,
}

impl Locals<'_> {
    fn take(&mut self) -> u32 {
        self.next += 1;
        self.next - 1
    }

    /// Drops the objects made for the test.
    fn drop_items(self, em: &mut FnEmitter<'_, '_>) {
        for item in self.items {
            em.drop_value(item);
        }
    }
}

/// Leaves whether the value in `object` matches `pattern`, and if so, puts what
/// the pattern binds into locals.
fn emit_test<'p>(em: &mut FnEmitter<'_, '_>, object: usize, pattern: &'p Pat) -> Locals<'p> {
    let first = em.pattern_locals;
    let end = first + read_items(pattern);
    let mut locals = Locals {
        names: BTreeMap::new(),
        items: first..first,
        next: end,
    };
    for item in first..end {
        push_ops(em, &[I::I64Const(0), I::LocalSet(item)]);
    }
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
    emit_test(em, object, pattern).drop_items(em);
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
    push_pointer(em);
    em.f.instruction(&I::LocalSet(matches));
    locals.drop_items(em);
    em.f.instruction(&I::LocalGet(matches));
    set_slot(em, dst);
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
        Pat::Lit(lit) => {
            test_literal(em, value, lit);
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
        Pat::Con(con, items) if con.rep != Rep::Tagged => match &con.rep {
            Rep::Literal(EnumLit::String(text)) => {
                emit_is_literal(em, value, text);
                fail_unless(em, failed);
            }
            Rep::Literal(EnumLit::Int(number)) => {
                test_constant(em, value, Constant::Bits(FlatVal::from_int(*number)));
                fail_unless(em, failed);
            }
            // the value is its only field
            _ => test(em, locals, value, &items[0], failed),
        },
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
            test_list_items(em, locals, items, failed);
        }
        Pat::Record(fields) => {
            em.f.instruction(&I::LocalGet(value));
            emit_expect_object(em, OBJ_RECORD);
            test_fields(em, locals, fields, em.s_i32_1, failed);
        }
    }
}

/// Tests the `fields` of the record at `record`, which has the header at `s_i32_1`.
fn test_fields<'p>(
    em: &mut FnEmitter<'_, '_>,
    locals: &mut Locals<'p>,
    fields: &'p [(String, Pat)],
    record: u32,
    failed: u32,
) {
    let read = (fields.iter())
        .filter(|(_, field)| !matches!(field, Pat::Wild))
        .map(|(name, field)| {
            let local = locals.take();
            emit_field_index(em, FieldId::intern(name));
            push_field(em, record);
            push_ops(em, &[I::I64Load(mem0(FIRST_SLOT, 3)), I::LocalSet(local)]);
            (local, field)
        })
        .collect::<Vec<_>>();
    for (value, field) in read {
        test(em, locals, value, field, failed);
    }
}

/// Whether a test of `pattern` only reads the fields of an item, which then needs no
/// object.
fn reads_fields(pattern: &Pat) -> bool {
    match pattern {
        Pat::Record(_) => true,
        Pat::Tuple(items) => !items.is_empty(),
        _ => false,
    }
}

/// Sets the local `value` to where the item `at` of the list at `object` is, as
/// [`push_item_in_list`] has it, also when the item is an object.
fn emit_find_in_list(em: &mut FnEmitter<'_, '_>, object: u32, at: &[I<'_>], value: u32) {
    push_ops(em, &is_flat(object));
    em.push_if(BlockType::Result(ValType::I64));
    push_item_in_list(em, object, at);
    em.push_else();
    push_slot(em, object, at);
    em.f.instruction(&I::LocalTee(value));
    emit_has_tag(em, TAG_PTR);
    em.f.instruction(&I::I32Eqz);
    bail_if(em);
    push_ops(
        em,
        &[
            I::LocalGet(value),
            I::I64Const(32),
            I::I64Shl,
            I::LocalGet(value),
            I::I32WrapI64,
            I::I64ExtendI32U,
            I::I64Or,
        ],
    );
    em.pop_end();
    em.f.instruction(&I::LocalSet(value));
}

/// Leaves the word `at` of the list at `object`.
fn push_slot(em: &mut FnEmitter<'_, '_>, object: u32, at: &[I<'_>]) {
    em.f.instruction(&I::LocalGet(object));
    push_ops(em, at);
    push_ops(
        em,
        &[
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I64Load(mem0(FIRST_SLOT, 3)),
        ],
    );
}

/// Like [`test`] for a pattern that [`reads_fields`] and an item that
/// [`emit_find_in_list`] found.
fn test_in_list<'p>(
    em: &mut FnEmitter<'_, '_>,
    locals: &mut Locals<'p>,
    item: u32,
    pattern: &'p Pat,
    failed: u32,
) {
    let (header, place) = (em.s_i32_1, em.s_i32_0);
    emit_find_fields(em, item, place);
    address(&mut em.f, item);
    push_ops(
        em,
        &[
            I::LocalTee(header),
            I::I32Load(mem0(0, 2)),
            I::I32Const(INLINE_KIND),
            I::I32And,
            I::LocalSet(em.s_i32_2),
        ],
    );
    match pattern {
        Pat::Record(fields) => {
            let kind = I::I32Const(i32::from(OBJ_RECORD));
            push_ops(em, &[I::LocalGet(em.s_i32_2), kind, I::I32Ne]);
            bail_if(em);
            test_fields(em, locals, fields, place, failed);
        }
        Pat::Tuple(items) => {
            emit_no_constructor(em);
            push_ops(
                em,
                &[
                    I::LocalGet(header),
                    I::I32Load(mem0(AUX, 2)),
                    I::I32Const(TAG_TUPLE.raw().cast_signed()),
                    I::I32Ne,
                    I::I32Or,
                    I::LocalGet(header),
                    I::I32Load16U(mem0(SLOTS, 1)),
                    I::I32Const(i32::try_from(items.len()).expect("items fit i32")),
                    I::I32Ne,
                    I::I32Or,
                ],
            );
            bail_if(em);
            push_ops(em, &[I::LocalGet(place), I::LocalSet(em.s_i32_1)]);
            test_items(em, locals, items, failed);
        }
        _ => unreachable!("a pattern that reads fields"),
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

/// Like [`test_items`] for the list with its items at `s_i32_1`, from the one with
/// the index `s_i32_2` on.
fn test_list_items<'p>(
    em: &mut FnEmitter<'_, '_>,
    locals: &mut Locals<'p>,
    items: &'p [Pat],
    failed: u32,
) {
    let (object, first) = (em.s_i32_1, em.s_i32_2);
    let read = ((0..).zip(items))
        .filter(|(_, item)| !matches!(item, Pat::Wild))
        .map(|(at, item)| {
            let value = locals.take();
            let at = [I::LocalGet(first), I::I32Const(at), I::I32Add];
            if reads_fields(item) {
                emit_find_in_list(em, object, &at, value);
                return (value, item);
            }
            let made = locals.items.end;
            locals.items.end += 1;
            push_ops(em, &is_flat(object));
            em.push_if(BlockType::Empty);
            em.f.instruction(&I::LocalGet(object));
            push_ops(em, &at);
            push_ops(
                em,
                &[
                    I::I32Const(0),
                    I::Call(FN_ITEM),
                    I::LocalTee(made),
                    I::LocalSet(value),
                ],
            );
            emit_return_after_bailout(em);
            em.push_else();
            push_slot(em, object, &at);
            em.f.instruction(&I::LocalSet(value));
            em.pop_end();
            (value, item)
        })
        .collect::<Vec<_>>();
    for (value, item) in read {
        if reads_fields(item) {
            test_in_list(em, locals, value, item, failed);
        } else {
            test(em, locals, value, item, failed);
        }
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

/// Tests the length of the list in `value` for `items` of them and a `rest`. The
/// address of the object with the items is in `s_i32_1` then, and the index of the
/// first of them in `s_i32_2`.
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
}

/// What a value is compared with.
#[derive(Clone, Copy)]
pub(super) enum Constant {
    /// A value whose low half tells it from the others of its type.
    Bits(FlatVal),
    Float(f64),
    Float32(f32),
}

pub(super) fn constant(lit: &Lit) -> Option<Constant> {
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

/// Leaves whether the local `value` is `literal`.
fn test_literal(em: &mut FnEmitter<'_, '_>, value: u32, literal: &Lit) {
    match literal {
        Lit::String(text) => emit_is_literal(em, value, text),
        Lit::BigInt(digits) => emit_is_big(em, value, digits),
        Lit::Int64(number) => emit_is(em, value, OBJ_I64, number.cast_unsigned()),
        Lit::UInt64(number) => emit_is(em, value, OBJ_U64, *number),
        _ => test_constant(em, value, constant(literal).expect("a covered literal")),
    }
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
