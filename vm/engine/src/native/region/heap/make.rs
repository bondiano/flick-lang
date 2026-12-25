//! Code that makes objects in the VM heap and takes them apart.

use flick_core::ir::Pat;
use flick_core::ir::memory::ValueRep;
use flick_vm_core::flat::{
    FieldId, FlatHeap, FlatVal, HEADER_WORDS, OBJ_AGGREGATE, OBJ_CLOSURE, OBJ_FLAG_ORDINARY_TAG,
    OBJ_RECORD, OBJ_TAGGED, TAG_MATCH, TAG_NONE, TAG_SOME, TagId, UNKNOWN_TABLE_IDX, pack_word0,
    pack_word1,
};
use wasm_encoder::{BlockType, Instruction as I};

use super::super::arena::{GL_EXECUTION, mem0};
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::emit_ops_match::is_simple_flag_pattern;
use super::super::layout::{TAG_INT, TAG_PTR};
use super::counts::{NEW_POINTER, address};
use super::emit::{
    AUX, FIRST_SLOT, META, bail_if, emit_constant, emit_expect_object, emit_field_slot,
    emit_has_tag, emit_list_view, emit_match, set_slot,
};
use super::{FN_ALLOC, FN_REUSE, FN_UNIQUE};
use crate::flat_tables::compile_record_names;
use crate::opcode::Instr;

/// The most fields of an object made here; the size of its block fits a class.
const MOST_FIELDS: usize = 8000;

/// Whether `instr` makes an object, which the code here can do.
pub(super) fn makes_object(tags: &[String], instr: &Instr) -> bool {
    match instr {
        Instr::Construct {
            tag,
            fields,
            dicts,
            rep: ValueRep::Cell,
            layout: None,
            ..
        }
        | Instr::Reuse {
            tag,
            fields,
            dicts,
            layout: None,
            ..
        } => {
            let count = fields.len() + dicts.len();
            count <= MOST_FIELDS && !is_nominal(&tags[*tag], count)
        }
        Instr::Record {
            fields,
            rep: ValueRep::Cell,
            ..
        }
        | Instr::ReuseRecord { fields, .. } => {
            let names: Vec<_> = fields.iter().map(|(name, _)| name.as_str()).collect();
            names.len() <= MOST_FIELDS && compile_record_names(&names).duplicate.is_none()
        }
        Instr::Closure { captures, .. } => is_closure_size(captures),
        Instr::ClosureSpec(op) => op.hit_pc == 0 && is_closure_size(&op.captures),
        Instr::Update { .. } => true,
        Instr::Match { pattern, .. } => is_simple_flag_pattern(pattern),
        _ => false,
    }
}

const fn is_closure_size(captures: &[usize]) -> bool {
    !captures.is_empty() && captures.len() <= MOST_FIELDS
}

/// Whether a constructor of `tag` with `count` fields is no object.
pub(super) fn is_nominal(tag: &str, count: usize) -> bool {
    count == 0 && !tag.starts_with('$')
}

/// Emits `instr` if it makes an object or consumes one.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, instr: &Instr) -> bool {
    match instr {
        Instr::Construct {
            dst,
            tag,
            fields,
            dicts,
            ..
        } => {
            let name = em.ctx.bytecode.tags[*tag].as_str();
            let tag = TagId::intern(name);
            if is_nominal(name, fields.len() + dicts.len()) {
                emit_constant(em, *dst, FlatVal::nominal(tag.raw()));
            } else {
                let values: Vec<_> = fields.iter().chain(dicts).map(|&at| em.slot(at)).collect();
                emit_constructor(em, tag, fields.len(), &values);
                set_pointer(em, *dst);
            }
        }
        Instr::Reuse {
            dst,
            object,
            tag,
            fields,
            dicts,
            ..
        } => emit_reuse(em, *dst, *object, *tag, fields, dicts),
        Instr::DropReuse { dst, object } => {
            let object = em.slot(*object);
            refuse_aggregate(em, object);
            push_ops(em, &[I::LocalGet(object), I::Call(super::FN_EMPTY)]);
            set_slot(em, *dst);
        }
        Instr::Record { dst, fields, .. } => {
            let names: Vec<_> = fields.iter().map(|(name, _)| name.as_str()).collect();
            let shape = compile_record_names(&names).raw_shape;
            let values: Vec<_> = fields.iter().map(|&(_, at)| em.slot(at)).collect();
            emit_object(em, OBJ_RECORD, 0, shape.raw(), 0, &values);
            set_pointer(em, *dst);
        }
        Instr::ReuseRecord {
            dst,
            object,
            fields,
        } => {
            let names: Vec<_> = fields.iter().map(|(name, _)| name.as_str()).collect();
            let spec = compile_record_names(&names);
            let values: Vec<_> = (spec.canon_perm.iter())
                .map(|&at| em.slot(fields[at].1))
                .collect();
            emit_reused(em, *object, values.len());
            fill_reused(em, OBJ_RECORD, 0, spec.shape.raw(), 0, &values);
            set_pointer(em, *dst);
        }
        Instr::Update {
            dst,
            object,
            labels,
            values,
        } => emit_update(em, *dst, *object, labels, values),
        Instr::Match {
            dst,
            object,
            pattern,
        } => emit_bindings(em, *dst, *object, pattern),
        Instr::Closure {
            dst,
            code,
            captures,
        } => emit_closure(em, *dst, *code, captures),
        Instr::ClosureSpec(op) => {
            // otherwise the closure is made after this
            if op.hit_pc == 0 {
                emit_closure(em, op.dst, op.base_code, &op.captures);
            }
        }
        _ => return false,
    }
    true
}

/// Leaves a block for `fields` of them in `s_i32_1`, or returns.
fn emit_block(em: &mut FnEmitter<'_, '_>, fields: usize) {
    let cap = FlatHeap::rounded_words(HEADER_WORDS + fields);
    push_ops(em, &[I::I32Const(i32::from(cap)), I::Call(FN_ALLOC)]);
    keep_block(em);
}

/// Keeps the address on the stack in `s_i32_1`, or returns after a bailout.
fn keep_block(em: &mut FnEmitter<'_, '_>) {
    push_ops(em, &[I::LocalTee(em.s_i32_1), I::I32Eqz]);
    em.push_if(BlockType::Empty);
    push_ops(em, &[I::I64Const(0), I::Return]);
    em.pop_end();
}

/// Makes an object of the locals `values`, whose address goes to `s_i32_1`.
fn emit_object(
    em: &mut FnEmitter<'_, '_>,
    kind: u8,
    flags: u8,
    aux: u32,
    meta: u16,
    values: &[u32],
) {
    emit_block(em, values.len());
    let cap = FlatHeap::rounded_words(HEADER_WORDS + values.len());
    emit_header(em, kind, flags, values.len());
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I64Const(pack_word1(aux, cap, meta).cast_signed()),
        I::I64Store(mem0(AUX, 3)),
    ]);
    emit_fields(em, values);
}

fn emit_header(em: &mut FnEmitter<'_, '_>, kind: u8, flags: u8, fields: usize) {
    let slots = u16::try_from(fields).expect("fields fit u16");
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I64Const(pack_word0(kind, flags, slots, 1).cast_signed()),
        I::I64Store(mem0(0, 3)),
    ]);
}

fn emit_fields(em: &mut FnEmitter<'_, '_>, values: &[u32]) {
    for (at, &value) in (0..).zip(values) {
        em.heap_store(&[
            I::LocalGet(em.s_i32_1),
            I::LocalGet(value),
            I::I64Store(mem0(FIRST_SLOT + 8 * at, 3)),
        ]);
    }
}

/// Sets `dst` to a pointer to the new object at `s_i32_1`.
fn set_pointer(em: &mut FnEmitter<'_, '_>, dst: usize) {
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Const(3),
            I::I32ShrU,
            I::I64ExtendI32U,
            I::I64Const(NEW_POINTER),
            I::I64Or,
        ],
    );
    set_slot(em, dst);
}

fn emit_constructor(em: &mut FnEmitter<'_, '_>, tag: TagId, ordinary: usize, values: &[u32]) {
    let flags = ordinary_flag(ordinary, values.len());
    let meta = u16::try_from(ordinary).expect("fields fit u16");
    emit_object(em, OBJ_TAGGED, flags, tag.raw(), meta, values);
}

const fn ordinary_flag(ordinary: usize, total: usize) -> u8 {
    if ordinary == total {
        OBJ_FLAG_ORDINARY_TAG
    } else {
        0
    }
}

/// Leaves a block for `fields` of them in `s_i32_1`, that of `token` if it can.
fn emit_reused(em: &mut FnEmitter<'_, '_>, token: usize, fields: usize) {
    let token = em.slot(token);
    refuse_aggregate(em, token);
    let cap = FlatHeap::rounded_words(HEADER_WORDS + fields);
    push_ops(
        em,
        &[
            I::LocalGet(token),
            I::I32Const(i32::from(cap)),
            I::Call(FN_REUSE),
        ],
    );
    keep_block(em);
}

/// Like [`emit_object`], in the block at `s_i32_1`, which keeps its size.
fn fill_reused(
    em: &mut FnEmitter<'_, '_>,
    kind: u8,
    flags: u8,
    aux: u32,
    meta: u16,
    values: &[u32],
) {
    emit_header(em, kind, flags, values.len());
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I32Const(aux.cast_signed()),
        I::I32Store(mem0(AUX, 2)),
    ]);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I32Const(i32::from(meta)),
        I::I32Store16(mem0(META, 1)),
    ]);
    emit_fields(em, values);
}

fn emit_reuse(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    token: usize,
    tag: usize,
    fields: &[usize],
    dicts: &[usize],
) {
    let name = em.ctx.bytecode.tags[tag].as_str();
    let tag = TagId::intern(name);
    let values: Vec<_> = fields.iter().chain(dicts).map(|&at| em.slot(at)).collect();
    if is_nominal(name, values.len()) {
        let token = em.slot(token);
        em.drop_value(token);
        emit_constant(em, dst, FlatVal::nominal(tag.raw()));
        return;
    }
    emit_reused(em, token, values.len());
    let flags = ordinary_flag(fields.len(), values.len());
    let meta = u16::try_from(fields.len()).expect("fields fit u16");
    fill_reused(em, OBJ_TAGGED, flags, tag.raw(), meta, &values);
    set_pointer(em, dst);
}

/// Bails out when the local `value` points to an aggregate, which is no
/// candidate for reuse.
fn refuse_aggregate(em: &mut FnEmitter<'_, '_>, value: u32) {
    em.f.instruction(&I::LocalGet(value));
    emit_has_tag(em, TAG_PTR);
    em.push_if(BlockType::Empty);
    address(&mut em.f, value);
    push_ops(
        em,
        &[
            I::I32Load8U(mem0(0, 0)),
            I::I32Const(i32::from(OBJ_AGGREGATE)),
            I::I32Eq,
        ],
    );
    bail_if(em);
    em.pop_end();
}

fn emit_closure(em: &mut FnEmitter<'_, '_>, dst: usize, code: usize, captures: &[usize]) {
    if captures.is_empty() {
        let code = u32::try_from(code).expect("code fits u32");
        emit_constant(em, dst, FlatVal::static_closure(code, UNKNOWN_TABLE_IDX));
        return;
    }
    let values: Vec<_> = captures.iter().map(|&at| em.slot(at)).collect();
    let code = em.ctx.bytecode.ir_codes[code];
    emit_object(em, OBJ_CLOSURE, 0, code, 0, &values);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::GlobalGet(GL_EXECUTION),
        I::I32Store16(mem0(META, 1)),
    ]);
    set_pointer(em, dst);
}

fn emit_update(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    object: usize,
    labels: &[String],
    values: &[usize],
) {
    let object = em.slot(object);
    em.f.instruction(&I::LocalGet(object));
    emit_expect_object(em, OBJ_RECORD);
    push_ops(em, &[I::LocalGet(object), I::Call(FN_UNIQUE)]);
    keep_block(em);
    let (field, old) = (em.s_i32_2, em.s_i64_0);
    for (label, &value) in labels.iter().zip(values) {
        emit_field_slot(em, FieldId::intern(label));
        push_ops(
            em,
            &[
                I::LocalTee(field),
                I::I64Load(mem0(FIRST_SLOT, 3)),
                I::LocalSet(old),
            ],
        );
        let value = em.slot(value);
        em.heap_store(&[
            I::LocalGet(field),
            I::LocalGet(value),
            I::I64Store(mem0(FIRST_SLOT, 3)),
        ]);
        em.drop_value(old);
    }
    set_pointer(em, dst);
}

/// Makes what `Instr::Match` gives: whether `pattern` matches, then the fields
/// it binds, ordered by their names.
fn emit_bindings(em: &mut FnEmitter<'_, '_>, dst: usize, object: usize, pattern: &Pat) {
    let mut bound = Vec::new();
    if let Pat::Con(_, fields) = pattern {
        for (at, field) in (0..).zip(fields) {
            if let Pat::Bind(name) = field {
                bound.push((name.as_str(), at));
            }
        }
        bound.sort_unstable();
    }
    let (field, value) = (em.s_i64_0, em.slot(object));
    emit_match(em, object, pattern);
    em.push_if(BlockType::Empty);
    emit_match_object(em, true, bound.len());
    for (at, (_, bound)) in (1..).zip(bound) {
        address(&mut em.f, value);
        push_ops(
            em,
            &[
                I::I64Load(mem0(FIRST_SLOT + 8 * bound, 3)),
                I::LocalSet(field),
            ],
        );
        em.dup_value(field);
        em.heap_store(&[
            I::LocalGet(em.s_i32_1),
            I::LocalGet(field),
            I::I64Store(mem0(FIRST_SLOT + 8 * at, 3)),
        ]);
    }
    em.push_else();
    emit_match_object(em, false, 0);
    em.pop_end();
    set_pointer(em, dst);
}

fn emit_match_object(em: &mut FnEmitter<'_, '_>, matches: bool, bound: usize) {
    let count = u16::try_from(1 + bound).expect("fields fit u16");
    let cap = FlatHeap::rounded_words(HEADER_WORDS + 1 + bound);
    emit_block(em, 1 + bound);
    emit_header(em, OBJ_TAGGED, OBJ_FLAG_ORDINARY_TAG, 1 + bound);
    let rest = pack_word1(TAG_MATCH.raw(), cap, count);
    for (at, word) in [(AUX, rest), (FIRST_SLOT, FlatVal::from_bool(matches).raw())] {
        em.heap_store(&[
            I::LocalGet(em.s_i32_1),
            I::I64Const(word.cast_signed()),
            I::I64Store(mem0(at, 3)),
        ]);
    }
}

/// Leaves whether the item at `index` of `list` is there, with the list in
/// `s_i64_0` and the address of the item, short of a header, in `s_i32_1`.
fn emit_find_item(em: &mut FnEmitter<'_, '_>, index: usize, list: usize) {
    let (index, value) = (em.slot(index), em.slot(list));
    em.f.instruction(&I::LocalGet(index));
    emit_has_tag(em, TAG_INT);
    em.f.instruction(&I::I32Eqz);
    bail_if(em);
    emit_list_view(em, list);
    push_ops(
        em,
        &[
            I::LocalGet(value),
            I::LocalSet(em.s_i64_0),
            I::LocalGet(em.s_i32_1),
            I::LocalGet(em.s_i32_2),
            I::LocalGet(index),
            I::I32WrapI64,
            I::I32Add,
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(em.s_i32_1),
            // no list has 2^31 items, so this also refuses a negative index
            I::LocalGet(index),
            I::I32WrapI64,
            I::LocalGet(em.s_i32_3),
            I::I32LtU,
        ],
    );
}

/// `List.get`, with the option it makes.
pub(super) fn emit_list_get(em: &mut FnEmitter<'_, '_>, dst: usize, index: usize, list: usize) {
    let (kept, item) = (em.s_i64_0, em.s_i64_1);
    emit_find_item(em, index, list);
    em.push_if(BlockType::Empty);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(item),
        ],
    );
    em.dup_value(item);
    emit_constructor(em, TAG_SOME, 1, &[item]);
    set_pointer(em, dst);
    em.push_else();
    emit_constant(em, dst, FlatVal::nominal(TAG_NONE.raw()));
    em.pop_end();
    em.drop_value(kept);
}

/// The test of `Instr::ListGetBranch`, which leaves whether the item is there
/// and puts it into `dst`.
pub(super) fn emit_list_find(
    em: &mut FnEmitter<'_, '_>,
    dst: Option<usize>,
    index: usize,
    list: usize,
) {
    let kept = em.s_i64_0;
    emit_find_item(em, index, list);
    let found = em.s_i32_2;
    em.f.instruction(&I::LocalTee(found));
    em.push_if(BlockType::Empty);
    if let Some(dst) = dst {
        push_ops(
            em,
            &[I::LocalGet(em.s_i32_1), I::I64Load(mem0(FIRST_SLOT, 3))],
        );
        set_slot(em, dst);
        let item = em.slot(dst);
        em.dup_value(item);
    }
    em.pop_end();
    em.drop_value(kept);
    em.f.instruction(&I::LocalGet(found));
}
