//! Code that makes objects in the VM heap and takes them apart.

use flick_core::ir::BinOp;
use flick_core::ir::memory::{FloatIntrinsic, Intrinsic, ValueRep};
use flick_vm_core::flat::{
    FieldId, FlatVal, HEADER_WORDS, OBJ_AGGREGATE, OBJ_CLOSURE, OBJ_RECORD, TAG_LIST, TAG_NONE,
    TAG_SOME, TagId, UNKNOWN_TABLE_IDX, block_size, pack_word0, pack_word1, tagged_header,
    word1_aux_id, word1_meta,
};
use wasm_encoder::{BlockType, Instruction as I};

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{GL_EXECUTION, mem0};
use super::super::layout::{TAG_INT, TAG_PTR};
use super::counts::{NEW_POINTER, address};
use super::dictionaries::{self, emit_dictionary};
use super::emit::{
    AUX, FIRST_SLOT, META, bail_if, emit_constant, emit_expect_object, emit_field_index,
    emit_has_tag, emit_view_of, push_field, set_slot,
};
use super::flat_items::emit_read_item;
use super::found_items::emit_go_on;
use super::joins::emit_append;
use super::literals::emit_literal;
use super::pattern_facts::is_covered;
use super::patterns::emit_bindings;
use super::strings::{self, emit_join, emit_number, emit_return_after_bailout, emit_show};
use super::texts::op;
use super::{
    FN_ALLOC, FN_FLATTEN, FN_REUSE, FN_UNIQUE, MOST_FIELDS, bigs, builds, callbacks, reads, sorts,
    wide,
};
use crate::flat_tables::compile_record_names;
use crate::opcode::{Instr, Prepared as EnginePrepared, ValueSource};

/// Whether `instr` makes an object, which the code here can do.
pub(super) fn makes_object(bytecode: &EnginePrepared, instr: &Instr) -> bool {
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
            count <= MOST_FIELDS && !is_nominal(&bytecode.tags[*tag], count)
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
        Instr::Update { .. }
        | Instr::ListCb { .. }
        | Instr::ListSortBy { .. }
        | Instr::Binary {
            op: BinOp::ListConcat,
            ..
        }
        | Instr::Compute {
            op: BinOp::ListConcat,
            left: ValueSource::Slot(_),
            right: ValueSource::Slot(_),
            ..
        } => true,
        Instr::Primitive { kind, .. } if builds::is_covered(*kind) || wide::is_show(*kind) => true,
        Instr::Dictionary { entries, .. } => dictionaries::is_covered(bytecode, entries),
        Instr::Match { pattern, .. } => is_covered(pattern),
        _ => {
            strings::makes_string(instr)
                || reads::makes_object(instr)
                || wide::makes_wide(instr)
                || bigs::makes_big(instr)
        }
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
                set_constructed(em, *dst, tag, &values);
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
            if em.counts() {
                push_ops(em, &[I::LocalGet(object), I::Call(super::FN_EMPTY)]);
            } else {
                // the block belongs to the caller, and the module may not have the helper
                let token = FlatVal::REUSE_NULL.raw().cast_signed();
                em.f.instruction(&I::I64Const(token));
            }
            set_slot(em, *dst);
        }
        Instr::Record { dst, fields, .. } => {
            let names: Vec<_> = fields.iter().map(|(name, _)| name.as_str()).collect();
            let shape = compile_record_names(&names).raw_shape;
            let values: Vec<_> = fields.iter().map(|&(_, at)| em.slot(at)).collect();
            emit_object(em, OBJ_RECORD, shape.raw(), &values);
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
            let header = object_header(OBJ_RECORD, spec.shape.raw(), values.len());
            fill_reused(em, header, &values);
            set_pointer(em, *dst);
        }
        Instr::Update {
            dst,
            object,
            labels,
            values,
        } => emit_update(em, *dst, *object, labels, values),
        Instr::Dictionary { dst, entries } => emit_dictionary(em, *dst, entries),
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
        _ => return emit_text_or_list(em, instr),
    }
    true
}

/// Emits `instr` if it is one on strings or lists.
fn emit_text_or_list(em: &mut FnEmitter<'_, '_>, instr: &Instr) -> bool {
    match instr {
        Instr::String { dst, value } => emit_literal(em, *dst, op::LITERAL, value),
        Instr::HostIntrinsic {
            dst,
            kind: Intrinsic::Show,
            src,
        } => emit_show(em, *dst, *src),
        Instr::Primitive { dst, kind, args } if wide::is_show(*kind) => {
            emit_show(em, *dst, args[0]);
        }
        Instr::Primitive {
            dst,
            kind: Intrinsic::Float(FloatIntrinsic::ToString),
            args,
        } => emit_number(em, *dst, args[0]),
        Instr::Binary {
            dst,
            op: BinOp::Concat,
            left,
            right,
        }
        | Instr::Compute {
            dst,
            op: BinOp::Concat,
            left: ValueSource::Slot(left),
            right: ValueSource::Slot(right),
        } => emit_join(em, *dst, *left, *right),
        Instr::Binary {
            dst,
            op: BinOp::ListConcat,
            left,
            right,
        }
        | Instr::Compute {
            dst,
            op: BinOp::ListConcat,
            left: ValueSource::Slot(left),
            right: ValueSource::Slot(right),
        } => emit_append(em, *dst, *left, *right),
        Instr::ListCb { dst, op, args } => callbacks::emit(em, *dst, *op, args),
        Instr::ListSortBy { dst, cmp, list } => sorts::emit(em, *dst, *cmp, *list),
        Instr::StringPredicate {
            dst,
            kind,
            needle,
            subject,
        } => strings::emit_test(em, *dst, *kind, *needle, *subject),
        Instr::Primitive { dst, kind, args } if builds::is_covered(*kind) => {
            builds::emit(em, *dst, *kind, args);
        }
        _ => return false,
    }
    true
}

/// Leaves a block for `fields` of them in `s_i32_1`, or returns.
pub(super) fn emit_block(em: &mut FnEmitter<'_, '_>, fields: usize) {
    let is_clean = em.f.is_clean;
    push_ops(em, &[push_block_size(fields), I::Call(FN_ALLOC)]);
    // without a block nothing changed
    em.f.is_clean = is_clean;
    keep_block(em);
}

/// Leaves the size of a block for `fields`.
fn push_block_size(fields: usize) -> I<'static> {
    let words = i32::try_from(block_size(HEADER_WORDS + fields)).expect("the size of a block");
    I::I32Const(words)
}

/// Keeps the address on the stack in `s_i32_1`, or returns after a bailout.
pub(super) fn keep_block(em: &mut FnEmitter<'_, '_>) {
    push_ops(em, &[I::LocalTee(em.s_i32_1), I::I32Eqz]);
    bail_if(em);
    em.f.is_clean = false;
}

/// Makes an object of the locals `values`, whose address goes to `s_i32_1`.
pub(super) fn emit_object(em: &mut FnEmitter<'_, '_>, kind: u8, aux: u32, values: &[u32]) {
    emit_filled(em, object_header(kind, aux, values.len()), values);
}

fn object_header(kind: u8, aux: u32, fields: usize) -> [u64; 2] {
    let slots = u16::try_from(fields).expect("fields fit u16");
    let cap = block_size(HEADER_WORDS + fields);
    [pack_word0(kind, 0, slots, 1), pack_word1(aux, cap, 0)]
}

/// Makes an object with this header of the locals `values`, whose address goes
/// to `s_i32_1`.
fn emit_filled(em: &mut FnEmitter<'_, '_>, header: [u64; 2], values: &[u32]) {
    emit_block(em, values.len());
    for (at, word) in [(0, header[0]), (AUX, header[1])] {
        em.heap_store(&[
            I::LocalGet(em.s_i32_1),
            I::I64Const(word.cast_signed()),
            I::I64Store(mem0(at, 3)),
        ]);
    }
    emit_fields(em, values);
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
pub(super) fn set_pointer(em: &mut FnEmitter<'_, '_>, dst: usize) {
    push_pointer(em);
    set_slot(em, dst);
}

pub(super) fn push_pointer(em: &mut FnEmitter<'_, '_>) {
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
}

/// Makes a constructor of the locals `values`, the first `ordinary` of which are
/// its fields. Its address goes to `s_i32_1`.
pub(super) fn emit_constructor(
    em: &mut FnEmitter<'_, '_>,
    tag: TagId,
    ordinary: usize,
    values: &[u32],
) {
    let header = constructor_header(tag, ordinary, values.len());
    emit_filled(em, header, values);
}

fn constructor_header(tag: TagId, ordinary: usize, total: usize) -> [u64; 2] {
    let cap = block_size(HEADER_WORDS + total);
    tagged_header(tag, ordinary, total, cap).expect("a header counts the fields")
}

/// Leaves a block for `fields` of them in `s_i32_1`, that of `token` if it can.
fn emit_reused(em: &mut FnEmitter<'_, '_>, token: usize, fields: usize) {
    let token = em.slot(token);
    refuse_aggregate(em, token);
    push_ops(
        em,
        &[
            I::LocalGet(token),
            push_block_size(fields),
            I::Call(FN_REUSE),
        ],
    );
    keep_block(em);
}

/// Like [`emit_filled`], in the block at `s_i32_1`, which keeps its size.
fn fill_reused(em: &mut FnEmitter<'_, '_>, header: [u64; 2], values: &[u32]) {
    let [w0, w1] = header;
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I64Const(w0.cast_signed()),
        I::I64Store(mem0(0, 3)),
    ]);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I32Const(word1_aux_id(w1).cast_signed()),
        I::I32Store(mem0(AUX, 2)),
    ]);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I32Const(i32::from(word1_meta(w1))),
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
    let header = constructor_header(tag, fields.len(), values.len());
    fill_reused(em, header, &values);
    set_constructed(em, dst, tag, &values);
}

/// Sets `dst` to a pointer to the new object at `s_i32_1`, which was made of
/// `values`. A list gets the layout for its items.
fn set_constructed(em: &mut FnEmitter<'_, '_>, dst: usize, tag: TagId, values: &[u32]) {
    set_pointer(em, dst);
    if tag != TAG_LIST || values.is_empty() {
        return;
    }
    push_ops(
        em,
        &[I::LocalGet(em.s_i32_1), I::I64Load(mem0(FIRST_SLOT, 3))],
    );
    emit_has_tag(em, TAG_PTR);
    em.push_if(BlockType::Empty);
    push_ops(em, &[I::LocalGet(em.slot(dst)), I::Call(FN_FLATTEN)]);
    set_slot(em, dst);
    emit_return_after_bailout(em);
    em.pop_end();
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
    // a closure in one block has 16 bits for the execution
    push_ops(
        em,
        &[I::GlobalGet(GL_EXECUTION), I::I32Const(0xffff), I::I32GtU],
    );
    bail_if(em);
    let values: Vec<_> = captures.iter().map(|&at| em.slot(at)).collect();
    let code = em.ctx.bytecode.ir_codes[code];
    emit_object(em, OBJ_CLOSURE, code, &values);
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
    emit_set_fields(em, em.s_i32_1, labels, values);
    set_pointer(em, dst);
}

/// Replaces the fields `labels` of the record at `record`, which nothing else has.
/// The record has the header at `s_i32_1`.
pub(super) fn emit_set_fields(
    em: &mut FnEmitter<'_, '_>,
    record: u32,
    labels: &[String],
    values: &[usize],
) {
    let (field, old) = (em.s_i32_2, em.s_i64_0);
    for (label, &value) in labels.iter().zip(values) {
        emit_field_index(em, FieldId::intern(label));
        push_field(em, record);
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
}

/// Leaves whether the item at `index` of `list` is there, for [`emit_read_item`], with
/// the list in `s_i64_0`.
fn emit_find_item(em: &mut FnEmitter<'_, '_>, index: usize, list: usize) {
    let (index, value) = (em.slot(index), em.slot(list));
    em.f.instruction(&I::LocalGet(index));
    emit_has_tag(em, TAG_INT);
    em.f.instruction(&I::I32Eqz);
    bail_if(em);
    em.f.instruction(&I::LocalGet(value));
    emit_view_of(em);
    push_ops(
        em,
        &[
            I::LocalGet(value),
            I::LocalSet(em.s_i64_0),
            I::LocalGet(em.s_i32_2),
            I::LocalGet(index),
            I::I32WrapI64,
            I::I32Add,
            I::LocalSet(em.s_i32_2),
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
    emit_read_item(em, item);
    emit_constructor(em, TAG_SOME, 1, &[item]);
    set_pointer(em, dst);
    em.push_else();
    emit_constant(em, dst, FlatVal::nominal(TAG_NONE.raw()));
    em.pop_end();
    em.drop_value(kept);
}

/// Emits `Instr::ListGetBranch`.
pub(super) fn emit_list_find(
    em: &mut FnEmitter<'_, '_>,
    dst: Option<usize>,
    (index, list): (usize, usize),
    (some_pc, none_pc): (usize, usize),
) {
    let kept = em.s_i64_0;
    emit_find_item(em, index, list);
    em.push_if(BlockType::Empty);
    let is_clean = em.f.is_clean;
    if let Some(dst) = dst {
        emit_go_on(em, some_pc, dst, kept);
    } else {
        em.drop_value(kept);
        em.go_to(some_pc);
    }
    em.push_else();
    em.f.is_clean = is_clean;
    em.drop_value(kept);
    em.go_to(none_pc);
    em.pop_end();
}
