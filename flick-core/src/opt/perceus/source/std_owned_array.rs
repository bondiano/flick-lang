//! Lowering of `OwnedArray` disjoint owned ranges and slices (`#1305`) onto
//! VM `LocalArray` and `Ref` cells.
//!
//! Representation:
//! - Both `OwnedArray a` and `Slice s a` are 4-tuples
//!   `(backing_token, local_array, start, end)` where `backing_token` is a
//!   `Ref Unit` cell (identity checked via `Intrinsic::RefSame`) and
//!   `local_array` is a VM `LocalArray` reused in place across `split_at` and
//!   `join` without copying elements.

use flick_ir::memory::{ListIntrinsic, LocalArrayIntrinsic};
use flick_ir::{Arith, BinOp, Foreign, ForeignMode, Lit, Num};

use super::lazy_scope::has_standard_shape;
use super::{
    Code, Intrinsic, Local, Lower, LowerError, Operation, Span, SpannedBlock, SpannedFunction,
    ValueRep,
};

#[derive(Clone, Copy)]
enum OwnedArrayOp {
    Make,
    FromList,
    Length,
    Range,
    BackingId,
    SameBacking,
    Get,
    Set,
    Swap,
    SplitAt,
    Join,
    IntoList,
    AsSlice,
    SliceLength,
    SliceOffset,
    SliceBackingId,
    SliceGet,
    SliceSet,
    SliceSwap,
    SliceToList,
}

impl Lower<'_> {
    /// Emits a zero-closure saturated `OwnedArray.Core.raw_slice_length`.
    pub(super) fn emit_saturated_owned_slice_length(
        &self,
        slice: Local,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        handle_len(slice, self.atomic_tuple_rep(), block, span)
    }

    /// Emits a zero-closure saturated `OwnedArray.Core.raw_slice_get`.
    pub(super) fn emit_saturated_owned_slice_get(
        &self,
        slice: Local,
        index: Local,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        handle_load(slice, index, self.atomic_tuple_rep(), block, span)
    }

    pub(super) fn std_owned_array_foreign(
        &mut self,
        value: &Foreign,
        span: Span,
        block: &mut Code,
    ) -> Option<Result<Local, LowerError>> {
        if value.binding.from() != Some("flick:rt")
            || value.dicts != 0
            || !has_standard_shape(value)
        {
            return None;
        }
        let name = value.binding.export_name().unwrap_or("");
        let (op, arity) = match (name, value.mode, value.arity) {
            ("ownedArrayMake", ForeignMode::Sync, 2) => (OwnedArrayOp::Make, 2),
            ("ownedArrayFromList", ForeignMode::Sync, 1) => (OwnedArrayOp::FromList, 1),
            ("ownedArrayLength", ForeignMode::Pure | ForeignMode::Sync, 1) => {
                (OwnedArrayOp::Length, 1)
            }
            ("ownedArrayRange", ForeignMode::Pure, 1) => (OwnedArrayOp::Range, 1),
            ("ownedArrayBackingId", ForeignMode::Pure, 1) => (OwnedArrayOp::BackingId, 1),
            ("ownedArraySameBacking", ForeignMode::Pure, 2) => (OwnedArrayOp::SameBacking, 2),
            ("ownedArrayGet", ForeignMode::Sync, 2) => (OwnedArrayOp::Get, 2),
            ("ownedArraySet", ForeignMode::Sync, 3) => (OwnedArrayOp::Set, 3),
            ("ownedArraySwap", ForeignMode::Sync, 3) => (OwnedArrayOp::Swap, 3),
            ("ownedArraySplitAt", ForeignMode::Pure, 2) => (OwnedArrayOp::SplitAt, 2),
            ("ownedArrayJoin", ForeignMode::Pure, 2) => (OwnedArrayOp::Join, 2),
            ("ownedArrayIntoList", ForeignMode::Sync, 1) => (OwnedArrayOp::IntoList, 1),
            ("ownedArrayAsSlice", ForeignMode::Sync, 1) => (OwnedArrayOp::AsSlice, 1),
            ("ownedArraySliceLength", ForeignMode::Sync, 1) => (OwnedArrayOp::SliceLength, 1),
            ("ownedArraySliceOffset", ForeignMode::Sync, 1) => (OwnedArrayOp::SliceOffset, 1),
            ("ownedArraySliceBackingId", ForeignMode::Sync, 1) => (OwnedArrayOp::SliceBackingId, 1),
            ("ownedArraySliceGet", ForeignMode::Sync, 2) => (OwnedArrayOp::SliceGet, 2),
            ("ownedArraySliceSet", ForeignMode::Sync, 3) => (OwnedArrayOp::SliceSet, 3),
            ("ownedArraySliceSwap", ForeignMode::Sync, 3) => (OwnedArrayOp::SliceSwap, 3),
            ("ownedArraySliceToList", ForeignMode::Sync, 1) => (OwnedArrayOp::SliceToList, 1),
            _ => return None,
        };
        Some(self.owned_array_curried(op, arity, vec![], block, span))
    }

    fn owned_array_curried(
        &mut self,
        op: OwnedArrayOp,
        total: usize,
        collected: Vec<Local>,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        if collected.len() == total {
            return self.emit_owned_array_op(op, &collected, block, span);
        }
        let code = self.reserve(span)?;
        let mut function = Code::new(vec![0, 1]);
        let mut inside = Vec::with_capacity(collected.len() + 1);
        for field in 0..collected.len() {
            inside.push(function.emit(
                Operation::Project {
                    object: 0,
                    field,
                    rep: ValueRep::Cell,
                },
                span,
            )?);
        }
        inside.push(1);
        let result = self.owned_array_curried(op, total, inside, &mut function, span)?;
        self.finish(code, &function.finish(result))?;
        block.emit(
            Operation::Closure {
                code,
                captures: collected,
            },
            span,
        )
    }

    fn emit_owned_array_op(
        &mut self,
        op: OwnedArrayOp,
        args: &[Local],
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let rep = self.atomic_tuple_rep();
        match op {
            OwnedArrayOp::Make => self.emit_owned_array_make(args[0], args[1], block, span),
            OwnedArrayOp::FromList => self.emit_owned_array_from_list(args[0], block, span),
            OwnedArrayOp::Length => {
                let len = handle_len(args[0], rep, block, span)?;
                self.emit_atomic_tuple(vec![len, args[0]], block, span)
            }
            OwnedArrayOp::Range => {
                let start = proj(block, args[0], 2, rep, span)?;
                let end = proj(block, args[0], 3, rep, span)?;
                let span_pair = self.emit_atomic_tuple(vec![start, end], block, span)?;
                self.emit_atomic_tuple(vec![span_pair, args[0]], block, span)
            }
            OwnedArrayOp::BackingId => {
                let tok = proj(block, args[0], 0, rep, span)?;
                self.emit_atomic_tuple(vec![tok, args[0]], block, span)
            }
            OwnedArrayOp::SameBacking => block.emit(
                Operation::Intrinsic {
                    kind: Intrinsic::RefSame,
                    args: vec![args[0], args[1]],
                },
                span,
            ),
            OwnedArrayOp::Get => {
                let val = handle_load(args[0], args[1], rep, block, span)?;
                self.emit_atomic_tuple(vec![val, args[0]], block, span)
            }
            OwnedArrayOp::Set => {
                handle_store(args[0], args[1], args[2], rep, block, span)?;
                Ok(args[0])
            }
            OwnedArrayOp::Swap => {
                let old = handle_load(args[0], args[1], rep, block, span)?;
                handle_store(args[0], args[1], args[2], rep, block, span)?;
                self.emit_atomic_tuple(vec![old, args[0]], block, span)
            }
            OwnedArrayOp::SplitAt => {
                self.emit_owned_array_split(args[0], args[1], rep, block, span)
            }
            OwnedArrayOp::Join => self.emit_owned_array_join(args[0], args[1], rep, block, span),
            OwnedArrayOp::IntoList | OwnedArrayOp::SliceToList => {
                handle_to_list(args[0], rep, block, span)
            }
            OwnedArrayOp::AsSlice => self.emit_atomic_tuple(vec![args[0], args[0]], block, span),
            OwnedArrayOp::SliceLength => handle_len(args[0], rep, block, span),
            OwnedArrayOp::SliceOffset => proj(block, args[0], 2, rep, span),
            OwnedArrayOp::SliceBackingId => proj(block, args[0], 0, rep, span),
            OwnedArrayOp::SliceGet => handle_load(args[0], args[1], rep, block, span),
            OwnedArrayOp::SliceSet => handle_store(args[0], args[1], args[2], rep, block, span),
            OwnedArrayOp::SliceSwap => {
                let old = handle_load(args[0], args[1], rep, block, span)?;
                handle_store(args[0], args[1], args[2], rep, block, span)?;
                Ok(old)
            }
        }
    }

    fn emit_owned_array_make(
        &self,
        n: Local,
        item: Local,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let unit = block.emit(Operation::Literal(Lit::Unit), span)?;
        let tok = block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::RefMake,
                args: vec![unit],
            },
            span,
        )?;
        let arr = block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::LocalArray(LocalArrayIntrinsic::Make),
                args: vec![n, item],
            },
            span,
        )?;
        let zero = block.emit(Operation::Literal(Lit::Int(0)), span)?;
        self.emit_atomic_tuple(vec![tok, arr, zero, n], block, span)
    }

    fn emit_owned_array_from_list(
        &self,
        xs: Local,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let unit = block.emit(Operation::Literal(Lit::Unit), span)?;
        let tok = block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::RefMake,
                args: vec![unit],
            },
            span,
        )?;
        let arr = block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::LocalArray(LocalArrayIntrinsic::FromList),
                args: vec![xs],
            },
            span,
        )?;
        let len = block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::LocalArray(LocalArrayIntrinsic::Length),
                args: vec![arr],
            },
            span,
        )?;
        let zero = block.emit(Operation::Literal(Lit::Int(0)), span)?;
        self.emit_atomic_tuple(vec![tok, arr, zero, len], block, span)
    }

    fn emit_owned_array_split(
        &self,
        handle: Local,
        mid: Local,
        rep: ValueRep,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let tok = proj(block, handle, 0, rep, span)?;
        let arr = proj(block, handle, 1, rep, span)?;
        let start = proj(block, handle, 2, rep, span)?;
        let end = proj(block, handle, 3, rep, span)?;
        let cut = block.emit(
            Operation::Binary {
                op: BinOp::Arith(Arith::Add, Num::Int),
                left: start,
                right: mid,
            },
            span,
        )?;
        let left = self.emit_atomic_tuple(vec![tok, arr, start, cut], block, span)?;
        let right = self.emit_atomic_tuple(vec![tok, arr, cut, end], block, span)?;
        self.emit_atomic_tuple(vec![left, right], block, span)
    }

    fn emit_owned_array_join(
        &mut self,
        left: Local,
        right: Local,
        rep: ValueRep,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let code = self.reserve(span)?;
        let mut f = Code::new(vec![0, 1]);
        let l = proj(&mut f, 0, 0, ValueRep::Cell, span)?;
        let r = proj(&mut f, 0, 1, ValueRep::Cell, span)?;
        let l_tok = proj(&mut f, l, 0, rep, span)?;
        let l_arr = proj(&mut f, l, 1, rep, span)?;
        let l_start = proj(&mut f, l, 2, rep, span)?;
        let l_end = proj(&mut f, l, 3, rep, span)?;
        let r_tok = proj(&mut f, r, 0, rep, span)?;
        let r_start = proj(&mut f, r, 2, rep, span)?;
        let r_end = proj(&mut f, r, 3, rep, span)?;
        let same_tok = f.emit(
            Operation::Intrinsic {
                kind: Intrinsic::RefSame,
                args: vec![l_tok, r_tok],
            },
            span,
        )?;
        let same_block = self.emit_join_same_backing(
            &f,
            (l, r, l_tok, l_arr, l_start, l_end, r_start, r_end),
            span,
        )?;
        let unrelated_block = self.emit_join_err(&f, 1, l, r, span)?;
        let params = f.params.clone();
        let body = f.branch(same_tok, same_block, unrelated_block);
        self.finish(code, &SpannedFunction { params, body })?;
        let closure = block.emit(
            Operation::Closure {
                code,
                captures: vec![left, right],
            },
            span,
        )?;
        let unit = block.emit(Operation::Literal(Lit::Unit), span)?;
        block.emit(
            Operation::Apply {
                function: closure,
                argument: unit,
            },
            span,
        )
    }

    fn emit_join_same_backing(
        &self,
        parent: &Code,
        vals: (Local, Local, Local, Local, Local, Local, Local, Local),
        span: Span,
    ) -> Result<SpannedBlock, LowerError> {
        let (l, r, l_tok, l_arr, l_start, l_end, r_start, r_end) = vals;
        let mut s = parent.successor();
        let adj = s.emit(
            Operation::Binary {
                op: BinOp::Eq,
                left: l_end,
                right: r_start,
            },
            span,
        )?;
        let mut ok = s.successor();
        let joined = self.emit_atomic_tuple(vec![l_tok, l_arr, l_start, r_end], &mut ok, span)?;
        let z = ok.emit(Operation::Literal(Lit::Int(0)), span)?;
        let ok_res = self.emit_atomic_tuple(vec![z, joined, r], &mut ok, span)?;
        let ok_block = ok.finish(ok_res).body;

        let mut non_adj = s.successor();
        let reord = non_adj.emit(
            Operation::Binary {
                op: BinOp::Eq,
                left: r_end,
                right: l_start,
            },
            span,
        )?;
        let reord_block = self.emit_join_err(&non_adj, 2, l, r, span)?;
        let mut check_ov = non_adj.successor();
        let ov1 = check_ov.emit(
            Operation::Binary {
                op: BinOp::Lt,
                left: l_start,
                right: r_end,
            },
            span,
        )?;
        let mut check_ov2 = check_ov.successor();
        let ov2 = check_ov2.emit(
            Operation::Binary {
                op: BinOp::Lt,
                left: r_start,
                right: l_end,
            },
            span,
        )?;
        let overlap_block = self.emit_join_err(&check_ov2, 3, l, r, span)?;
        let gap_block1 = self.emit_join_err(&check_ov2, 4, l, r, span)?;
        let inner_overlap = check_ov2.branch(ov2, overlap_block, gap_block1);
        let gap_block2 = self.emit_join_err(&check_ov, 4, l, r, span)?;
        let outer_overlap = check_ov.branch(ov1, inner_overlap, gap_block2);
        let non_adj_block = non_adj.branch(reord, reord_block, outer_overlap);
        Ok(s.branch(adj, ok_block, non_adj_block))
    }

    fn emit_join_err(
        &self,
        parent: &Code,
        code: i32,
        left: Local,
        right: Local,
        span: Span,
    ) -> Result<SpannedBlock, LowerError> {
        let mut err = parent.successor();
        let c = err.emit(Operation::Literal(Lit::Int(code)), span)?;
        let out = self.emit_atomic_tuple(vec![c, left, right], &mut err, span)?;
        Ok(err.finish(out).body)
    }
}

fn handle_len(
    handle: Local,
    rep: ValueRep,
    block: &mut Code,
    span: Span,
) -> Result<Local, LowerError> {
    let start = proj(block, handle, 2, rep, span)?;
    let end = proj(block, handle, 3, rep, span)?;
    block.emit(
        Operation::Binary {
            op: BinOp::Arith(Arith::Sub, Num::Int),
            left: end,
            right: start,
        },
        span,
    )
}

fn handle_load(
    handle: Local,
    index: Local,
    rep: ValueRep,
    block: &mut Code,
    span: Span,
) -> Result<Local, LowerError> {
    let arr = proj(block, handle, 1, rep, span)?;
    let start = proj(block, handle, 2, rep, span)?;
    let abs = block.emit(
        Operation::Binary {
            op: BinOp::Arith(Arith::Add, Num::Int),
            left: start,
            right: index,
        },
        span,
    )?;
    block.emit(
        Operation::Intrinsic {
            kind: Intrinsic::LocalArray(LocalArrayIntrinsic::Load),
            args: vec![arr, abs],
        },
        span,
    )
}

fn handle_store(
    handle: Local,
    index: Local,
    value: Local,
    rep: ValueRep,
    block: &mut Code,
    span: Span,
) -> Result<Local, LowerError> {
    let arr = proj(block, handle, 1, rep, span)?;
    let start = proj(block, handle, 2, rep, span)?;
    let abs = block.emit(
        Operation::Binary {
            op: BinOp::Arith(Arith::Add, Num::Int),
            left: start,
            right: index,
        },
        span,
    )?;
    block.emit(
        Operation::Intrinsic {
            kind: Intrinsic::LocalArray(LocalArrayIntrinsic::Store),
            args: vec![arr, abs, value],
        },
        span,
    )
}

fn handle_to_list(
    handle: Local,
    rep: ValueRep,
    block: &mut Code,
    span: Span,
) -> Result<Local, LowerError> {
    let arr = proj(block, handle, 1, rep, span)?;
    let start = proj(block, handle, 2, rep, span)?;
    let end = proj(block, handle, 3, rep, span)?;
    let full = block.emit(
        Operation::Intrinsic {
            kind: Intrinsic::LocalArray(LocalArrayIntrinsic::ToList),
            args: vec![arr],
        },
        span,
    )?;
    block.emit(
        Operation::Intrinsic {
            kind: Intrinsic::List(ListIntrinsic::Slice),
            args: vec![start, end, full],
        },
        span,
    )
}

fn proj(
    code: &mut Code,
    object: Local,
    field: usize,
    rep: ValueRep,
    span: Span,
) -> Result<Local, LowerError> {
    code.emit(Operation::Project { object, field, rep }, span)
}
