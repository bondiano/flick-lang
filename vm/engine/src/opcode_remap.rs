//! Exhaustive register-slot and PC-target cloning remapper for [`Instr`].
//!
//! Uses an exhaustive macro-expanded `match` over every [`Instr`] variant with
//! no wildcard arm so adding an instruction without defining its remapping is a
//! hard compile error.

use super::opcode::{
    ClosureSpecOp, CompiledHandlerOp, DirectCallOp, Instr, TryCallOp, ValueSource,
};

fn remap_source(vs: ValueSource, map_slot: &dyn Fn(usize) -> usize) -> ValueSource {
    match vs {
        ValueSource::Slot(s) => ValueSource::Slot(map_slot(s)),
        ValueSource::Cell(c) => ValueSource::Cell(map_slot(c)),
        ValueSource::Immediate(imm) => ValueSource::Immediate(imm),
    }
}

fn map_slots(slots: &[usize], map_slot: &dyn Fn(usize) -> usize) -> Vec<usize> {
    slots.iter().map(|&s| map_slot(s)).collect()
}

fn map_named(
    fields: &[(String, usize)],
    map_slot: &dyn Fn(usize) -> usize,
) -> Vec<(String, usize)> {
    fields
        .iter()
        .map(|(k, s)| (k.clone(), map_slot(*s)))
        .collect()
}

macro_rules! remap_instr {
    (
        $self:expr, $ms:expr, $mp:expr,
        slots_only { $( $so_var:ident { $( $so_f:ident ),+ } ),+ $(,)? }
        copy_fields { $( $(#[$cf_meta:meta])* $cf_var:ident { slot: [ $( $cf_s:ident ),* ], copy: [ $( $cf_c:ident ),* ], clone: [ $( $cf_k:ident ),* ], vec: [ $( $cf_v:ident ),* ], opt: [ $( $cf_o:ident ),* ] } ),+ $(,)? }
        custom { $( $pat:pat => $body:expr ),+ $(,)? }
    ) => {
        match $self {
            $(
                Instr::$so_var { $( $so_f ),+ } => Instr::$so_var { $( $so_f: ($ms)(*$so_f) ),+ },
            )+
            $(
                $(#[$cf_meta])*
                Instr::$cf_var { $( $cf_s, )* $( $cf_c, )* $( $cf_k, )* $( $cf_v, )* $( $cf_o, )* } => {
                    Instr::$cf_var {
                        $( $cf_s: ($ms)(*$cf_s), )*
                        $( $cf_c: *$cf_c, )*
                        $( $cf_k: $cf_k.clone(), )*
                        $( $cf_v: map_slots($cf_v, $ms), )*
                        $( $cf_o: $cf_o.map($ms), )*
                    }
                }
            )+
            $( $pat => $body, )+
        }
    };
}

impl Instr {
    /// Clones this instruction while remapping every read/write register slot
    /// through `map_slot` and every intra-function PC target through `map_pc`.
    ///
    /// Leaves [`Instr::ClosureSpec`]'s `hit_pc` at `0` when it is the no-skip sentinel.
    #[must_use]
    pub fn remap_slots_and_pcs(
        &self,
        map_slot: impl Fn(usize) -> usize,
        map_pc: impl Fn(usize) -> usize,
    ) -> Self {
        self.remap_slots_and_pcs_dyn(&map_slot, &map_pc)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive remap over every Instr variant"
    )]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    fn remap_slots_and_pcs_dyn(
        &self,
        ms: &dyn Fn(usize) -> usize,
        mp: &dyn Fn(usize) -> usize,
    ) -> Self {
        remap_instr!(
            self, ms, mp,
            slots_only {
                ReadOwnerEvidence { dst },
                Dup { src, dst },
                Drop { src },
                Not { dst, src },
                DropReuse { dst, object },
                UnboxBorrow { dst, object },
                UnboxConsume { dst, object },
                Apply { dst, function, argument },
                TailApply { dst, function, argument },
                VarMake { dst, src },
                VarGet { dst, var },
                VarSet { dst, var, value },
                ReadCell { dst, var },
                WriteCell { var, value },
                UnwrapOption { dst, option },
                Try { dst, body, selector },
                ScopeRun { dst, body },
                ScopeCurrent { dst, unit },
                ScopeAddFinalizer { dst, task },
                ScopeAddFinalizerExit { dst, func },
                ScopeAddClose { dst, func },
                AcquireRelease { dst, acquire, release },
                Bracket { dst, acquire, use_fn, release },
                Uninterruptible { dst, task },
                Await { dst, task },
                Yield { dst, value },
                SeqOpen { dst, source },
                SeqNext { dst, iterator },
                SeqOfList { dst, list },
                SeqToList { dst, seq },
                RefMake { dst, src },
                RefGet { dst, cell },
                RefSet { dst, cell, value },
                RefModify { dst, cell, func },
                RefSame { dst, left, right },
                ArenaMake { dst, unit },
                ArenaAlloc { dst, arena, value },
                ArenaGet { dst, view },
                LazyForce { dst, lazy },
                EffectExit { dst, task },
                EffectCatchDefect { dst, handler, task },
                LayerSucceed { dst, tag, implementation },
                LayerMerge { dst, left, right },
                LayerRun { dst, layer, body },
                FromResult { dst, src },
                Raise { src },
                Die { src },
                FailureRethrow { src },
                Return { value },
                Move { dst, src },
            }
            copy_fields {
                Literal { slot: [dst], copy: [value], clone: [], vec: [], opt: [] },
                String { slot: [dst], copy: [], clone: [value], vec: [], opt: [] },
                BigInt { slot: [dst], copy: [], clone: [value], vec: [], opt: [] },
                Label { slot: [dst], copy: [], clone: [value], vec: [], opt: [] },
                ServiceTag { slot: [dst], copy: [], clone: [key], vec: [], opt: [] },
                Binary { slot: [dst, left, right], copy: [op], clone: [], vec: [], opt: [] },
                Neg { slot: [dst, src], copy: [num], clone: [], vec: [], opt: [] },
                Primitive { slot: [dst], copy: [kind], clone: [], vec: [args], opt: [] },
                StringPredicate { slot: [dst, needle, subject], copy: [kind], clone: [], vec: [], opt: [] },
                HostIntrinsic { slot: [dst, src], copy: [kind], clone: [], vec: [], opt: [] },
                HostService { slot: [dst], copy: [op], clone: [], vec: [args], opt: [] },
                Cli { slot: [dst], copy: [op], clone: [], vec: [args], opt: [] },
                ListSortBy { slot: [dst, cmp, list], copy: [], clone: [], vec: [], opt: [] },
                ListCb { slot: [dst], copy: [op], clone: [], vec: [args], opt: [] },
                #[cfg(not(target_arch = "wasm32"))]
                NativeFfi { slot: [dst], copy: [call], clone: [], vec: [args], opt: [] },
                #[cfg(feature = "vm-plugins")]
                Plugin { slot: [dst], copy: [intrinsic], clone: [plugin, name], vec: [args], opt: [] },
                Construct { slot: [dst], copy: [tag, rep], clone: [layout], vec: [fields, dicts], opt: [] },
                Reuse { slot: [dst, object], copy: [tag], clone: [layout], vec: [fields, dicts], opt: [] },
                BoxAggregate { slot: [dst, value], copy: [], clone: [layout], vec: [], opt: [] },
                Project { slot: [dst, object], copy: [field], clone: [], vec: [], opt: [] },
                ProjectOwned { slot: [dst, object], copy: [field], clone: [], vec: [], opt: [] },
                Field { slot: [dst, object], copy: [site], clone: [field], vec: [], opt: [] },
                FieldSlot { slot: [dst, object], copy: [slot], clone: [field], vec: [], opt: [] },
                Update { slot: [dst, object], copy: [], clone: [labels], vec: [values], opt: [] },
                Match { slot: [dst, object], copy: [], clone: [pattern], vec: [], opt: [] },
                MatchFlag { slot: [dst, object], copy: [], clone: [pattern], vec: [], opt: [] },
                Closure { slot: [dst], copy: [code], clone: [], vec: [captures], opt: [] },
                Call { slot: [dst], copy: [code], clone: [], vec: [args], opt: [] },
                TailCall { slot: [dst], copy: [code], clone: [], vec: [args], opt: [] },
                Global { slot: [dst], copy: [global], clone: [], vec: [], opt: [] },
                Method { slot: [dst, dictionary], copy: [field], clone: [], vec: [], opt: [] },
                Structure { slot: [dst, object], copy: [expected], clone: [], vec: [], opt: [] },
                Loop { slot: [dst], copy: [id, code], clone: [], vec: [args], opt: [] },
                LoopExit { slot: [], copy: [id], clone: [], vec: [], opt: [value] },
                FunctionBoundary { slot: [dst], copy: [code], clone: [], vec: [args], opt: [] },
                Perform { slot: [dst], copy: [op_id], clone: [], vec: [dicts, args], opt: [] },
                Task { slot: [dst], copy: [code], clone: [], vec: [captures], opt: [] },
                Within { slot: [dst, owner], copy: [code], clone: [], vec: [args], opt: [] },
                WithOwnerEvidence { slot: [dst, owner], copy: [code], clone: [], vec: [args], opt: [] },
                GenerateStrict { slot: [dst], copy: [code], clone: [], vec: [args], opt: [] },
                GenerateLazy { slot: [dst], copy: [code], clone: [], vec: [captures], opt: [limit] },
                LazyMake { slot: [dst, task], copy: [local], clone: [], vec: [], opt: [] },
                AsyncOp { slot: [dst], copy: [op], clone: [], vec: [args], opt: [] },
                LocalArray { slot: [dst], copy: [op], clone: [], vec: [args], opt: [] },
                Arena { slot: [dst], copy: [op], clone: [], vec: [args], opt: [] },
                LayerOp { slot: [dst], copy: [op], clone: [], vec: [args], opt: [] },
                Recovery { slot: [dst], copy: [], clone: [], vec: [], opt: [selected] },
                PerformScalar { slot: [dst, arg], copy: [op_id], clone: [], vec: [], opt: [] },
                PerformUnitMemo { slot: [dst, unit], copy: [op_id], clone: [], vec: [], opt: [] },
            }
            custom {
                Self::Compute { dst, op, left, right } => Self::Compute {
                    dst: ms(*dst),
                    op: *op,
                    left: remap_source(*left, ms),
                    right: remap_source(*right, ms),
                },
                Self::IntBit { dst, op, left, right } => Self::IntBit {
                    dst: ms(*dst),
                    op: *op,
                    left: remap_source(*left, ms),
                    right: right.map(|r| remap_source(r, ms)),
                },
                Self::ReuseRecord { dst, object, fields } => Self::ReuseRecord {
                    dst: ms(*dst),
                    object: ms(*object),
                    fields: map_named(fields, ms),
                },
                Self::Record { dst, fields, rep } => Self::Record {
                    dst: ms(*dst),
                    fields: map_named(fields, ms),
                    rep: *rep,
                },
                Self::MatchBranch { object, pattern, then_pc, else_pc } => Self::MatchBranch {
                    object: ms(*object),
                    pattern: pattern.clone(),
                    then_pc: mp(*then_pc),
                    else_pc: mp(*else_pc),
                },
                Self::ClosureSpec(op) => Self::ClosureSpec(Box::new(ClosureSpecOp {
                    dst: ms(op.dst),
                    base_code: op.base_code,
                    spec_code: op.spec_code,
                    captures: map_slots(&op.captures, ms),
                    guard_globals: op.guard_globals.clone(),
                    kept_captures: op.kept_captures.clone(),
                    hoisted: op.hoisted.clone(),
                    hit_pc: if op.hit_pc != 0 { mp(op.hit_pc) } else { 0 },
                })),
                Self::Dictionary { dst, entries } => Self::Dictionary {
                    dst: ms(*dst),
                    entries: entries.iter().map(|&(fid, s, g)| (fid, ms(s), g)).collect(),
                },
                Self::LoadPool { dst, pool_id, hit_pc } => Self::LoadPool {
                    dst: ms(*dst),
                    pool_id: *pool_id,
                    hit_pc: mp(*hit_pc),
                },
                Self::UpdateCell { var, op, right } => Self::UpdateCell {
                    var: ms(*var),
                    op: *op,
                    right: remap_source(*right, ms),
                },
                Self::Handle { dst, body, operations, ret, errors } => Self::Handle {
                    dst: ms(*dst),
                    body: ms(*body),
                    operations: operations
                        .iter()
                        .map(|op| CompiledHandlerOp { function: ms(op.function), ..*op })
                        .collect(),
                    ret: ret.map(ms),
                    errors: errors.map(ms),
                },
                Self::MatchFail => Self::MatchFail,
                Self::ReturnUnit => Self::ReturnUnit,
                Self::Branch { condition, then_pc, else_pc } => Self::Branch {
                    condition: ms(*condition),
                    then_pc: mp(*then_pc),
                    else_pc: mp(*else_pc),
                },
                Self::CompareBranch { op, left, right, then_pc, else_pc } => Self::CompareBranch {
                    op: *op,
                    left: remap_source(*left, ms),
                    right: remap_source(*right, ms),
                    then_pc: mp(*then_pc),
                    else_pc: mp(*else_pc),
                },
                Self::Jump { target } => Self::Jump { target: mp(*target) },
                Self::GuardInlined { callee, miss_pc } => Self::GuardInlined {
                    callee: callee.map(|(s, c)| (ms(s), c)),
                    miss_pc: mp(*miss_pc),
                },
                Self::UnpackOwned { object, reuse_dst, dsts, hit_pc } => Self::UnpackOwned {
                    object: ms(*object),
                    reuse_dst: reuse_dst.map(ms),
                    dsts: dsts.iter().map(|&(f, d)| (f, ms(d))).collect(),
                    hit_pc: mp(*hit_pc),
                },
                Self::TryCall(op) => Self::TryCall(Box::new(TryCallOp {
                    dst: ms(op.dst),
                    body_code: op.body_code,
                    callee_code: op.callee_code,
                    callee_captures: op.callee_captures,
                    guard_globals: op.guard_globals.clone(),
                    args: map_slots(&op.args, ms),
                    sel_code: op.sel_code,
                    sel_captures: map_slots(&op.sel_captures, ms),
                    hit_pc: mp(op.hit_pc),
                })),
                Self::CallDirect(op) => Self::CallDirect(Box::new(DirectCallOp {
                    dsts: map_slots(&op.dsts, ms),
                    code: op.code,
                    args: map_slots(&op.args, ms),
                    guard_globals: op.guard_globals.clone(),
                    hit_pc: mp(op.hit_pc),
                })),
                Self::TailCallDirect(op) => Self::TailCallDirect(Box::new(DirectCallOp {
                    dsts: map_slots(&op.dsts, ms),
                    code: op.code,
                    args: map_slots(&op.args, ms),
                    guard_globals: op.guard_globals.clone(),
                    hit_pc: mp(op.hit_pc),
                })),
                Self::ReturnMulti { values } => Self::ReturnMulti {
                    values: map_slots(values, ms),
                },
                Self::ListGetBranch {
                    dst,
                    index,
                    list,
                    some_pc,
                    none_pc,
                } => Self::ListGetBranch {
                    dst: dst.map(ms),
                    index: ms(*index),
                    list: ms(*list),
                    some_pc: mp(*some_pc),
                    none_pc: mp(*none_pc),
                },
                Self::StringCharCodeAtBranch {
                    kind,
                    dst,
                    index,
                    string,
                    some_pc,
                    none_pc,
                } => Self::StringCharCodeAtBranch {
                    kind: *kind,
                    dst: dst.map(ms),
                    index: ms(*index),
                    string: ms(*string),
                    some_pc: mp(*some_pc),
                    none_pc: mp(*none_pc),
                },
                Self::CompareOrdBranch {
                    left,
                    right,
                    lt_pc,
                    eq_pc,
                    gt_pc,
                } => Self::CompareOrdBranch {
                    left: ms(*left),
                    right: ms(*right),
                    lt_pc: mp(*lt_pc),
                    eq_pc: mp(*eq_pc),
                    gt_pc: mp(*gt_pc),
                },
                Self::SeqNextBranch {
                    dst,
                    iterator,
                    some_pc,
                    none_pc,
                    fallback_pc,
                } => Self::SeqNextBranch {
                    dst: dst.map(ms),
                    iterator: ms(*iterator),
                    some_pc: mp(*some_pc),
                    none_pc: mp(*none_pc),
                    fallback_pc: mp(*fallback_pc),
                },
                Self::HamtGetBranch {
                    dst,
                    key,
                    map,
                    some_pc,
                    none_pc,
                    fallback_pc,
                } => Self::HamtGetBranch {
                    dst: dst.map(ms),
                    key: ms(*key),
                    map: ms(*map),
                    some_pc: mp(*some_pc),
                    none_pc: mp(*none_pc),
                    fallback_pc: mp(*fallback_pc),
                },
                Self::SwitchTag(op) => Self::SwitchTag(Box::new(super::opcode::SwitchTagOp {
                    object: ms(op.object),
                    arms: op
                        .arms
                        .iter()
                        .map(|arm| super::opcode::SwitchTagArm {
                            tag: arm.tag,
                            arity: arm.arity,
                            dicts: arm.dicts,
                            target_pc: mp(arm.target_pc),
                        })
                        .collect(),
                    default_pc: mp(op.default_pc),
                })),
            }
        )
    }
}
