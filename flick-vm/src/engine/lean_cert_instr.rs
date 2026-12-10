//! The Engine bytecode instructions as Lean `Flick.Bytecode.BInstr` terms.
//!
//! Dense indices are mapped back to the identities they intern: code indices
//! through `ir_codes`, and tags, dictionary fields, loops, globals and handler
//! operations through their tables. Every instruction that runs an intrinsic
//! into a slot becomes `intrinsic` with the intrinsic's kind and its operand
//! slots in the order the memory IR lists the arguments.

use flick_core::ir::memory::Intrinsic;

use super::lean_cert_ir::{LeanIds, int, list, opt, value_rep};
use super::opcode::{Immediate, Instr, Prepared, ValueSource};

fn immediate(ids: &mut LeanIds, value: Immediate) -> String {
    match value {
        Immediate::Unit => ".unit".into(),
        Immediate::Bool(v) => format!("(.bool {v})"),
        Immediate::Int(v) => int(v),
        Immediate::Int8(v) => int(v),
        Immediate::Int16(v) => int(v),
        Immediate::Int64(v) => int(v),
        Immediate::UInt8(v) => int(v),
        Immediate::UInt16(v) => int(v),
        Immediate::UInt32(v) => int(v),
        Immediate::UInt64(v) => int(v),
        Immediate::Float(v) => ids.float(v.to_bits()),
        Immediate::Float32(v) => ids.float32(v.to_bits()),
    }
}

fn source(ids: &mut LeanIds, value: ValueSource) -> String {
    match value {
        ValueSource::Slot(slot) => format!("(.slot {slot})"),
        ValueSource::Cell(var) => format!("(.cell {var})"),
        ValueSource::Immediate(v) => format!("(.imm {})", immediate(ids, v)),
    }
}

/// `intrinsic dst kind args` for an instruction that runs `kind` into `dst`.
fn intrinsic(ids: &mut LeanIds, dst: usize, kind: Intrinsic, args: &[usize]) -> String {
    format!(".intrinsic {dst} {} {}", ids.intrinsic(kind), list(args))
}

/// The Lean `BInstr` for one Engine instruction.
#[allow(clippy::too_many_lines)]
pub(super) fn instr(ids: &mut LeanIds, image: &Prepared, instr: &Instr) -> String {
    if let Some(rendered) = super::lean_cert_instr_opt::opt_instr(ids, image, instr) {
        return rendered;
    }
    let code = |index: usize| image.ir_codes[index];
    let tag = |ids: &mut LeanIds, index: usize| ids.id(image.tags[index].as_str());
    let dict_field =
        |ids: &mut LeanIds, index: usize| ids.id(image.dictionary_fields[index].as_str());
    let labelled = |ids: &mut LeanIds, fields: &[(String, usize)]| {
        list(
            fields
                .iter()
                .map(|(label, slot)| format!("({}, {slot})", ids.id(label.as_str()))),
        )
    };
    match instr {
        Instr::Literal { dst, value } => format!(".literal {dst} {}", immediate(ids, *value)),
        Instr::String { dst, value } => format!(".literal {dst} {}", ids.string(value)),
        Instr::BigInt { dst, value } => format!(".literal {dst} {}", ids.big_int(value)),
        Instr::Label { dst, value } => format!(".label {dst} {}", ids.id(value.as_str())),
        Instr::ServiceTag { dst, key } => format!(".serviceTag {dst} {}", ids.id(key.as_str())),
        Instr::ReadOwnerEvidence { dst } => format!(".readOwnerEvidence {dst}"),
        Instr::Dup { src, dst } => format!(".dup {src} {dst}"),
        Instr::Drop { src } => format!(".drop {src}"),
        Instr::Binary {
            dst,
            op,
            left,
            right,
        } => format!(".binary {dst} {} {left} {right}", ids.debug(op)),
        Instr::Compute {
            dst,
            op,
            left,
            right,
        } => format!(
            ".compute {dst} {} {} {}",
            ids.debug(op),
            source(ids, *left),
            source(ids, *right)
        ),
        Instr::Not { dst, src } => format!(".not_ {dst} {src}"),
        Instr::Neg { dst, num, src } => format!(".neg {dst} {} {src}", ids.debug(num)),
        Instr::Primitive { dst, kind, args } => intrinsic(ids, *dst, *kind, args),
        Instr::StringPredicate {
            dst,
            kind,
            needle,
            subject,
        } => intrinsic(ids, *dst, *kind, &[*needle, *subject]),
        Instr::HostIntrinsic { dst, kind, src } => intrinsic(ids, *dst, *kind, &[*src]),
        Instr::HostService { dst, op, args } => {
            intrinsic(ids, *dst, Intrinsic::HostService(*op), args)
        }
        Instr::Cli { dst, op, args } => intrinsic(ids, *dst, Intrinsic::Cli(*op), args),
        // the base translation a certificate recomputes refuses native FFI and
        // plugin calls, which are host calls outside the Lean bytecode model
        #[cfg(not(target_arch = "wasm32"))]
        Instr::NativeFfi { .. } => unreachable!("a certificate has no native FFI call"),
        #[cfg(feature = "vm-plugins")]
        Instr::Plugin { .. } => unreachable!("a certificate has no plugin call"),
        Instr::Construct {
            dst,
            tag: index,
            fields,
            dicts,
            rep,
            layout,
        } => format!(
            ".construct {dst} {} {} {} {} {}",
            tag(ids, *index),
            list(fields),
            list(dicts),
            value_rep(*rep),
            ids.layout(layout.as_deref())
        ),
        Instr::DropReuse { dst, object } => format!(".dropReuse {dst} {object}"),
        Instr::Reuse {
            dst,
            object,
            tag: index,
            fields,
            dicts,
            layout,
        } => format!(
            ".reuse {dst} {object} {} {} {} {}",
            tag(ids, *index),
            list(fields),
            list(dicts),
            ids.layout(layout.as_deref())
        ),
        Instr::ReuseRecord {
            dst,
            object,
            fields,
        } => format!(".reuseRecord {dst} {object} {}", labelled(ids, fields)),
        Instr::BoxAggregate { dst, value, layout } => {
            format!(
                ".boxAggregate {dst} {value} {}",
                ids.layout(layout.as_deref())
            )
        }
        Instr::UnboxBorrow { dst, object } => format!(".unboxBorrow {dst} {object}"),
        Instr::UnboxConsume { dst, object } => format!(".unboxConsume {dst} {object}"),
        Instr::Project { dst, object, field } => format!(".project {dst} {object} {field}"),
        Instr::ProjectOwned { dst, object, field } => {
            format!(".projectOwned {dst} {object} {field}")
        }
        Instr::Record { dst, fields } => format!(".record {dst} {}", labelled(ids, fields)),
        Instr::Field {
            site,
            dst,
            object,
            field,
        } => format!(".field {site} {dst} {object} {}", ids.id(field.as_str())),
        Instr::FieldSlot {
            dst,
            object,
            field,
            slot,
        } => format!(
            ".fieldSlot {dst} {object} {} {slot}",
            ids.id(field.as_str())
        ),
        Instr::Update {
            dst,
            object,
            labels,
            values,
        } => {
            let fields = list(
                labels
                    .iter()
                    .zip(values)
                    .map(|(label, slot)| format!("({}, {slot})", ids.id(label.as_str()))),
            );
            format!(".update {dst} {object} {fields}")
        }
        Instr::Match {
            dst,
            object,
            pattern,
        } => format!(".match_ {dst} {object} {}", ids.pattern(pattern)),
        Instr::MatchFlag {
            dst,
            object,
            pattern,
        } => format!(".matchFlag {dst} {object} {}", ids.pattern(pattern)),
        Instr::MatchBranch {
            object,
            pattern,
            then_pc,
            else_pc,
        } => format!(
            ".matchBranch {object} {} {then_pc} {else_pc}",
            ids.pattern(pattern)
        ),
        Instr::Closure {
            dst,
            code: index,
            captures,
        } => format!(".closure {dst} {} {}", code(*index), list(captures)),
        Instr::Apply {
            dst,
            function,
            argument,
        } => format!(".apply {dst} {function} {argument}"),
        Instr::TailApply {
            dst,
            function,
            argument,
        } => format!(".tailApply {dst} {function} {argument}"),
        Instr::Call {
            dst,
            code: index,
            args,
        } => format!(".call {dst} {} {}", code(*index), list(args)),
        Instr::TailCall {
            dst,
            code: index,
            args,
        } => format!(".tailCall {dst} {} {}", code(*index), list(args)),
        Instr::Global { dst, global } => {
            format!(".global {dst} {}", ids.name(&image.global_names[*global]))
        }
        Instr::Dictionary { dst, entries } => {
            let entries = list(entries.iter().map(|&(field, slot, getter)| {
                format!("({}, {slot}, {getter})", dict_field(ids, field))
            }));
            format!(".dictionary {dst} {entries}")
        }
        Instr::Method {
            dst,
            dictionary,
            field,
        } => format!(".method {dst} {dictionary} {}", dict_field(ids, *field)),
        Instr::Structure {
            dst,
            object,
            expected,
        } => format!(".structure_ {dst} {object} {expected}"),
        Instr::VarMake { dst, src } => format!(".varMake {dst} {src}"),
        Instr::VarGet { dst, var } => format!(".varGet {dst} {var}"),
        Instr::VarSet { dst, var, value } => format!(".varSet {dst} {var} {value}"),
        Instr::ReadCell { dst, var } => format!(".readCell {dst} {var}"),
        Instr::WriteCell { var, value } => format!(".writeCell {var} {value}"),
        Instr::UpdateCell { var, op, right } => format!(
            ".updateCell {var} {} {}",
            ids.debug(op),
            source(ids, *right)
        ),
        Instr::Loop {
            dst,
            id,
            code: index,
            args,
        } => format!(
            ".loop_ {dst} {} {} {}",
            ids.id(image.loops[*id].as_str()),
            code(*index),
            list(args)
        ),
        Instr::LoopExit { id, value } => format!(
            ".loopExit {} {}",
            ids.id(image.loops[*id].as_str()),
            opt(*value)
        ),
        Instr::FunctionBoundary {
            dst,
            code: index,
            args,
        } => format!(".functionBoundary {dst} {} {}", code(*index), list(args)),
        Instr::UnwrapOption { dst, option } => format!(".unwrapOption {dst} {option}"),
        Instr::Try {
            dst,
            body,
            selector,
        } => intrinsic(ids, *dst, Intrinsic::Try, &[*body, *selector]),
        Instr::Handle {
            dst,
            body,
            operations,
            ret,
            errors,
        } => {
            let ops = list(operations.iter().map(|op| {
                let prepared = &image.operations[op.op_id];
                ids.handler_op(&prepared.effect, &prepared.op, op.class, op.dicts, op.arity)
                    + &format!(", {}⟩", op.function)
            }));
            format!(".handle {dst} {body} {ops} {} {}", opt(*ret), opt(*errors))
        }
        Instr::Perform {
            dst,
            op_id,
            dicts,
            args,
        } => {
            let prepared = &image.operations[*op_id];
            format!(
                ".perform {dst} {} {} {} {}",
                ids.id(prepared.effect.as_str()),
                ids.id(prepared.op.as_str()),
                list(dicts),
                list(args)
            )
        }
        Instr::ScopeRun { dst, body } => intrinsic(ids, *dst, Intrinsic::ScopeRun, &[*body]),
        Instr::ScopeCurrent { dst, unit } => {
            intrinsic(ids, *dst, Intrinsic::ScopeCurrent, &[*unit])
        }
        Instr::ScopeAddFinalizer { dst, task } => {
            intrinsic(ids, *dst, Intrinsic::ScopeAddFinalizer, &[*task])
        }
        Instr::ScopeAddFinalizerExit { dst, func } => {
            intrinsic(ids, *dst, Intrinsic::ScopeAddFinalizerExit, &[*func])
        }
        Instr::ScopeAddClose { dst, func } => {
            intrinsic(ids, *dst, Intrinsic::ScopeAddClose, &[*func])
        }
        Instr::AcquireRelease {
            dst,
            acquire,
            release,
        } => intrinsic(ids, *dst, Intrinsic::AcquireRelease, &[*acquire, *release]),
        Instr::Bracket {
            dst,
            acquire,
            use_fn,
            release,
        } => intrinsic(
            ids,
            *dst,
            Intrinsic::Bracket,
            &[*acquire, *use_fn, *release],
        ),
        Instr::Uninterruptible { dst, task } => {
            intrinsic(ids, *dst, Intrinsic::Uninterruptible, &[*task])
        }
        Instr::Task {
            dst,
            code: index,
            captures,
        } => format!(".task {dst} {} {}", code(*index), list(captures)),
        Instr::Await { dst, task } => format!(".await_ {dst} {task}"),
        Instr::Within {
            dst,
            owner,
            code: index,
            args,
        } => format!(".within {dst} {owner} {} {}", code(*index), list(args)),
        Instr::WithOwnerEvidence {
            dst,
            owner,
            code: index,
            args,
        } => format!(
            ".withOwnerEvidence {dst} {owner} {} {}",
            code(*index),
            list(args)
        ),
        Instr::GenerateStrict {
            dst,
            code: index,
            args,
        } => format!(".generateStrict {dst} {} {}", code(*index), list(args)),
        Instr::GenerateLazy {
            dst,
            code: index,
            captures,
            limit,
        } => format!(
            ".generateLazy {dst} {} {} {}",
            code(*index),
            list(captures),
            opt(*limit)
        ),
        Instr::Yield { dst, value } => format!(".yield_ {dst} {value}"),
        Instr::SeqOpen { dst, source } => format!(".seqOpen {dst} {source}"),
        Instr::SeqNext { dst, iterator } => format!(".seqNext {dst} {iterator}"),
        Instr::SeqOfList { dst, list: items } => {
            intrinsic(ids, *dst, Intrinsic::SeqOfList, &[*items])
        }
        Instr::SeqToList { dst, seq } => intrinsic(ids, *dst, Intrinsic::SeqToList, &[*seq]),
        Instr::RefMake { dst, src } => intrinsic(ids, *dst, Intrinsic::RefMake, &[*src]),
        Instr::RefGet { dst, cell } => intrinsic(ids, *dst, Intrinsic::RefGet, &[*cell]),
        Instr::RefSet { dst, cell, value } => {
            intrinsic(ids, *dst, Intrinsic::RefSet, &[*cell, *value])
        }
        Instr::RefModify { dst, cell, func } => {
            intrinsic(ids, *dst, Intrinsic::RefModify, &[*cell, *func])
        }
        Instr::RefSame { dst, left, right } => {
            intrinsic(ids, *dst, Intrinsic::RefSame, &[*left, *right])
        }
        Instr::ArenaMake { dst, unit } => intrinsic(ids, *dst, Intrinsic::ArenaMake, &[*unit]),
        Instr::ArenaAlloc { dst, arena, value } => {
            intrinsic(ids, *dst, Intrinsic::ArenaAlloc, &[*arena, *value])
        }
        Instr::ArenaGet { dst, view } => intrinsic(ids, *dst, Intrinsic::ArenaGet, &[*view]),
        Instr::LazyMake { dst, task, local } => {
            let kind = if *local {
                Intrinsic::LazyMakeLocal
            } else {
                Intrinsic::LazyMake
            };
            intrinsic(ids, *dst, kind, &[*task])
        }
        Instr::LazyForce { dst, lazy } => intrinsic(ids, *dst, Intrinsic::LazyForce, &[*lazy]),
        Instr::EffectExit { dst, task } => intrinsic(ids, *dst, Intrinsic::EffectExit, &[*task]),
        Instr::EffectCatchDefect { dst, handler, task } => {
            intrinsic(ids, *dst, Intrinsic::EffectCatchDefect, &[*handler, *task])
        }
        Instr::LayerSucceed {
            dst,
            tag: tag_slot,
            implementation,
        } => intrinsic(
            ids,
            *dst,
            Intrinsic::LayerSucceed,
            &[*tag_slot, *implementation],
        ),
        Instr::LayerMerge { dst, left, right } => {
            intrinsic(ids, *dst, Intrinsic::LayerMerge, &[*left, *right])
        }
        Instr::LayerRun { dst, layer, body } => {
            intrinsic(ids, *dst, Intrinsic::LayerRun, &[*layer, *body])
        }
        Instr::AsyncOp { dst, op, args } => intrinsic(ids, *dst, Intrinsic::Async(*op), args),
        Instr::LayerOp { dst, op, args } => intrinsic(ids, *dst, Intrinsic::Layer(*op), args),
        Instr::Recovery { dst, selected } => format!(".recovery {dst} {}", opt(*selected)),
        Instr::FromResult { dst, src } => intrinsic(ids, *dst, Intrinsic::FromResult, &[*src]),
        Instr::Raise { src } => format!(".raise {src}"),
        Instr::Die { src } => format!(".die {src}"),
        Instr::FailureRethrow { src } => format!(".failureRethrow {src}"),
        Instr::MatchFail => ".matchFail".into(),
        Instr::Return { value } => format!(".ret {value}"),
        Instr::ReturnUnit => ".retUnit".into(),
        Instr::Branch {
            condition,
            then_pc,
            else_pc,
        } => format!(".branch {condition} {then_pc} {else_pc}"),
        Instr::CompareBranch {
            op,
            left,
            right,
            then_pc,
            else_pc,
        } => format!(
            ".compareBranch {} {} {} {then_pc} {else_pc}",
            ids.debug(op),
            source(ids, *left),
            source(ids, *right)
        ),
        Instr::LoadPool { .. }
        | Instr::ClosureSpec(_)
        | Instr::Move { .. }
        | Instr::Jump { .. }
        | Instr::GuardInlined { .. }
        | Instr::UnpackOwned { .. }
        | Instr::PerformScalar { .. }
        | Instr::TryCall(_)
        | Instr::PerformUnitMemo { .. } => {
            unreachable!("handled by lean_cert_instr_opt")
        }
    }
}
