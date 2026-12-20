//! The Engine bytecode instructions as Lean `Flick.Bytecode.BInstr` terms.
//!
//! Constructor names come directly from [`Instr::meta`]'s `lean_ctor` field.
//! Dense indices are mapped back to the identities they intern: code indices
//! through `ir_codes`, and tags, dictionary fields, loops, globals and handler
//! operations through their tables.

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

/// `.<ctor> dst kind args` for an instruction that runs `kind` into `dst`.
fn intrinsic(ids: &mut LeanIds, ctor: &str, dst: usize, kind: Intrinsic, args: &[usize]) -> String {
    format!(".{ctor} {dst} {} {}", ids.intrinsic(kind), list(args))
}

/// The Lean `BInstr` for one Engine instruction.
#[allow(clippy::too_many_lines)]
pub(super) fn instr(ids: &mut LeanIds, image: &Prepared, instr: &Instr) -> String {
    if let Some(rendered) = super::lean_cert_instr_opt::opt_instr(ids, image, instr) {
        return rendered;
    }
    let meta = instr.meta();
    let Some(ctor) = meta.lean_ctor else {
        unreachable!("a certificate has no {} instruction", meta.name);
    };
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
        Instr::Literal { dst, value } => format!(".{ctor} {dst} {}", immediate(ids, *value)),
        Instr::String { dst, value } => format!(".{ctor} {dst} {}", ids.string(value)),
        Instr::BigInt { dst, value } => format!(".{ctor} {dst} {}", ids.big_int(value)),
        Instr::Label { dst, value } => format!(".{ctor} {dst} {}", ids.id(value.as_str())),
        Instr::ServiceTag { dst, key } => format!(".{ctor} {dst} {}", ids.id(key.as_str())),
        Instr::ReadOwnerEvidence { dst } => format!(".{ctor} {dst}"),
        Instr::Dup { src, dst } => format!(".{ctor} {src} {dst}"),
        Instr::Drop { src }
        | Instr::Raise { src }
        | Instr::Die { src }
        | Instr::FailureRethrow { src }
        | Instr::Return { value: src } => format!(".{ctor} {src}"),
        Instr::Binary {
            dst,
            op,
            left,
            right,
        } => format!(".{ctor} {dst} {} {left} {right}", ids.debug(op)),
        Instr::Compute {
            dst,
            op,
            left,
            right,
        } => format!(
            ".{ctor} {dst} {} {} {}",
            ids.debug(op),
            source(ids, *left),
            source(ids, *right)
        ),
        Instr::Not { dst, src }
        | Instr::DropReuse { dst, object: src }
        | Instr::UnboxBorrow { dst, object: src }
        | Instr::UnboxConsume { dst, object: src }
        | Instr::VarMake { dst, src }
        | Instr::VarGet { dst, var: src }
        | Instr::ReadCell { dst, var: src }
        | Instr::UnwrapOption { dst, option: src }
        | Instr::Await { dst, task: src }
        | Instr::Yield { dst, value: src }
        | Instr::SeqOpen { dst, source: src }
        | Instr::SeqNext { dst, iterator: src } => format!(".{ctor} {dst} {src}"),
        Instr::Neg { dst, num, src } => format!(".{ctor} {dst} {} {src}", ids.debug(num)),
        Instr::IntBit {
            dst,
            op,
            left: ValueSource::Slot(left),
            right,
        } => {
            let mut args = vec![*left];
            if let Some(ValueSource::Slot(right)) = right {
                args.push(*right);
            }
            intrinsic(ids, ctor, *dst, op.intrinsic(), &args)
        }
        Instr::IntBit { .. } => unreachable!("fused IntBit in base bytecode"),
        Instr::Primitive { dst, kind, args } => intrinsic(ids, ctor, *dst, *kind, args),
        Instr::StringPredicate {
            dst,
            kind,
            needle,
            subject,
        } => intrinsic(ids, ctor, *dst, *kind, &[*needle, *subject]),
        Instr::HostIntrinsic { dst, kind, src } => intrinsic(ids, ctor, *dst, *kind, &[*src]),
        Instr::HostService { dst, op, args } => {
            intrinsic(ids, ctor, *dst, Intrinsic::HostService(*op), args)
        }
        Instr::Cli { dst, op, args } => intrinsic(ids, ctor, *dst, Intrinsic::Cli(*op), args),
        Instr::ListSortBy { dst, cmp, list } => {
            intrinsic(ids, ctor, *dst, Intrinsic::ListSortBy, &[*cmp, *list])
        }
        Instr::ListCb { dst, op, args } => {
            intrinsic(ids, ctor, *dst, Intrinsic::ListCallback(*op), args)
        }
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
            ".{ctor} {dst} {} {} {} {} {}",
            tag(ids, *index),
            list(fields),
            list(dicts),
            value_rep(*rep),
            ids.layout(layout.as_deref())
        ),
        Instr::Reuse {
            dst,
            object,
            tag: index,
            fields,
            dicts,
            layout,
        } => format!(
            ".{ctor} {dst} {object} {} {} {} {}",
            tag(ids, *index),
            list(fields),
            list(dicts),
            ids.layout(layout.as_deref())
        ),
        Instr::ReuseRecord {
            dst,
            object,
            fields,
        } => format!(".{ctor} {dst} {object} {}", labelled(ids, fields)),
        Instr::BoxAggregate { dst, value, layout } => {
            format!(".{ctor} {dst} {value} {}", ids.layout(layout.as_deref()))
        }
        Instr::Project { dst, object, field }
        | Instr::ProjectOwned { dst, object, field }
        | Instr::Structure {
            dst,
            object,
            expected: field,
        } => format!(".{ctor} {dst} {object} {field}"),
        Instr::Record { dst, fields, rep } => {
            format!(
                ".{ctor} {dst} {} {}",
                labelled(ids, fields),
                value_rep(*rep)
            )
        }
        Instr::Field {
            site,
            dst,
            object,
            field,
        } => format!(".{ctor} {site} {dst} {object} {}", ids.id(field.as_str())),
        Instr::FieldSlot {
            dst,
            object,
            field,
            slot,
        } => format!(".{ctor} {dst} {object} {} {slot}", ids.id(field.as_str())),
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
            format!(".{ctor} {dst} {object} {fields}")
        }
        Instr::Match {
            dst,
            object,
            pattern,
        }
        | Instr::MatchFlag {
            dst,
            object,
            pattern,
        } => format!(".{ctor} {dst} {object} {}", ids.pattern(pattern)),
        Instr::MatchBranch {
            object,
            pattern,
            then_pc,
            else_pc,
        } => format!(
            ".{ctor} {object} {} {then_pc} {else_pc}",
            ids.pattern(pattern)
        ),
        Instr::Closure {
            dst,
            code: index,
            captures: args,
        }
        | Instr::Call {
            dst,
            code: index,
            args,
        }
        | Instr::TailCall {
            dst,
            code: index,
            args,
        }
        | Instr::FunctionBoundary {
            dst,
            code: index,
            args,
        }
        | Instr::Task {
            dst,
            code: index,
            captures: args,
        }
        | Instr::GenerateStrict {
            dst,
            code: index,
            args,
        } => format!(".{ctor} {dst} {} {}", code(*index), list(args)),
        Instr::Apply {
            dst,
            function: a,
            argument: b,
        }
        | Instr::TailApply {
            dst,
            function: a,
            argument: b,
        }
        | Instr::VarSet {
            dst,
            var: a,
            value: b,
        } => format!(".{ctor} {dst} {a} {b}"),
        Instr::Global { dst, global } => {
            format!(".{ctor} {dst} {}", ids.name(&image.global_names[*global]))
        }
        Instr::Dictionary { dst, entries } => {
            let entries = list(entries.iter().map(|&(field, slot, getter)| {
                format!("({}, {slot}, {getter})", dict_field(ids, field))
            }));
            format!(".{ctor} {dst} {entries}")
        }
        Instr::Method {
            dst,
            dictionary,
            field,
        } => format!(".{ctor} {dst} {dictionary} {}", dict_field(ids, *field)),
        Instr::WriteCell { var, value } => format!(".{ctor} {var} {value}"),
        Instr::UpdateCell { var, op, right } => {
            format!(".{ctor} {var} {} {}", ids.debug(op), source(ids, *right))
        }
        Instr::Loop {
            dst,
            id,
            code: index,
            args,
        } => format!(
            ".{ctor} {dst} {} {} {}",
            ids.id(image.loops[*id].as_str()),
            code(*index),
            list(args)
        ),
        Instr::LoopExit { id, value } => format!(
            ".{ctor} {} {}",
            ids.id(image.loops[*id].as_str()),
            opt(*value)
        ),
        Instr::Try {
            dst,
            body,
            selector,
        } => intrinsic(ids, ctor, *dst, Intrinsic::Try, &[*body, *selector]),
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
            format!(".{ctor} {dst} {body} {ops} {} {}", opt(*ret), opt(*errors))
        }
        Instr::Perform {
            dst,
            op_id,
            dicts,
            args,
        } => {
            let prepared = &image.operations[*op_id];
            format!(
                ".{ctor} {dst} {} {} {} {}",
                ids.id(prepared.effect.as_str()),
                ids.id(prepared.op.as_str()),
                list(dicts),
                list(args)
            )
        }
        Instr::ScopeRun { dst, body } => intrinsic(ids, ctor, *dst, Intrinsic::ScopeRun, &[*body]),
        Instr::ScopeCurrent { dst, unit } => {
            intrinsic(ids, ctor, *dst, Intrinsic::ScopeCurrent, &[*unit])
        }
        Instr::ScopeAddFinalizer { dst, task } => {
            intrinsic(ids, ctor, *dst, Intrinsic::ScopeAddFinalizer, &[*task])
        }
        Instr::ScopeAddFinalizerExit { dst, func } => {
            intrinsic(ids, ctor, *dst, Intrinsic::ScopeAddFinalizerExit, &[*func])
        }
        Instr::ScopeAddClose { dst, func } => {
            intrinsic(ids, ctor, *dst, Intrinsic::ScopeAddClose, &[*func])
        }
        Instr::AcquireRelease {
            dst,
            acquire,
            release,
        } => intrinsic(
            ids,
            ctor,
            *dst,
            Intrinsic::AcquireRelease,
            &[*acquire, *release],
        ),
        Instr::Bracket {
            dst,
            acquire,
            use_fn,
            release,
        } => intrinsic(
            ids,
            ctor,
            *dst,
            Intrinsic::Bracket,
            &[*acquire, *use_fn, *release],
        ),
        Instr::Uninterruptible { dst, task } => {
            intrinsic(ids, ctor, *dst, Intrinsic::Uninterruptible, &[*task])
        }
        Instr::Within {
            dst,
            owner,
            code: index,
            args,
        }
        | Instr::WithOwnerEvidence {
            dst,
            owner,
            code: index,
            args,
        } => format!(".{ctor} {dst} {owner} {} {}", code(*index), list(args)),
        Instr::GenerateLazy {
            dst,
            code: index,
            captures,
            limit,
        } => format!(
            ".{ctor} {dst} {} {} {}",
            code(*index),
            list(captures),
            opt(*limit)
        ),
        Instr::SeqOfList { dst, list: items } => {
            intrinsic(ids, ctor, *dst, Intrinsic::SeqOfList, &[*items])
        }
        Instr::SeqToList { dst, seq } => intrinsic(ids, ctor, *dst, Intrinsic::SeqToList, &[*seq]),
        Instr::RefMake { dst, src } => intrinsic(ids, ctor, *dst, Intrinsic::RefMake, &[*src]),
        Instr::RefGet { dst, cell } => intrinsic(ids, ctor, *dst, Intrinsic::RefGet, &[*cell]),
        Instr::RefSet { dst, cell, value } => {
            intrinsic(ids, ctor, *dst, Intrinsic::RefSet, &[*cell, *value])
        }
        Instr::RefModify { dst, cell, func } => {
            intrinsic(ids, ctor, *dst, Intrinsic::RefModify, &[*cell, *func])
        }
        Instr::RefSame { dst, left, right } => {
            intrinsic(ids, ctor, *dst, Intrinsic::RefSame, &[*left, *right])
        }
        Instr::ArenaMake { dst, unit } => {
            intrinsic(ids, ctor, *dst, Intrinsic::ArenaMake, &[*unit])
        }
        Instr::ArenaAlloc { dst, arena, value } => {
            intrinsic(ids, ctor, *dst, Intrinsic::ArenaAlloc, &[*arena, *value])
        }
        Instr::ArenaGet { dst, view } => intrinsic(ids, ctor, *dst, Intrinsic::ArenaGet, &[*view]),
        Instr::LazyMake { dst, task, local } => {
            let kind = if *local {
                Intrinsic::LazyMakeLocal
            } else {
                Intrinsic::LazyMake
            };
            intrinsic(ids, ctor, *dst, kind, &[*task])
        }
        Instr::LazyForce { dst, lazy } => {
            intrinsic(ids, ctor, *dst, Intrinsic::LazyForce, &[*lazy])
        }
        Instr::EffectExit { dst, task } => {
            intrinsic(ids, ctor, *dst, Intrinsic::EffectExit, &[*task])
        }
        Instr::EffectCatchDefect { dst, handler, task } => intrinsic(
            ids,
            ctor,
            *dst,
            Intrinsic::EffectCatchDefect,
            &[*handler, *task],
        ),
        Instr::LayerSucceed {
            dst,
            tag: tag_slot,
            implementation,
        } => intrinsic(
            ids,
            ctor,
            *dst,
            Intrinsic::LayerSucceed,
            &[*tag_slot, *implementation],
        ),
        Instr::LayerMerge { dst, left, right } => {
            intrinsic(ids, ctor, *dst, Intrinsic::LayerMerge, &[*left, *right])
        }
        Instr::LayerRun { dst, layer, body } => {
            intrinsic(ids, ctor, *dst, Intrinsic::LayerRun, &[*layer, *body])
        }
        Instr::AsyncOp { dst, op, args } => intrinsic(ids, ctor, *dst, Intrinsic::Async(*op), args),
        Instr::LocalArray { dst, op, args } => {
            intrinsic(ids, ctor, *dst, Intrinsic::LocalArray(*op), args)
        }
        Instr::Arena { dst, op, args } => intrinsic(ids, ctor, *dst, Intrinsic::Arena(*op), args),
        Instr::LayerOp { dst, op, args } => intrinsic(ids, ctor, *dst, Intrinsic::Layer(*op), args),
        Instr::Recovery { dst, selected } => format!(".{ctor} {dst} {}", opt(*selected)),
        Instr::FromResult { dst, src } => {
            intrinsic(ids, ctor, *dst, Intrinsic::FromResult, &[*src])
        }
        Instr::MatchFail | Instr::ReturnUnit => format!(".{ctor}"),
        Instr::Branch {
            condition,
            then_pc,
            else_pc,
        } => format!(".{ctor} {condition} {then_pc} {else_pc}"),
        Instr::CompareBranch {
            op,
            left,
            right,
            then_pc,
            else_pc,
        } => format!(
            ".{ctor} {} {} {} {then_pc} {else_pc}",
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
        | Instr::PerformUnitMemo { .. }
        | Instr::CallDirect(_)
        | Instr::TailCallDirect(_)
        | Instr::ReturnMulti { .. }
        | Instr::ListGetBranch { .. }
        | Instr::StringCharCodeAtBranch { .. }
        | Instr::CompareOrdBranch { .. }
        | Instr::SeqNextBranch { .. }
        | Instr::HamtGetBranch { .. }
        | Instr::SwitchTag(_) => {
            unreachable!("handled by lean_cert_instr_opt")
        }
    }
}
