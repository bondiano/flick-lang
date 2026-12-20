//! Instruction formatting helpers for Engine bytecode disassembly.
//!
//! Canonical instruction mnemonics are derived from [`Instr::meta`].

use std::fmt::Write as _;

use flick_core::ir::print_pat;

use super::disasm::NativeRegion;
use super::opcode::{Immediate, Instr, Prepared, ValueSource};

pub(super) fn format_instr(prepared: &Prepared, instr: &Instr, regions: &[NativeRegion]) -> String {
    super::disasm_instr_opt::format_opt_instr(prepared, instr)
        .or_else(|| format_basic_instr(prepared, instr))
        .or_else(|| format_data_instr(prepared, instr))
        .or_else(|| format_call_and_cell_instr(prepared, instr, regions))
        .or_else(|| format_effect_and_scope_instr(prepared, instr))
        .unwrap_or_else(|| format_async_and_control_instr(instr))
}

fn format_basic_instr(prepared: &Prepared, instr: &Instr) -> Option<String> {
    let mn = instr.meta().name;
    let text = match instr {
        Instr::Literal { dst, value } => format!("{mn} r{dst}, {}", fmt_imm(*value)),
        Instr::String { dst, value } => format!("{mn} r{dst}, {value:?}"),
        Instr::BigInt { dst, value } => format!("{mn} r{dst}, {value}n"),
        Instr::Label { dst, value } => format!("{mn} r{dst}, #{value}"),
        Instr::ServiceTag { dst, key } => format!("{mn} r{dst}, {key:?}"),
        Instr::ReadOwnerEvidence { dst } => format!("{mn} r{dst}"),
        Instr::Dup { src, dst } => format!("{mn} r{dst}, r{src}"),
        Instr::Drop { src } => format!("{mn} r{src}"),
        Instr::Binary {
            dst,
            op,
            left,
            right,
        } => format!("{mn} r{dst}, {}, r{left}, r{right}", op.symbol()),
        Instr::Compute {
            dst,
            op,
            left,
            right,
        } => format!(
            "{mn} r{dst}, {}, {}, {} ; [fused: compute]",
            op.symbol(),
            fmt_source(*left),
            fmt_source(*right)
        ),
        Instr::Not { dst, src } => format!("{mn} r{dst}, r{src}"),
        Instr::Neg { dst, num, src } => format!("{mn}.{num:?} r{dst}, r{src}"),
        Instr::IntBit {
            dst,
            op,
            left,
            right,
        } => match right {
            Some(right) => format!(
                "{mn}.{} r{dst}, {}, {}",
                op.mnemonic(),
                fmt_source(*left),
                fmt_source(*right)
            ),
            None => format!("{mn}.{} r{dst}, {}", op.mnemonic(), fmt_source(*left)),
        },
        Instr::Primitive { dst, kind, args } => {
            format!("{mn} r{dst}, {kind:?}({})", fmt_regs(args))
        }
        Instr::StringPredicate {
            dst,
            kind,
            needle,
            subject,
        } => format!("{mn} r{dst}, {kind:?}(r{needle}, r{subject})"),
        Instr::HostIntrinsic { dst, kind, src } => format!("{mn} r{dst}, {kind:?}(r{src})"),
        Instr::HostService { dst, op, args } => {
            format!("{mn} r{dst}, {op:?}({})", fmt_regs(args))
        }
        Instr::Cli { dst, op, args } => format!("{mn} r{dst}, {op:?}({})", fmt_regs(args)),
        Instr::ListSortBy { dst, cmp, list } => format!("{mn} r{dst}, r{cmp}, r{list}"),
        Instr::ListCb { dst, op, args } => format!("{mn} r{dst}, {op:?}({})", fmt_regs(args)),
        #[cfg(not(target_arch = "wasm32"))]
        Instr::NativeFfi { dst, call, args } => {
            let sym = prepared.native_calls.get(*call).map_or_else(
                || format!("ffi#{call}"),
                |s| format!("{}.{}", s.module, s.name),
            );
            format!("{mn} r{dst}, {sym}({})", fmt_regs(args))
        }
        #[cfg(feature = "vm-plugins")]
        Instr::Plugin {
            dst,
            plugin,
            name,
            intrinsic,
            args,
        } => {
            let kind = if *intrinsic { "intrinsic" } else { "host_fn" };
            format!("{mn} r{dst}, {kind} {plugin}.{name}({})", fmt_regs(args))
        }
        Instr::Global { dst, global } => {
            let name = prepared.global_names.get(*global).map_or_else(
                || format!("g{global}"),
                |n| format!("{}.{}", n.module, n.name),
            );
            format!("{mn} r{dst}, {name}")
        }
        _ => return None,
    };
    Some(text)
}

fn format_data_instr(prepared: &Prepared, instr: &Instr) -> Option<String> {
    let mn = instr.meta().name;
    let text = match instr {
        Instr::Construct {
            dst,
            tag,
            fields,
            dicts,
            ..
        } => {
            let tag_name = prepared.tags.get(*tag).map_or("?", String::as_str);
            if dicts.is_empty() {
                format!("{mn} r{dst}, {tag_name}({})", fmt_regs(fields))
            } else {
                format!(
                    "{mn} r{dst}, {tag_name}({}) [dicts: {}]",
                    fmt_regs(fields),
                    fmt_regs(dicts)
                )
            }
        }
        Instr::DropReuse { dst, object } => format!("{mn} r{dst}, r{object}"),
        Instr::Reuse {
            dst,
            object,
            tag,
            fields,
            ..
        } => {
            let tag_name = prepared.tags.get(*tag).map_or("?", String::as_str);
            format!("{mn} r{dst}, r{object}, {tag_name}({})", fmt_regs(fields))
        }
        Instr::ReuseRecord {
            dst,
            object,
            fields,
        } => format!("{mn} r{dst}, r{object}, {{{}}}", fmt_named(fields)),
        Instr::BoxAggregate { dst, value, .. } => format!("{mn} r{dst}, r{value}"),
        Instr::UnboxBorrow { dst, object } | Instr::UnboxConsume { dst, object } => {
            format!("{mn} r{dst}, r{object}")
        }
        Instr::Project { dst, object, field } => format!("{mn} r{dst}, r{object}.{field}"),
        Instr::ProjectOwned { dst, object, field } => {
            format!("{mn} r{dst}, r{object}.{field} ; [fused: project-owned]")
        }
        Instr::Record { dst, fields, rep } => match rep.c_struct() {
            Some(layout) => format!("{mn} r{dst}, {{{}}} ; c struct {layout}", fmt_named(fields)),
            None => format!("{mn} r{dst}, {{{}}}", fmt_named(fields)),
        },
        Instr::Field {
            dst, object, field, ..
        } => format!("{mn} r{dst}, r{object}.{field}"),
        Instr::FieldSlot {
            dst,
            object,
            field,
            slot,
        } => {
            format!("{mn} r{dst}, r{object}.{field} [{slot}]")
        }
        Instr::Update {
            dst,
            object,
            labels,
            values,
        } => {
            let pairs: Vec<String> = labels
                .iter()
                .zip(values)
                .map(|(l, r)| format!("{l}=r{r}"))
                .collect();
            format!("{mn} r{dst}, r{object}, {{{}}}", pairs.join(", "))
        }
        Instr::Match {
            dst,
            object,
            pattern,
        } => format!("{mn} r{dst}, r{object}, {}", print_pat(pattern)),
        Instr::MatchFlag {
            dst,
            object,
            pattern,
        } => format!(
            "{mn} r{dst}, r{object}, {} ; [fused: match-flag]",
            print_pat(pattern)
        ),
        Instr::MatchBranch {
            object,
            pattern,
            then_pc,
            else_pc,
        } => format!(
            "{mn} r{object}, {}, -> {then_pc:04}, else {else_pc:04} ; [fused: match-branch]",
            print_pat(pattern)
        ),
        _ => return None,
    };
    Some(text)
}

fn format_call_and_cell_instr(
    prepared: &Prepared,
    instr: &Instr,
    regions: &[NativeRegion],
) -> Option<String> {
    let mn = instr.meta().name;
    let text = match instr {
        Instr::Closure {
            dst,
            code,
            captures,
        } => format!("{mn} r{dst}, f{code} [{}]", fmt_regs(captures)),
        Instr::Apply {
            dst,
            function,
            argument,
        } => format!("{mn} r{dst}, r{function}(r{argument})"),
        Instr::TailApply {
            dst,
            function,
            argument,
        } => format!("{mn} r{dst}, r{function}(r{argument}) ; [fused: tail-apply]"),
        Instr::Call { dst, code, args } | Instr::FunctionBoundary { dst, code, args } => {
            format!("{mn} r{dst}, f{code}({})", fmt_regs(args))
        }
        Instr::TailCall { dst, code, args } => {
            format!(
                "{mn} r{dst}, f{code}({}) ; [fused: tail-call]",
                fmt_regs(args)
            )
        }
        Instr::Dictionary { dst, entries } => {
            let fields: Vec<String> = entries
                .iter()
                .map(|(field, reg, _)| {
                    let name = prepared
                        .dictionary_fields
                        .get(*field)
                        .map_or("?", String::as_str);
                    format!("{name}=r{reg}")
                })
                .collect();
            format!("{mn} r{dst}, {{{}}}", fields.join(", "))
        }
        Instr::Method {
            dst,
            dictionary,
            field,
        } => {
            let name = prepared
                .dictionary_fields
                .get(*field)
                .map_or("?", String::as_str);
            format!("{mn} r{dst}, r{dictionary}.{name}")
        }
        Instr::Structure {
            dst,
            object,
            expected,
        } => format!("{mn} r{dst}, r{object}, {expected}"),
        Instr::VarMake { dst, src }
        | Instr::VarGet { dst, var: src }
        | Instr::UnwrapOption { dst, option: src } => format!("{mn} r{dst}, r{src}"),
        Instr::VarSet { dst, var, value } => format!("{mn} r{dst}, r{var}, r{value}"),
        Instr::ReadCell { dst, var } => format!("{mn} r{dst}, r{var} ; [fused: read-cell]"),
        Instr::WriteCell { var, value } => {
            format!("{mn} r{var}, r{value} ; [fused: write-cell]")
        }
        Instr::UpdateCell { var, op, right } => format!(
            "{mn} r{var}, {}, {} ; [fused: update-cell]",
            op.symbol(),
            fmt_source(*right)
        ),
        Instr::Loop {
            dst,
            id,
            code,
            args,
        } => {
            let label = prepared.loops.get(*id).map_or("?", String::as_str);
            let marker = match regions.get(*code) {
                Some(NativeRegion::Candidate | NativeRegion::LoopCandidate) => {
                    " ; [native-region: loop]"
                }
                _ => "",
            };
            format!("{mn} r{dst}, {label}, f{code}({}){marker}", fmt_regs(args))
        }
        Instr::LoopExit { id, value } => {
            let label = prepared.loops.get(*id).map_or("?", String::as_str);
            match value {
                Some(reg) => format!("{mn} {label}, r{reg}"),
                None => format!("loop_continue {label}"),
            }
        }
        _ => return None,
    };
    Some(text)
}

fn format_effect_and_scope_instr(prepared: &Prepared, instr: &Instr) -> Option<String> {
    let mn = instr.meta().name;
    let text = match instr {
        Instr::Try {
            dst,
            body,
            selector,
        } => format!("{mn} r{dst}, body=r{body}, sel=r{selector}"),
        Instr::Handle {
            dst,
            body,
            operations,
            ret,
            errors,
        } => {
            let ops: Vec<String> = operations
                .iter()
                .map(|op| {
                    let name = prepared.operations.get(op.op_id).map_or_else(
                        || format!("op#{}", op.op_id),
                        |o| format!("{}.{}", o.effect, o.op),
                    );
                    format!("{name}=>r{}", op.function)
                })
                .collect();
            let mut extra = String::new();
            if let Some(r) = ret {
                let _ = write!(extra, ", ret=r{r}");
            }
            if let Some(e) = errors {
                let _ = write!(extra, ", err=r{e}");
            }
            format!("{mn} r{dst}, body=r{body}, [{}]{extra}", ops.join(", "))
        }
        Instr::Perform {
            dst,
            op_id,
            dicts,
            args,
        } => {
            let name = prepared.operations.get(*op_id).map_or_else(
                || format!("op#{op_id}"),
                |o| format!("{}.{}", o.effect, o.op),
            );
            if dicts.is_empty() {
                format!("{mn} r{dst}, {name}({})", fmt_regs(args))
            } else {
                format!(
                    "{mn} r{dst}, {name}({}) [dicts: {}]",
                    fmt_regs(args),
                    fmt_regs(dicts)
                )
            }
        }
        Instr::ScopeRun { dst, body: src }
        | Instr::ScopeCurrent { dst, unit: src }
        | Instr::ScopeAddFinalizer { dst, task: src }
        | Instr::ScopeAddFinalizerExit { dst, func: src }
        | Instr::ScopeAddClose { dst, func: src }
        | Instr::Uninterruptible { dst, task: src }
        | Instr::EffectExit { dst, task: src } => format!("{mn} r{dst}, r{src}"),
        Instr::AcquireRelease {
            dst,
            acquire: a,
            release: b,
        }
        | Instr::EffectCatchDefect {
            dst,
            handler: a,
            task: b,
        }
        | Instr::LayerSucceed {
            dst,
            tag: a,
            implementation: b,
        }
        | Instr::LayerMerge {
            dst,
            left: a,
            right: b,
        }
        | Instr::LayerRun {
            dst,
            layer: a,
            body: b,
        } => format!("{mn} r{dst}, r{a}, r{b}"),
        Instr::Bracket {
            dst,
            acquire,
            use_fn,
            release,
        } => format!("{mn} r{dst}, r{acquire}, r{use_fn}, r{release}"),
        Instr::LocalArray { dst, op, args } => format!("{mn} r{dst}, {op:?}({})", fmt_regs(args)),
        Instr::Arena { dst, op, args } => format!("{mn} r{dst}, {op:?}({})", fmt_regs(args)),
        Instr::LayerOp { dst, op, args } => format!("{mn} r{dst}, {op:?}({})", fmt_regs(args)),
        _ => return None,
    };
    Some(text)
}

fn format_async_and_control_instr(instr: &Instr) -> String {
    let mn = instr.meta().name;
    match instr {
        Instr::Task {
            dst,
            code,
            captures,
        } => format!("{mn} r{dst}, f{code} [{}]", fmt_regs(captures)),
        Instr::Within {
            dst,
            owner,
            code,
            args,
        }
        | Instr::WithOwnerEvidence {
            dst,
            owner,
            code,
            args,
        } => format!("{mn} r{dst}, r{owner}, f{code}({})", fmt_regs(args)),
        Instr::GenerateStrict { dst, code, args } => {
            format!("{mn} r{dst}, f{code}({})", fmt_regs(args))
        }
        Instr::GenerateLazy {
            dst,
            code,
            captures,
            limit,
        } => match limit {
            Some(lim) => format!("{mn} r{dst}, f{code} [{}] limit r{lim}", fmt_regs(captures)),
            None => format!("{mn} r{dst}, f{code} [{}]", fmt_regs(captures)),
        },
        Instr::Await { dst, task: src }
        | Instr::Yield { dst, value: src }
        | Instr::SeqOpen { dst, source: src }
        | Instr::SeqNext { dst, iterator: src }
        | Instr::SeqOfList { dst, list: src }
        | Instr::SeqToList { dst, seq: src }
        | Instr::RefMake { dst, src }
        | Instr::RefGet { dst, cell: src }
        | Instr::ArenaMake { dst, unit: src }
        | Instr::ArenaGet { dst, view: src }
        | Instr::LazyForce { dst, lazy: src }
        | Instr::FromResult { dst, src } => format!("{mn} r{dst}, r{src}"),
        Instr::RefSet {
            dst,
            cell: a,
            value: b,
        }
        | Instr::RefModify {
            dst,
            cell: a,
            func: b,
        }
        | Instr::RefSame {
            dst,
            left: a,
            right: b,
        }
        | Instr::ArenaAlloc {
            dst,
            arena: a,
            value: b,
        } => format!("{mn} r{dst}, r{a}, r{b}"),
        Instr::LazyMake { dst, task, local } => {
            format!("{mn} r{dst}, r{task}, local={local}")
        }
        Instr::AsyncOp { dst, op, args } => format!("{mn} r{dst}, {op:?}({})", fmt_regs(args)),
        Instr::Recovery { dst, selected } => match selected {
            Some(sel) => format!("{mn} r{dst}, r{sel}"),
            None => format!("{mn} r{dst}, none"),
        },
        Instr::Raise { src }
        | Instr::Die { src }
        | Instr::FailureRethrow { src }
        | Instr::Return { value: src } => format!("{mn} r{src}"),
        Instr::MatchFail => mn.to_owned(),
        Instr::ReturnUnit => format!("{mn} ; [fused: return-unit]"),
        Instr::Branch {
            condition,
            then_pc,
            else_pc,
        } => format!("{mn} r{condition}, -> {then_pc:04}, else {else_pc:04}"),
        Instr::CompareBranch {
            op,
            left,
            right,
            then_pc,
            else_pc,
        } => format!(
            "{mn} {}, {}, {}, -> {then_pc:04}, else {else_pc:04} ; [fused: compare-branch]",
            op.symbol(),
            fmt_source(*left),
            fmt_source(*right)
        ),
        _ => unreachable!("handled by earlier instruction formatters"),
    }
}

fn fmt_regs(regs: &[usize]) -> String {
    regs.iter()
        .map(|r| format!("r{r}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn fmt_named(fields: &[(String, usize)]) -> String {
    fields
        .iter()
        .map(|(name, reg)| format!("{name}=r{reg}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn fmt_source(src: ValueSource) -> String {
    match src {
        ValueSource::Slot(s) => format!("r{s}"),
        ValueSource::Cell(c) => format!("cell[r{c}]"),
        ValueSource::Immediate(imm) => fmt_imm(imm),
    }
}

fn fmt_imm(imm: Immediate) -> String {
    match imm {
        Immediate::Unit => "()".to_owned(),
        Immediate::Bool(v) => v.to_string(),
        Immediate::Int(v) => v.to_string(),
        Immediate::Int8(v) => format!("{v}i8"),
        Immediate::Int16(v) => format!("{v}i16"),
        Immediate::Int64(v) => format!("{v}i64"),
        Immediate::UInt8(v) => format!("{v}u8"),
        Immediate::UInt16(v) => format!("{v}u16"),
        Immediate::UInt32(v) => format!("{v}u32"),
        Immediate::UInt64(v) => format!("{v}u64"),
        Immediate::Float(v) => format!("{v:?}"),
        Immediate::Float32(v) => format!("{v:?}f32"),
    }
}
