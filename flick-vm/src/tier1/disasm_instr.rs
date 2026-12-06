//! Instruction formatting helpers for tier-1 bytecode disassembly.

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
    let text = match instr {
        Instr::Literal { dst, value } => format!("lit r{dst}, {}", fmt_imm(*value)),
        Instr::String { dst, value } => format!("str r{dst}, {value:?}"),
        Instr::BigInt { dst, value } => format!("bigint r{dst}, {value}n"),
        Instr::Label { dst, value } => format!("label r{dst}, #{value}"),
        Instr::ServiceTag { dst, key } => format!("service_tag r{dst}, {key:?}"),
        Instr::ReadOwnerEvidence { dst } => format!("read_owner_evidence r{dst}"),
        Instr::Dup { src, dst } => format!("dup r{dst}, r{src}"),
        Instr::Drop { src } => format!("drop r{src}"),
        Instr::Binary {
            dst,
            op,
            left,
            right,
        } => format!("bin r{dst}, {}, r{left}, r{right}", op.symbol()),
        Instr::Compute {
            dst,
            op,
            left,
            right,
        } => format!(
            "compute r{dst}, {}, {}, {} ; [fused: compute]",
            op.symbol(),
            fmt_source(*left),
            fmt_source(*right)
        ),
        Instr::Not { dst, src } => format!("not r{dst}, r{src}"),
        Instr::Neg { dst, num, src } => format!("neg.{num:?} r{dst}, r{src}"),
        Instr::Primitive { dst, kind, args } => {
            format!("prim r{dst}, {kind:?}({})", fmt_regs(args))
        }
        Instr::StringPredicate {
            dst,
            kind,
            needle,
            subject,
        } => format!("str_pred r{dst}, {kind:?}(r{needle}, r{subject})"),
        Instr::HostIntrinsic { dst, kind, src } => format!("host_prim r{dst}, {kind:?}(r{src})"),
        Instr::HostService { dst, op, args } => {
            format!("host_service r{dst}, {op:?}({})", fmt_regs(args))
        }
        Instr::Cli { dst, op, args } => format!("cli r{dst}, {op:?}({})", fmt_regs(args)),
        #[cfg(not(target_arch = "wasm32"))]
        Instr::NativeFfi { dst, call, args } => {
            let sym = prepared.native_calls.get(*call).map_or_else(
                || format!("ffi#{call}"),
                |s| format!("{}.{}", s.module, s.name),
            );
            format!("native_ffi r{dst}, {sym}({})", fmt_regs(args))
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
            format!("plugin r{dst}, {kind} {plugin}.{name}({})", fmt_regs(args))
        }
        Instr::Global { dst, global } => {
            let name = prepared.global_names.get(*global).map_or_else(
                || format!("g{global}"),
                |n| format!("{}.{}", n.module, n.name),
            );
            format!("global r{dst}, {name}")
        }
        _ => return None,
    };
    Some(text)
}

fn format_data_instr(prepared: &Prepared, instr: &Instr) -> Option<String> {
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
                format!("construct r{dst}, {tag_name}({})", fmt_regs(fields))
            } else {
                format!(
                    "construct r{dst}, {tag_name}({}) [dicts: {}]",
                    fmt_regs(fields),
                    fmt_regs(dicts)
                )
            }
        }
        Instr::DropReuse { dst, object } => format!("drop_reuse r{dst}, r{object}"),
        Instr::Reuse {
            dst,
            object,
            tag,
            fields,
            ..
        } => {
            let tag_name = prepared.tags.get(*tag).map_or("?", String::as_str);
            format!("reuse r{dst}, r{object}, {tag_name}({})", fmt_regs(fields))
        }
        Instr::ReuseRecord {
            dst,
            object,
            fields,
        } => format!("reuse_record r{dst}, r{object}, {{{}}}", fmt_named(fields)),
        Instr::BoxAggregate { dst, value, .. } => format!("box r{dst}, r{value}"),
        Instr::UnboxBorrow { dst, object } => format!("unbox_borrow r{dst}, r{object}"),
        Instr::UnboxConsume { dst, object } => format!("unbox_consume r{dst}, r{object}"),
        Instr::Project { dst, object, field } => format!("project r{dst}, r{object}.{field}"),
        Instr::ProjectOwned { dst, object, field } => {
            format!("project_owned r{dst}, r{object}.{field} ; [fused: project-owned]")
        }
        Instr::Record { dst, fields } => format!("record r{dst}, {{{}}}", fmt_named(fields)),
        Instr::Field {
            dst, object, field, ..
        } => format!("field r{dst}, r{object}.{field}"),
        Instr::FieldSlot {
            dst,
            object,
            field,
            slot,
        } => {
            format!("field_slot r{dst}, r{object}.{field} [{slot}]")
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
            format!("update r{dst}, r{object}, {{{}}}", pairs.join(", "))
        }
        Instr::Match {
            dst,
            object,
            pattern,
        } => format!("match r{dst}, r{object}, {}", print_pat(pattern)),
        Instr::MatchFlag {
            dst,
            object,
            pattern,
        } => format!(
            "match_flag r{dst}, r{object}, {} ; [fused: match-flag]",
            print_pat(pattern)
        ),
        Instr::MatchBranch {
            object,
            pattern,
            then_pc,
            else_pc,
        } => format!(
            "match_branch r{object}, {}, -> {then_pc:04}, else {else_pc:04} ; [fused: match-branch]",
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
    let text = match instr {
        Instr::Closure {
            dst,
            code,
            captures,
        } => format!("closure r{dst}, f{code} [{}]", fmt_regs(captures)),
        Instr::Apply {
            dst,
            function,
            argument,
        } => format!("apply r{dst}, r{function}(r{argument})"),
        Instr::TailApply {
            dst,
            function,
            argument,
        } => format!("tail_apply r{dst}, r{function}(r{argument}) ; [fused: tail-apply]"),
        Instr::Call { dst, code, args } => format!("call r{dst}, f{code}({})", fmt_regs(args)),
        Instr::TailCall { dst, code, args } => {
            format!(
                "tail_call r{dst}, f{code}({}) ; [fused: tail-call]",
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
            format!("dict r{dst}, {{{}}}", fields.join(", "))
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
            format!("method r{dst}, r{dictionary}.{name}")
        }
        Instr::Structure {
            dst,
            object,
            expected,
        } => format!("structure r{dst}, r{object}, {expected}"),
        Instr::VarMake { dst, src } => format!("var_make r{dst}, r{src}"),
        Instr::VarGet { dst, var } => format!("var_get r{dst}, r{var}"),
        Instr::VarSet { dst, var, value } => format!("var_set r{dst}, r{var}, r{value}"),
        Instr::ReadCell { dst, var } => format!("read_cell r{dst}, r{var} ; [fused: read-cell]"),
        Instr::WriteCell { var, value } => {
            format!("write_cell r{var}, r{value} ; [fused: write-cell]")
        }
        Instr::UpdateCell { var, op, right } => format!(
            "update_cell r{var}, {}, {} ; [fused: update-cell]",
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
            format!("loop r{dst}, {label}, f{code}({}){marker}", fmt_regs(args))
        }
        Instr::LoopExit { id, value } => {
            let label = prepared.loops.get(*id).map_or("?", String::as_str);
            match value {
                Some(reg) => format!("loop_exit {label}, r{reg}"),
                None => format!("loop_continue {label}"),
            }
        }
        Instr::FunctionBoundary { dst, code, args } => {
            format!("fn_boundary r{dst}, f{code}({})", fmt_regs(args))
        }
        Instr::UnwrapOption { dst, option } => format!("unwrap_option r{dst}, r{option}"),
        _ => return None,
    };
    Some(text)
}

fn format_effect_and_scope_instr(prepared: &Prepared, instr: &Instr) -> Option<String> {
    let text = match instr {
        Instr::Try {
            dst,
            body,
            selector,
        } => format!("try r{dst}, body=r{body}, sel=r{selector}"),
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
            format!("handle r{dst}, body=r{body}, [{}]{extra}", ops.join(", "))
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
                format!("perform r{dst}, {name}({})", fmt_regs(args))
            } else {
                format!(
                    "perform r{dst}, {name}({}) [dicts: {}]",
                    fmt_regs(args),
                    fmt_regs(dicts)
                )
            }
        }
        Instr::ScopeRun { dst, body } => format!("scope_run r{dst}, r{body}"),
        Instr::ScopeCurrent { dst, unit } => format!("scope_current r{dst}, r{unit}"),
        Instr::ScopeAddFinalizer { dst, task } => format!("scope_add_finalizer r{dst}, r{task}"),
        Instr::ScopeAddFinalizerExit { dst, func } => {
            format!("scope_add_finalizer_exit r{dst}, r{func}")
        }
        Instr::ScopeAddClose { dst, func } => format!("scope_add_close r{dst}, r{func}"),
        Instr::AcquireRelease {
            dst,
            acquire,
            release,
        } => format!("acquire_release r{dst}, r{acquire}, r{release}"),
        Instr::Bracket {
            dst,
            acquire,
            use_fn,
            release,
        } => format!("bracket r{dst}, r{acquire}, r{use_fn}, r{release}"),
        Instr::Uninterruptible { dst, task } => format!("uninterruptible r{dst}, r{task}"),
        Instr::EffectExit { dst, task } => format!("effect_exit r{dst}, r{task}"),
        Instr::EffectCatchDefect { dst, handler, task } => {
            format!("effect_catch_defect r{dst}, r{handler}, r{task}")
        }
        Instr::LayerSucceed {
            dst,
            tag,
            implementation,
        } => format!("layer_succeed r{dst}, r{tag}, r{implementation}"),
        Instr::LayerMerge { dst, left, right } => format!("layer_merge r{dst}, r{left}, r{right}"),
        Instr::LayerRun { dst, layer, body } => format!("layer_run r{dst}, r{layer}, r{body}"),
        Instr::LayerOp { dst, op, args } => format!("layer_op r{dst}, {op:?}({})", fmt_regs(args)),
        _ => return None,
    };
    Some(text)
}

fn format_async_and_control_instr(instr: &Instr) -> String {
    match instr {
        Instr::Task {
            dst,
            code,
            captures,
        } => format!("task r{dst}, f{code} [{}]", fmt_regs(captures)),
        Instr::Await { dst, task } => format!("await r{dst}, r{task}"),
        Instr::Within {
            dst,
            owner,
            code,
            args,
        } => format!("within r{dst}, r{owner}, f{code}({})", fmt_regs(args)),
        Instr::WithOwnerEvidence {
            dst,
            owner,
            code,
            args,
        } => format!(
            "with_owner_evidence r{dst}, r{owner}, f{code}({})",
            fmt_regs(args)
        ),
        Instr::GenerateStrict { dst, code, args } => {
            format!("gen_strict r{dst}, f{code}({})", fmt_regs(args))
        }
        Instr::GenerateLazy {
            dst,
            code,
            captures,
            limit,
        } => match limit {
            Some(lim) => format!(
                "gen_lazy r{dst}, f{code} [{}] limit r{lim}",
                fmt_regs(captures)
            ),
            None => format!("gen_lazy r{dst}, f{code} [{}]", fmt_regs(captures)),
        },
        Instr::Yield { dst, value } => format!("yield r{dst}, r{value}"),
        Instr::SeqOpen { dst, source } => format!("seq_open r{dst}, r{source}"),
        Instr::SeqNext { dst, iterator } => format!("seq_next r{dst}, r{iterator}"),
        Instr::SeqOfList { dst, list } => format!("seq_of_list r{dst}, r{list}"),
        Instr::SeqToList { dst, seq } => format!("seq_to_list r{dst}, r{seq}"),
        Instr::RefMake { dst, src } => format!("ref_make r{dst}, r{src}"),
        Instr::RefGet { dst, cell } => format!("ref_get r{dst}, r{cell}"),
        Instr::RefSet { dst, cell, value } => format!("ref_set r{dst}, r{cell}, r{value}"),
        Instr::RefModify { dst, cell, func } => format!("ref_modify r{dst}, r{cell}, r{func}"),
        Instr::RefSame { dst, left, right } => format!("ref_same r{dst}, r{left}, r{right}"),
        Instr::ArenaMake { dst, unit } => format!("arena_make r{dst}, r{unit}"),
        Instr::ArenaAlloc { dst, arena, value } => {
            format!("arena_alloc r{dst}, r{arena}, r{value}")
        }
        Instr::ArenaGet { dst, view } => format!("arena_get r{dst}, r{view}"),
        Instr::LazyMake { dst, task, local } => {
            format!("lazy_make r{dst}, r{task}, local={local}")
        }
        Instr::LazyForce { dst, lazy } => format!("lazy_force r{dst}, r{lazy}"),
        Instr::AsyncOp { dst, op, args } => format!("async_op r{dst}, {op:?}({})", fmt_regs(args)),
        Instr::Recovery { dst, selected } => match selected {
            Some(sel) => format!("recovery r{dst}, r{sel}"),
            None => format!("recovery r{dst}, none"),
        },
        Instr::FromResult { dst, src } => format!("from_result r{dst}, r{src}"),
        Instr::Raise { src } => format!("raise r{src}"),
        Instr::Die { src } => format!("die r{src}"),
        Instr::FailureRethrow { src } => format!("rethrow r{src}"),
        Instr::MatchFail => "match_fail".to_owned(),
        Instr::Return { value } => format!("return r{value}"),
        Instr::ReturnUnit => "return_unit ; [fused: return-unit]".to_owned(),
        Instr::Branch {
            condition,
            then_pc,
            else_pc,
        } => format!("branch r{condition}, -> {then_pc:04}, else {else_pc:04}"),
        Instr::CompareBranch {
            op,
            left,
            right,
            then_pc,
            else_pc,
        } => format!(
            "cmp_branch {}, {}, {}, -> {then_pc:04}, else {else_pc:04} ; [fused: compare-branch]",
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
