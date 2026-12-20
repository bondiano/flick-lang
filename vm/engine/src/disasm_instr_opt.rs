//! Disassembly formatting for `#981` preparation-optimized instructions.
//!
//! Canonical mnemonics are derived from [`Instr::meta`].

use super::opcode::{Instr, Prepared};

#[expect(
    clippy::too_many_lines,
    reason = "single exhaustive formatter over preparation-optimized bytecode opcodes"
)]
pub(super) fn format_opt_instr(prepared: &Prepared, instr: &Instr) -> Option<String> {
    let mn = instr.meta().name;
    let text = match instr {
        Instr::LoadPool {
            dst,
            pool_id,
            hit_pc,
        } => format!("{mn} r{dst}, pool[{pool_id}], -> {hit_pc:04} ; [fused: closed-dict]"),
        Instr::ClosureSpec(op) => {
            let (dst, base_code, spec_code, captures, hoisted) = (
                &op.dst,
                &op.base_code,
                &op.spec_code,
                &op.captures,
                &op.hoisted,
            );
            let caps = captures
                .iter()
                .map(|r| format!("r{r}"))
                .collect::<Vec<_>>()
                .join(", ");
            let hoist_desc = hoisted
                .iter()
                .map(|&(src, fid)| {
                    let fname = prepared
                        .dictionary_fields
                        .get(fid)
                        .map_or("?", String::as_str);
                    format!("{src}.{fname}")
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "{mn} r{dst}, f{spec_code} (fallback f{base_code}), [{caps}], hoist=[{hoist_desc}] ; [fused: closure-spec]"
            )
        }
        Instr::Move { dst, src } => format!("{mn} r{dst}, r{src} ; [fused: short-apply]"),
        Instr::Jump { target } => format!("{mn} -> {target:04}"),
        Instr::GuardInlined { callee, miss_pc } => match callee {
            Some((fn_slot, expected_code)) => format!(
                "{mn} r{fn_slot} == f{expected_code}, miss -> {miss_pc:04} ; [fused: short-apply]"
            ),
            None => format!("{mn} call, miss -> {miss_pc:04} ; [fused: short-apply]"),
        },
        Instr::UnpackOwned {
            object,
            reuse_dst,
            dsts,
            hit_pc,
        } => {
            let fields_str = dsts
                .iter()
                .map(|&(f, d)| format!("{f}->r{d}"))
                .collect::<Vec<_>>()
                .join(", ");
            let reuse_str = reuse_dst.map_or_else(String::new, |r| format!(", reuse=r{r}"));
            format!(
                "{mn} r{object}, [{fields_str}]{reuse_str}, -> {hit_pc:04} ; [fused: owned-proj]"
            )
        }
        Instr::PerformScalar { dst, op_id, arg } => {
            let op_desc = prepared.operations.get(*op_id).map_or_else(
                || format!("op#{op_id}"),
                |o| format!("{}.{}", o.effect, o.op),
            );
            format!("{mn} r{dst}, {op_desc}(r{arg}) ; [fused: scalar-handler]")
        }
        Instr::PerformUnitMemo { dst, op_id, unit } => {
            let op_desc = prepared.operations.get(*op_id).map_or_else(
                || format!("op#{op_id}"),
                |o| format!("{}.{}", o.effect, o.op),
            );
            format!("{mn} r{dst}, {op_desc}(r{unit}) ; [fused: unit-memo]")
        }
        Instr::TryCall(op) => {
            let arg_list = op
                .args
                .iter()
                .map(|r| format!("r{r}"))
                .collect::<Vec<_>>()
                .join(", ");
            let sel_caps = op
                .sel_captures
                .iter()
                .map(|r| format!("r{r}"))
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "{mn} r{}, f{}({arg_list}) (body f{}), sel=f{}[{sel_caps}], -> {:04} ; [fused: try-call]",
                op.dst, op.callee_code, op.body_code, op.sel_code, op.hit_pc
            )
        }
        Instr::CallDirect(op) | Instr::TailCallDirect(op) => {
            let dst_list = op
                .dsts
                .iter()
                .map(|r| format!("r{r}"))
                .collect::<Vec<_>>()
                .join(", ");
            let arg_list = op
                .args
                .iter()
                .map(|r| format!("r{r}"))
                .collect::<Vec<_>>()
                .join(", ");
            let tag = if op.dsts.len() > 1 {
                "scalar-call"
            } else {
                "direct-call"
            };
            format!(
                "{mn} ({dst_list}), f{}({arg_list}), -> {:04} ; [fused: {tag}]",
                op.code, op.hit_pc
            )
        }
        Instr::ReturnMulti { values } => {
            let val_list = values
                .iter()
                .map(|r| format!("r{r}"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{mn} ({val_list}) ; [fused: scalar-return]")
        }
        Instr::ListGetBranch {
            dst,
            index,
            list,
            some_pc,
            none_pc,
        } => {
            let d = dst.map_or_else(|| "_".to_owned(), |r| format!("r{r}"));
            format!(
                "{mn} {d}, r{list}[r{index}], -> {some_pc:04}, else {none_pc:04} ; [fused: list-get]"
            )
        }
        Instr::StringCharCodeAtBranch {
            kind,
            dst,
            index,
            string,
            some_pc,
            none_pc,
        } => {
            let d = dst.map_or_else(|| "_".to_owned(), |r| format!("r{r}"));
            let tag = kind.fusion_tag();
            format!(
                "{mn} {d}, r{string}[r{index}], -> {some_pc:04}, else {none_pc:04} ; [fused: {tag}]"
            )
        }
        Instr::CompareOrdBranch {
            left,
            right,
            lt_pc,
            eq_pc,
            gt_pc,
        } => {
            format!(
                "{mn} r{left}, r{right}, lt -> {lt_pc:04}, eq -> {eq_pc:04}, gt -> {gt_pc:04} ; [fused: compare-ord]"
            )
        }
        Instr::SeqNextBranch {
            dst,
            iterator,
            some_pc,
            none_pc,
            fallback_pc,
        } => {
            let d = dst.map_or_else(|| "_".to_owned(), |r| format!("r{r}"));
            format!(
                "{mn} {d}, r{iterator}, -> {some_pc:04}, else {none_pc:04}, fb {fallback_pc:04} ; [fused: seq-next]"
            )
        }
        Instr::HamtGetBranch {
            dst,
            key,
            map,
            some_pc,
            none_pc,
            fallback_pc,
        } => {
            let d = dst.map_or_else(|| "_".to_owned(), |r| format!("r{r}"));
            format!(
                "{mn} {d}, r{map}[r{key}], -> {some_pc:04}, else {none_pc:04}, fb {fallback_pc:04} ; [fused: hamt-get]"
            )
        }
        Instr::SwitchTag(op) => {
            let arms = op
                .arms
                .iter()
                .map(|arm| {
                    let tname = prepared.tags.get(arm.tag).map_or("?", String::as_str);
                    format!("{tname} -> {:04}", arm.target_pc)
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "{mn} r{}, [{arms}], default -> {:04} ; [fused: switch-tag]",
                op.object, op.default_pc
            )
        }
        _ => return None,
    };
    Some(text)
}
