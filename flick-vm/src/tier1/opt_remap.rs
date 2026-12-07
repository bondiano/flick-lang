//! Register-slot and relative-PC remapping for spliced bytecode templates (`#981`).

use super::opcode::{ClosureSpecOp, Instr, TryCallOp, ValueSource};

#[allow(clippy::too_many_lines)]
pub(super) fn remap_tpl_instr(instr: &Instr, m: &[usize], pc_offset: usize) -> Instr {
    let ms = |vs: ValueSource| match vs {
        ValueSource::Slot(s) => ValueSource::Slot(m[s]),
        other => other,
    };
    match instr {
        Instr::Literal { dst, value } => Instr::Literal {
            dst: m[*dst],
            value: *value,
        },
        Instr::String { dst, value } => Instr::String {
            dst: m[*dst],
            value: value.clone(),
        },
        Instr::BigInt { dst, value } => Instr::BigInt {
            dst: m[*dst],
            value: value.clone(),
        },
        Instr::Label { dst, value } => Instr::Label {
            dst: m[*dst],
            value: value.clone(),
        },
        Instr::ServiceTag { dst, key } => Instr::ServiceTag {
            dst: m[*dst],
            key: key.clone(),
        },
        Instr::Dup { src, dst } => Instr::Dup {
            src: m[*src],
            dst: m[*dst],
        },
        Instr::Move { dst, src } => Instr::Move {
            dst: m[*dst],
            src: m[*src],
        },
        Instr::Drop { src } => Instr::Drop { src: m[*src] },
        Instr::Binary {
            dst,
            op,
            left,
            right,
        } => Instr::Binary {
            dst: m[*dst],
            op: *op,
            left: m[*left],
            right: m[*right],
        },
        Instr::Compute {
            dst,
            op,
            left,
            right,
        } => Instr::Compute {
            dst: m[*dst],
            op: *op,
            left: ms(*left),
            right: ms(*right),
        },
        Instr::Not { dst, src } => Instr::Not {
            dst: m[*dst],
            src: m[*src],
        },
        Instr::Neg { dst, num, src } => Instr::Neg {
            dst: m[*dst],
            num: *num,
            src: m[*src],
        },
        Instr::StringPredicate {
            dst,
            kind,
            needle,
            subject,
        } => Instr::StringPredicate {
            dst: m[*dst],
            kind: *kind,
            needle: m[*needle],
            subject: m[*subject],
        },
        Instr::Construct {
            dst,
            tag,
            fields,
            dicts,
            rep,
            layout,
        } => Instr::Construct {
            dst: m[*dst],
            tag: *tag,
            fields: fields.iter().map(|&s| m[s]).collect(),
            dicts: dicts.iter().map(|&s| m[s]).collect(),
            rep: *rep,
            layout: layout.clone(),
        },
        Instr::DropReuse { dst, object } => Instr::DropReuse {
            dst: m[*dst],
            object: m[*object],
        },
        Instr::Reuse {
            dst,
            object,
            tag,
            fields,
            dicts,
            layout,
        } => Instr::Reuse {
            dst: m[*dst],
            object: m[*object],
            tag: *tag,
            fields: fields.iter().map(|&s| m[s]).collect(),
            dicts: dicts.iter().map(|&s| m[s]).collect(),
            layout: layout.clone(),
        },
        Instr::ReuseRecord {
            dst,
            object,
            fields,
        } => Instr::ReuseRecord {
            dst: m[*dst],
            object: m[*object],
            fields: fields.iter().map(|(k, s)| (k.clone(), m[*s])).collect(),
        },
        Instr::BoxAggregate { dst, value, layout } => Instr::BoxAggregate {
            dst: m[*dst],
            value: m[*value],
            layout: layout.clone(),
        },
        Instr::UnboxBorrow { dst, object } => Instr::UnboxBorrow {
            dst: m[*dst],
            object: m[*object],
        },
        Instr::UnboxConsume { dst, object } => Instr::UnboxConsume {
            dst: m[*dst],
            object: m[*object],
        },
        Instr::Project { dst, object, field } => Instr::Project {
            dst: m[*dst],
            object: m[*object],
            field: *field,
        },
        Instr::ProjectOwned { dst, object, field } => Instr::ProjectOwned {
            dst: m[*dst],
            object: m[*object],
            field: *field,
        },
        Instr::Record { dst, fields } => Instr::Record {
            dst: m[*dst],
            fields: fields.iter().map(|(k, s)| (k.clone(), m[*s])).collect(),
        },
        Instr::Field {
            dst,
            object,
            field,
            site,
        } => Instr::Field {
            dst: m[*dst],
            object: m[*object],
            field: field.clone(),
            site: *site,
        },
        Instr::FieldSlot {
            dst,
            object,
            field,
            slot,
        } => Instr::FieldSlot {
            dst: m[*dst],
            object: m[*object],
            field: field.clone(),
            slot: *slot,
        },
        Instr::Update {
            dst,
            object,
            labels,
            values,
        } => Instr::Update {
            dst: m[*dst],
            object: m[*object],
            labels: labels.clone(),
            values: values.iter().map(|&s| m[s]).collect(),
        },
        Instr::Match {
            dst,
            object,
            pattern,
        } => Instr::Match {
            dst: m[*dst],
            object: m[*object],
            pattern: pattern.clone(),
        },
        Instr::MatchFlag {
            dst,
            object,
            pattern,
        } => Instr::MatchFlag {
            dst: m[*dst],
            object: m[*object],
            pattern: pattern.clone(),
        },
        Instr::MatchBranch {
            object,
            pattern,
            then_pc,
            else_pc,
        } => Instr::MatchBranch {
            object: m[*object],
            pattern: pattern.clone(),
            then_pc: *then_pc + pc_offset,
            else_pc: *else_pc + pc_offset,
        },
        Instr::Closure {
            dst,
            code,
            captures,
        } => Instr::Closure {
            dst: m[*dst],
            code: *code,
            captures: captures.iter().map(|&s| m[s]).collect(),
        },
        Instr::ClosureSpec(op) => Instr::ClosureSpec(Box::new(ClosureSpecOp {
            dst: m[op.dst],
            base_code: op.base_code,
            spec_code: op.spec_code,
            captures: op.captures.iter().map(|&s| m[s]).collect(),
            guard_globals: op.guard_globals.clone(),
            kept_captures: op.kept_captures.clone(),
            hoisted: op.hoisted.clone(),
            hit_pc: op.hit_pc,
        })),
        Instr::Dictionary { dst, entries } => Instr::Dictionary {
            dst: m[*dst],
            entries: entries.iter().map(|&(fid, s, g)| (fid, m[s], g)).collect(),
        },
        Instr::Method {
            dst,
            dictionary,
            field,
        } => Instr::Method {
            dst: m[*dst],
            dictionary: m[*dictionary],
            field: *field,
        },
        Instr::Structure {
            dst,
            object,
            expected,
        } => Instr::Structure {
            dst: m[*dst],
            object: m[*object],
            expected: *expected,
        },
        Instr::LoadPool {
            dst,
            pool_id,
            hit_pc,
        } => Instr::LoadPool {
            dst: m[*dst],
            pool_id: *pool_id,
            hit_pc: *hit_pc + pc_offset,
        },
        Instr::UnpackOwned {
            object,
            reuse_dst,
            dsts,
            hit_pc,
        } => Instr::UnpackOwned {
            object: m[*object],
            reuse_dst: reuse_dst.map(|s| m[s]),
            dsts: dsts.iter().map(|&(f, d)| (f, m[d])).collect(),
            hit_pc: *hit_pc + pc_offset,
        },
        Instr::Call { dst, code, args } => Instr::Call {
            dst: m[*dst],
            code: *code,
            args: args.iter().map(|&s| m[s]).collect(),
        },
        Instr::TailCall { dst, code, args } => Instr::TailCall {
            dst: m[*dst],
            code: *code,
            args: args.iter().map(|&s| m[s]).collect(),
        },
        Instr::Apply {
            dst,
            function,
            argument,
        } => Instr::Apply {
            dst: m[*dst],
            function: m[*function],
            argument: m[*argument],
        },
        Instr::TailApply {
            dst,
            function,
            argument,
        } => Instr::TailApply {
            dst: m[*dst],
            function: m[*function],
            argument: m[*argument],
        },
        Instr::PerformScalar { dst, op_id, arg } => Instr::PerformScalar {
            dst: m[*dst],
            op_id: *op_id,
            arg: m[*arg],
        },
        Instr::PerformUnitMemo { dst, op_id, unit } => Instr::PerformUnitMemo {
            dst: m[*dst],
            op_id: *op_id,
            unit: m[*unit],
        },
        Instr::TryCall(op) => Instr::TryCall(Box::new(TryCallOp {
            dst: m[op.dst],
            body_code: op.body_code,
            callee_code: op.callee_code,
            callee_captures: op.callee_captures,
            guard_globals: op.guard_globals.clone(),
            args: op.args.iter().map(|&s| m[s]).collect(),
            sel_code: op.sel_code,
            sel_captures: op.sel_captures.iter().map(|&s| m[s]).collect(),
            hit_pc: op.hit_pc + pc_offset,
        })),
        Instr::MatchFail => Instr::MatchFail,
        other => other.clone(),
    }
}
