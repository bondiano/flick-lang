//! Exhaustive register-slot read/write visitors for [`Instr`].
//!
//! Every match lists every [`Instr`] variant explicitly with no wildcard arm so
//! adding a new instruction without declaring its slot operands is a compile error.

use super::opcode::{Instr, ValueSource};

fn visit_value_source(src: ValueSource, f: &mut dyn FnMut(usize)) {
    match src {
        ValueSource::Slot(slot) | ValueSource::Cell(slot) => f(slot),
        ValueSource::Immediate(_) => {}
    }
}

impl Instr {
    /// Invokes `f` for every register slot read by this instruction.
    pub fn for_each_read_slot(&self, mut f: impl FnMut(usize)) {
        self.for_each_read_slot_dyn(&mut f);
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive match over every Instr variant"
    )]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    fn for_each_read_slot_dyn(&self, f: &mut dyn FnMut(usize)) {
        match self {
            Self::Literal { .. }
            | Self::String { .. }
            | Self::BigInt { .. }
            | Self::Label { .. }
            | Self::ServiceTag { .. }
            | Self::ReadOwnerEvidence { .. }
            | Self::Global { .. }
            | Self::LoadPool { .. }
            | Self::Jump { .. }
            | Self::MatchFail
            | Self::ReturnUnit => {}
            Self::GuardInlined { callee, .. } => {
                if let Some((fn_slot, _)) = callee {
                    f(*fn_slot);
                }
            }
            Self::Dup { src, .. }
            | Self::Move { src, .. }
            | Self::Drop { src }
            | Self::Not { src, .. }
            | Self::Neg { src, .. }
            | Self::HostIntrinsic { src, .. }
            | Self::DropReuse { object: src, .. }
            | Self::BoxAggregate { value: src, .. }
            | Self::UnboxBorrow { object: src, .. }
            | Self::UnboxConsume { object: src, .. }
            | Self::Project { object: src, .. }
            | Self::ProjectOwned { object: src, .. }
            | Self::UnpackOwned { object: src, .. }
            | Self::Field { object: src, .. }
            | Self::FieldSlot { object: src, .. }
            | Self::Match { object: src, .. }
            | Self::MatchFlag { object: src, .. }
            | Self::MatchBranch { object: src, .. } => {
                f(*src);
            }
            Self::SwitchTag(op) => {
                f(op.object);
            }
            Self::Method {
                dictionary: src, ..
            }
            | Self::Structure { object: src, .. }
            | Self::VarMake { src, .. }
            | Self::VarGet { var: src, .. }
            | Self::ReadCell { var: src, .. }
            | Self::UnwrapOption { option: src, .. }
            | Self::ScopeRun { body: src, .. }
            | Self::ScopeCurrent { unit: src, .. }
            | Self::ScopeAddFinalizer { task: src, .. }
            | Self::ScopeAddFinalizerExit { func: src, .. }
            | Self::ScopeAddClose { func: src, .. }
            | Self::Uninterruptible { task: src, .. }
            | Self::Await { task: src, .. }
            | Self::Yield { value: src, .. }
            | Self::SeqOpen { source: src, .. }
            | Self::SeqNext { iterator: src, .. }
            | Self::SeqNextBranch { iterator: src, .. }
            | Self::SeqOfList { list: src, .. }
            | Self::SeqToList { seq: src, .. }
            | Self::RefMake { src, .. }
            | Self::RefGet { cell: src, .. }
            | Self::ArenaMake { unit: src, .. }
            | Self::ArenaGet { view: src, .. }
            | Self::LazyMake { task: src, .. }
            | Self::LazyForce { lazy: src, .. }
            | Self::EffectExit { task: src, .. }
            | Self::FromResult { src, .. }
            | Self::Raise { src }
            | Self::Die { src }
            | Self::FailureRethrow { src }
            | Self::Return { value: src }
            | Self::Branch { condition: src, .. }
            | Self::PerformScalar { arg: src, .. }
            | Self::PerformUnitMemo { unit: src, .. } => f(*src),
            Self::Binary { left, right, .. }
            | Self::StringPredicate {
                needle: left,
                subject: right,
                ..
            }
            | Self::Apply {
                function: left,
                argument: right,
                ..
            }
            | Self::TailApply {
                function: left,
                argument: right,
                ..
            }
            | Self::VarSet {
                var: left,
                value: right,
                ..
            }
            | Self::WriteCell {
                var: left,
                value: right,
            }
            | Self::Try {
                body: left,
                selector: right,
                ..
            }
            | Self::AcquireRelease {
                acquire: left,
                release: right,
                ..
            }
            | Self::RefSet {
                cell: left,
                value: right,
                ..
            }
            | Self::RefModify {
                cell: left,
                func: right,
                ..
            }
            | Self::RefSame { left, right, .. }
            | Self::ArenaAlloc {
                arena: left,
                value: right,
                ..
            }
            | Self::EffectCatchDefect {
                handler: left,
                task: right,
                ..
            }
            | Self::LayerSucceed {
                tag: left,
                implementation: right,
                ..
            }
            | Self::LayerMerge { left, right, .. }
            | Self::LayerRun {
                layer: left,
                body: right,
                ..
            }
            | Self::ListSortBy {
                cmp: left,
                list: right,
                ..
            }
            | Self::ListGetBranch {
                index: left,
                list: right,
                ..
            }
            | Self::HamtGetBranch {
                key: left,
                map: right,
                ..
            }
            | Self::StringCharCodeAtBranch {
                index: left,
                string: right,
                ..
            }
            | Self::CompareOrdBranch { left, right, .. } => {
                f(*left);
                f(*right);
            }
            Self::Bracket {
                acquire,
                use_fn,
                release,
                ..
            } => {
                f(*acquire);
                f(*use_fn);
                f(*release);
            }
            Self::Compute { left, right, .. } | Self::CompareBranch { left, right, .. } => {
                visit_value_source(*left, f);
                visit_value_source(*right, f);
            }
            Self::IntBit { left, right, .. } => {
                visit_value_source(*left, f);
                if let Some(right) = right {
                    visit_value_source(*right, f);
                }
            }
            Self::UpdateCell { var, right, .. } => {
                f(*var);
                visit_value_source(*right, f);
            }
            Self::Primitive { args, .. }
            | Self::HostService { args, .. }
            | Self::Cli { args, .. }
            | Self::ListCb { args, .. }
            | Self::Closure { captures: args, .. }
            | Self::Call { args, .. }
            | Self::TailCall { args, .. }
            | Self::Loop { args, .. }
            | Self::FunctionBoundary { args, .. }
            | Self::Task { captures: args, .. }
            | Self::GenerateStrict { args, .. }
            | Self::AsyncOp { args, .. }
            | Self::LocalArray { args, .. }
            | Self::Arena { args, .. }
            | Self::LayerOp { args, .. }
            | Self::ReturnMulti { values: args } => {
                for &slot in args {
                    f(slot);
                }
            }
            Self::CallDirect(op) | Self::TailCallDirect(op) => {
                for &slot in &op.args {
                    f(slot);
                }
            }
            #[cfg(not(target_arch = "wasm32"))]
            Self::NativeFfi { args, .. } => {
                for &slot in args {
                    f(slot);
                }
            }
            #[cfg(feature = "vm-plugins")]
            Self::Plugin { args, .. } => {
                for &slot in args {
                    f(slot);
                }
            }
            Self::Construct { fields, dicts, .. } => {
                for &slot in fields.iter().chain(dicts.iter()) {
                    f(slot);
                }
            }
            Self::Reuse {
                object,
                fields,
                dicts,
                ..
            } => {
                f(*object);
                for &slot in fields.iter().chain(dicts.iter()) {
                    f(slot);
                }
            }
            Self::ReuseRecord { object, fields, .. } => {
                f(*object);
                for &(_, slot) in fields {
                    f(slot);
                }
            }
            Self::Record { fields, .. } => {
                for &(_, slot) in fields {
                    f(slot);
                }
            }
            Self::Update { object, values, .. } => {
                f(*object);
                for &slot in values {
                    f(slot);
                }
            }
            Self::Dictionary { entries, .. } => {
                for &(_, slot, _) in entries {
                    f(slot);
                }
            }
            Self::LoopExit { value, .. }
            | Self::Recovery {
                selected: value, ..
            } => {
                if let Some(slot) = value {
                    f(*slot);
                }
            }
            Self::Handle {
                body,
                operations,
                ret,
                errors,
                ..
            } => {
                f(*body);
                for op in operations {
                    f(op.function);
                }
                if let Some(slot) = ret {
                    f(*slot);
                }
                if let Some(slot) = errors {
                    f(*slot);
                }
            }
            Self::Perform { dicts, args, .. } => {
                for &slot in dicts.iter().chain(args.iter()) {
                    f(slot);
                }
            }
            Self::ClosureSpec(op) => {
                for &slot in &op.captures {
                    f(slot);
                }
            }
            Self::TryCall(op) => {
                for &slot in op.args.iter().chain(op.sel_captures.iter()) {
                    f(slot);
                }
            }
            Self::Within { owner, args, .. } | Self::WithOwnerEvidence { owner, args, .. } => {
                f(*owner);
                for &slot in args {
                    f(slot);
                }
            }
            Self::GenerateLazy {
                captures, limit, ..
            } => {
                for &slot in captures {
                    f(slot);
                }
                if let Some(slot) = limit {
                    f(*slot);
                }
            }
        }
    }

    /// Invokes `f` for every register slot written by this instruction.
    pub fn for_each_write_slot(&self, mut f: impl FnMut(usize)) {
        self.for_each_write_slot_dyn(&mut f);
    }

    #[cfg_attr(target_arch = "wasm32", inline(never))]
    fn for_each_write_slot_dyn(&self, f: &mut dyn FnMut(usize)) {
        if let Self::UnpackOwned {
            reuse_dst, dsts, ..
        } = self
        {
            if let Some(slot) = reuse_dst {
                f(*slot);
            }
            for &(_, slot) in dsts {
                f(slot);
            }
            return;
        }
        if let Self::CallDirect(op) | Self::TailCallDirect(op) = self {
            for &slot in &op.dsts {
                f(slot);
            }
            return;
        }
        if let Some(dst) = self.single_dst() {
            f(dst);
        }
    }

    /// Returns the single destination register slot when this instruction writes
    /// exactly one destination (`None` for non-writing instructions and multi-dst
    /// [`Instr::UnpackOwned`]).
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive match over every Instr variant"
    )]
    pub fn single_dst(&self) -> Option<usize> {
        match self {
            Self::Literal { dst, .. }
            | Self::String { dst, .. }
            | Self::BigInt { dst, .. }
            | Self::Label { dst, .. }
            | Self::ServiceTag { dst, .. }
            | Self::ReadOwnerEvidence { dst }
            | Self::Dup { dst, .. }
            | Self::Move { dst, .. }
            | Self::Binary { dst, .. }
            | Self::Compute { dst, .. }
            | Self::Not { dst, .. }
            | Self::Neg { dst, .. }
            | Self::IntBit { dst, .. }
            | Self::Primitive { dst, .. }
            | Self::StringPredicate { dst, .. }
            | Self::HostIntrinsic { dst, .. }
            | Self::HostService { dst, .. }
            | Self::Cli { dst, .. }
            | Self::ListSortBy { dst, .. }
            | Self::ListCb { dst, .. }
            | Self::Construct { dst, .. }
            | Self::DropReuse { dst, .. }
            | Self::Reuse { dst, .. }
            | Self::ReuseRecord { dst, .. }
            | Self::BoxAggregate { dst, .. }
            | Self::UnboxBorrow { dst, .. }
            | Self::UnboxConsume { dst, .. }
            | Self::Project { dst, .. }
            | Self::ProjectOwned { dst, .. }
            | Self::Record { dst, .. }
            | Self::Field { dst, .. }
            | Self::FieldSlot { dst, .. }
            | Self::Update { dst, .. }
            | Self::Match { dst, .. }
            | Self::MatchFlag { dst, .. }
            | Self::Closure { dst, .. }
            | Self::Apply { dst, .. }
            | Self::TailApply { dst, .. }
            | Self::Call { dst, .. }
            | Self::TailCall { dst, .. }
            | Self::Global { dst, .. }
            | Self::Dictionary { dst, .. }
            | Self::Method { dst, .. }
            | Self::Structure { dst, .. }
            | Self::LoadPool { dst, .. }
            | Self::VarMake { dst, .. }
            | Self::VarGet { dst, .. }
            | Self::VarSet { dst, .. }
            | Self::ReadCell { dst, .. }
            | Self::Loop { dst, .. }
            | Self::FunctionBoundary { dst, .. }
            | Self::UnwrapOption { dst, .. }
            | Self::Try { dst, .. }
            | Self::Handle { dst, .. }
            | Self::Perform { dst, .. }
            | Self::PerformScalar { dst, .. }
            | Self::PerformUnitMemo { dst, .. }
            | Self::ScopeRun { dst, .. }
            | Self::ScopeCurrent { dst, .. }
            | Self::ScopeAddFinalizer { dst, .. }
            | Self::ScopeAddFinalizerExit { dst, .. }
            | Self::ScopeAddClose { dst, .. }
            | Self::AcquireRelease { dst, .. }
            | Self::Bracket { dst, .. }
            | Self::Uninterruptible { dst, .. }
            | Self::Task { dst, .. }
            | Self::Await { dst, .. }
            | Self::Within { dst, .. }
            | Self::WithOwnerEvidence { dst, .. }
            | Self::GenerateStrict { dst, .. }
            | Self::GenerateLazy { dst, .. }
            | Self::Yield { dst, .. }
            | Self::SeqOpen { dst, .. }
            | Self::SeqNext { dst, .. }
            | Self::SeqOfList { dst, .. }
            | Self::SeqToList { dst, .. }
            | Self::RefMake { dst, .. }
            | Self::RefGet { dst, .. }
            | Self::RefSet { dst, .. }
            | Self::RefModify { dst, .. }
            | Self::RefSame { dst, .. }
            | Self::ArenaMake { dst, .. }
            | Self::ArenaAlloc { dst, .. }
            | Self::ArenaGet { dst, .. }
            | Self::LazyMake { dst, .. }
            | Self::LazyForce { dst, .. }
            | Self::EffectExit { dst, .. }
            | Self::EffectCatchDefect { dst, .. }
            | Self::LayerSucceed { dst, .. }
            | Self::LayerMerge { dst, .. }
            | Self::LayerRun { dst, .. }
            | Self::AsyncOp { dst, .. }
            | Self::LocalArray { dst, .. }
            | Self::Arena { dst, .. }
            | Self::LayerOp { dst, .. }
            | Self::Recovery { dst, .. }
            | Self::FromResult { dst, .. } => Some(*dst),
            Self::ClosureSpec(op) => Some(op.dst),
            Self::TryCall(op) => Some(op.dst),
            Self::CallDirect(op) | Self::TailCallDirect(op) => {
                if op.dsts.len() == 1 {
                    Some(op.dsts[0])
                } else {
                    None
                }
            }
            Self::ListGetBranch { dst, .. }
            | Self::StringCharCodeAtBranch { dst, .. }
            | Self::SeqNextBranch { dst, .. }
            | Self::HamtGetBranch { dst, .. } => *dst,
            #[cfg(not(target_arch = "wasm32"))]
            Self::NativeFfi { dst, .. } => Some(*dst),
            #[cfg(feature = "vm-plugins")]
            Self::Plugin { dst, .. } => Some(*dst),
            Self::Drop { .. }
            | Self::WriteCell { .. }
            | Self::UpdateCell { .. }
            | Self::LoopExit { .. }
            | Self::MatchBranch { .. }
            | Self::Raise { .. }
            | Self::Die { .. }
            | Self::FailureRethrow { .. }
            | Self::MatchFail
            | Self::Return { .. }
            | Self::ReturnUnit
            | Self::ReturnMulti { .. }
            | Self::Branch { .. }
            | Self::CompareBranch { .. }
            | Self::CompareOrdBranch { .. }
            | Self::SwitchTag(_)
            | Self::Jump { .. }
            | Self::GuardInlined { .. }
            | Self::UnpackOwned { .. } => None,
        }
    }
}
