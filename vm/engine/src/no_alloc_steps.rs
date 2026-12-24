//! What each instruction of a function under `@no_alloc` does with memory.
//! Only instructions known to take none pass; the others are named.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::BinOp;
use flick_core::ir::memory::{
    BytesIntrinsic, DebugIntrinsic, FixedWidthIntrinsic, FloatIntrinsic, IntIntrinsic, Intrinsic,
    ListIntrinsic, LocalArrayIntrinsic, MemorySpan, ValueRep,
};
use flick_core::numeric::Num;
use flick_vm_core::flat::FlatVal;

use super::opcode::{Immediate, Instr, MAX_TAIL_ARGS, Prepared, ValueSource};
use super::opcode_meta::ControlFlow;

/// A function that a covered one enters.
#[derive(Debug, Clone, Copy)]
pub(super) enum Step {
    Call {
        code: usize,
        results: usize,
    },
    /// Its frame takes the place of the caller's.
    Tail(usize),
}

impl Step {
    pub(super) const fn target(self) -> usize {
        match self {
            Self::Call { code, .. } | Self::Tail(code) => code,
        }
    }
}

pub(super) struct Refusal {
    pub(super) at: Option<MemorySpan>,
    pub(super) why: &'static str,
}

const ALLOCATES: &str = "allocates memory";
const UNKNOWN_CALLEE: &str = "applies a function value, whose code may allocate";
const WIDE: &str = "computes with 64-bit or big integers, which the VM keeps in objects";
const LITERAL: &str = "uses a text or `BigInt` literal, which the VM makes each time";
const STRUCTURE: &str = "compares values part by part, which allocates memory";
const MANY_ARGUMENTS: &str = "passes more than eight arguments, which allocates memory";
const LOOP: &str = "keeps a mutable variable or runs a loop, which allocates memory on the VM";
const EFFECT: &str = "performs an effect, whose handler may allocate";
const HOST: &str = "calls the host, which may allocate";
const LIST_PATTERN: &str =
    "takes a list or alternatives apart into names, which allocates memory on the VM";

/// What a register is known to hold wherever it is read.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Known {
    Number,
    /// A closure without captures over this code.
    Function(usize),
}

struct Registers<'p> {
    params: &'p [usize],
    /// What writes each register; `None` is an instruction whose result is unknown.
    writes: BTreeMap<usize, Vec<Option<&'p Instr>>>,
}

impl<'p> Registers<'p> {
    fn of(params: &'p [usize], instructions: &'p [Instr]) -> Self {
        let mut writes: BTreeMap<usize, Vec<Option<&Instr>>> = BTreeMap::new();
        for instr in instructions {
            let known = match instr {
                Instr::Literal { dst, .. }
                | Instr::Closure { dst, .. }
                | Instr::Move { dst, .. }
                | Instr::Dup { dst, .. } => Some((*dst, instr)),
                _ => None,
            };
            if let Some((dst, instr)) = known {
                writes.entry(dst).or_default().push(Some(instr));
            } else {
                instr.for_each_write_slot(|dst| writes.entry(dst).or_default().push(None));
            }
        }
        Self { params, writes }
    }

    fn known(&self, register: usize) -> Option<Known> {
        let mut found = None;
        let mut seen = BTreeSet::from([register]);
        let mut pending = vec![register];
        while let Some(register) = pending.pop() {
            if self.params.contains(&register) {
                return None;
            }
            for write in self.writes.get(&register)? {
                let value = match (*write)? {
                    Instr::Move { src, .. } | Instr::Dup { src, .. } => {
                        if seen.insert(*src) {
                            pending.push(*src);
                        }
                        continue;
                    }
                    Instr::Closure { code, captures, .. } if captures.is_empty() => {
                        Known::Function(*code)
                    }
                    Instr::Literal {
                        value: Immediate::Unit,
                        ..
                    } => return None,
                    Instr::Literal { .. } => Known::Number,
                    _ => return None,
                };
                if found.is_some_and(|found| found != value) {
                    return None;
                }
                found = Some(value);
            }
        }
        found
    }
}

/// The functions `code` enters, with the places it enters them at, or the first
/// instruction that may take memory. A pass may have put instructions of another
/// function in: their place is the last one before them in `source`.
pub(super) fn steps(
    prepared: &Prepared,
    code: usize,
    source: Option<MemorySpan>,
) -> Result<Vec<(Option<MemorySpan>, Step)>, Refusal> {
    let inside = |at: &MemorySpan| {
        source.is_none_or(|source| {
            at.file == source.file && source.start <= at.start && at.end <= source.end
        })
    };
    let function = &prepared.functions[code];
    let registers = Registers::of(&function.params, &function.instructions);
    let (mut found, mut at) = (Vec::new(), None);
    for (index, (instr, &span)) in (function.instructions.iter().zip(&function.spans)).enumerate() {
        at = span.filter(inside).or(at);
        match step(prepared, &registers, instr) {
            Ok(step) => found.extend(step.map(|step| (at, step))),
            Err(_) if ends_in_defect(&function.instructions[index..]) => {}
            Err(why) => return Err(Refusal { at, why }),
        }
    }
    Ok(found)
}

/// Whether nothing but a defect can follow, so that the function never returns.
fn ends_in_defect(instructions: &[Instr]) -> bool {
    (instructions.iter())
        .take_while(|instr| instr.meta().control == ControlFlow::Fallthrough)
        .any(is_defect)
}

const fn is_defect(instr: &Instr) -> bool {
    matches!(
        instr,
        Instr::Primitive {
            kind: Intrinsic::Debug(DebugIntrinsic::Todo),
            ..
        }
    )
}

#[expect(
    clippy::too_many_lines,
    reason = "every instruction is named, so a new one needs a decision"
)]
fn step(
    prepared: &Prepared,
    registers: &Registers<'_>,
    instr: &Instr,
) -> Result<Option<Step>, &'static str> {
    let applied = |register: &usize| match registers.known(*register) {
        Some(Known::Function(code)) => Ok(code),
        _ => Err(UNKNOWN_CALLEE),
    };
    let few = |args: &[usize]| match args.len() {
        0..=MAX_TAIL_ARGS => Ok(()),
        _ => Err(MANY_ARGUMENTS),
    };
    let slot = |register: usize| ValueSource::Slot(register);
    // a constructor without fields is kept in the register
    let is_plain = |tag: usize, fields: &[usize], dicts: &[usize]| {
        fields.is_empty() && dicts.is_empty() && !prepared.tags[tag].starts_with('$')
    };
    match instr {
        Instr::Move { .. }
        | Instr::Dup { .. }
        | Instr::Drop { .. }
        | Instr::Not { .. }
        | Instr::UnboxBorrow { .. }
        | Instr::UnboxConsume { .. }
        | Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::FieldSlot { .. }
        | Instr::MatchFlag { .. }
        | Instr::MatchBranch { .. }
        | Instr::SwitchTag(_)
        | Instr::ListGetBranch { .. }
        | Instr::Branch { .. }
        | Instr::Jump { .. }
        | Instr::GuardInlined { .. }
        | Instr::RefGet { .. }
        | Instr::RefSet { .. }
        | Instr::RefSame { .. }
        | Instr::MatchFail
        | Instr::Return { .. }
        | Instr::ReturnUnit
        | Instr::ReturnMulti { .. } => Ok(None),
        Instr::Literal { value, .. } => immediate(*value).map(|()| None),
        Instr::Binary {
            op, left, right, ..
        } => binary(registers, *op, slot(*left), slot(*right)).map(|()| None),
        Instr::Compute {
            op, left, right, ..
        }
        | Instr::CompareBranch {
            op, left, right, ..
        } => binary(registers, *op, *left, *right).map(|()| None),
        Instr::Neg { num, .. } => number(*num).map(|()| None),
        Instr::IntBit {
            op, left, right, ..
        } => {
            if op.is_int64() {
                return Err(WIDE);
            }
            source(*left)?;
            right.map_or(Ok(()), source).map(|()| None)
        }
        Instr::Primitive { kind, .. } => intrinsic(prepared, *kind).map(|()| None),
        Instr::LocalArray { op, .. } => match op {
            LocalArrayIntrinsic::Length
            | LocalArrayIntrinsic::Load
            | LocalArrayIntrinsic::Store => Ok(None),
            LocalArrayIntrinsic::Make
            | LocalArrayIntrinsic::FromList
            | LocalArrayIntrinsic::ToList => Err(ALLOCATES),
        },
        Instr::Construct {
            tag,
            fields,
            dicts,
            rep,
            layout,
            ..
        } => {
            let bare = matches!(rep, ValueRep::Cell) && layout.is_none();
            if bare && is_plain(*tag, fields, dicts) {
                Ok(None)
            } else {
                Err(ALLOCATES)
            }
        }
        // gives the old cell back and makes none
        Instr::Reuse {
            tag,
            fields,
            dicts,
            layout: None,
            ..
        } if is_plain(*tag, fields, dicts) => Ok(None),
        // the name of a constructor is made as a string
        Instr::Field { field, .. } if field != "_tag" => Ok(None),
        Instr::UnpackOwned { dsts, .. } if dsts.len() <= 8 => Ok(None),
        Instr::Closure { captures, .. } if captures.is_empty() => Ok(None),
        Instr::Apply { function, .. } => {
            let code = applied(function)?;
            Ok(Some(Step::Call { code, results: 1 }))
        }
        Instr::TailApply { function, .. } => applied(function).map(|code| Some(Step::Tail(code))),
        Instr::Call { code, args, .. } => {
            few(args)?;
            let (code, results) = (*code, 1);
            Ok(Some(Step::Call { code, results }))
        }
        Instr::TailCall { code, args, .. } => {
            few(args)?;
            Ok(Some(Step::Tail(*code)))
        }
        Instr::CallDirect(op) => {
            few(&op.args)?;
            let (code, results) = (op.code, op.dsts.len());
            Ok(Some(Step::Call { code, results }))
        }
        Instr::TailCallDirect(op) => {
            few(&op.args)?;
            Ok(Some(Step::Tail(op.code)))
        }
        // the first read runs what gives the value
        Instr::Global { global, .. } => {
            let (code, results) = (prepared.globals[*global], 1);
            Ok(Some(Step::Call { code, results }))
        }
        Instr::Match { .. } => Err(LIST_PATTERN),
        Instr::Method { .. } | Instr::LoadPool { .. } | Instr::ClosureSpec(_) => {
            Err(UNKNOWN_CALLEE)
        }
        Instr::VarMake { .. }
        | Instr::VarGet { .. }
        | Instr::VarSet { .. }
        | Instr::ReadCell { .. }
        | Instr::WriteCell { .. }
        | Instr::UpdateCell { .. }
        | Instr::Loop { .. }
        | Instr::LoopExit { .. } => Err(LOOP),
        Instr::Perform { .. }
        | Instr::PerformScalar { .. }
        | Instr::PerformUnitMemo { .. }
        | Instr::Await { .. }
        | Instr::AsyncOp { .. } => Err(EFFECT),
        Instr::HostIntrinsic { .. } | Instr::HostService { .. } | Instr::Cli { .. } => Err(HOST),
        #[cfg(not(target_arch = "wasm32"))]
        Instr::NativeFfi { .. } => Err(HOST),
        #[cfg(feature = "vm-plugins")]
        Instr::Plugin { .. } => Err(HOST),
        Instr::String { .. } | Instr::BigInt { .. } => Err(LITERAL),
        Instr::Label { .. }
        | Instr::ServiceTag { .. }
        | Instr::ReadOwnerEvidence { .. }
        | Instr::StringPredicate { .. }
        | Instr::ListSortBy { .. }
        | Instr::ListCb { .. }
        | Instr::DropReuse { .. }
        | Instr::Reuse { .. }
        | Instr::ReuseRecord { .. }
        | Instr::BoxAggregate { .. }
        | Instr::Record { .. }
        | Instr::Field { .. }
        | Instr::Update { .. }
        | Instr::Closure { .. }
        | Instr::Dictionary { .. }
        | Instr::Structure { .. }
        | Instr::FunctionBoundary { .. }
        | Instr::UnwrapOption { .. }
        | Instr::Try { .. }
        | Instr::Handle { .. }
        | Instr::ScopeRun { .. }
        | Instr::ScopeCurrent { .. }
        | Instr::ScopeAddFinalizer { .. }
        | Instr::ScopeAddFinalizerExit { .. }
        | Instr::ScopeAddClose { .. }
        | Instr::AcquireRelease { .. }
        | Instr::Bracket { .. }
        | Instr::Uninterruptible { .. }
        | Instr::Task { .. }
        | Instr::Within { .. }
        | Instr::WithOwnerEvidence { .. }
        | Instr::GenerateStrict { .. }
        | Instr::GenerateLazy { .. }
        | Instr::Yield { .. }
        | Instr::SeqOpen { .. }
        | Instr::SeqNext { .. }
        | Instr::SeqOfList { .. }
        | Instr::SeqToList { .. }
        | Instr::RefMake { .. }
        | Instr::RefModify { .. }
        | Instr::ArenaMake { .. }
        | Instr::ArenaAlloc { .. }
        | Instr::ArenaGet { .. }
        | Instr::LazyMake { .. }
        | Instr::LazyForce { .. }
        | Instr::EffectExit { .. }
        | Instr::EffectCatchDefect { .. }
        | Instr::LayerSucceed { .. }
        | Instr::LayerMerge { .. }
        | Instr::LayerRun { .. }
        | Instr::Arena { .. }
        | Instr::LayerOp { .. }
        | Instr::Recovery { .. }
        | Instr::FromResult { .. }
        | Instr::Raise { .. }
        | Instr::Die { .. }
        | Instr::FailureRethrow { .. }
        | Instr::UnpackOwned { .. }
        | Instr::TryCall(_)
        | Instr::StringCharCodeAtBranch { .. }
        | Instr::CompareOrdBranch { .. }
        | Instr::SeqNextBranch { .. }
        | Instr::HamtGetBranch { .. } => Err(ALLOCATES),
    }
}

fn immediate(value: Immediate) -> Result<(), &'static str> {
    match value {
        Immediate::Int64(_) | Immediate::UInt64(_) => Err(WIDE),
        Immediate::Float(value) if FlatVal::try_from_float(value).is_none() => Err(ALLOCATES),
        Immediate::Unit
        | Immediate::Bool(_)
        | Immediate::Int(_)
        | Immediate::Int8(_)
        | Immediate::Int16(_)
        | Immediate::UInt8(_)
        | Immediate::UInt16(_)
        | Immediate::UInt32(_)
        | Immediate::Float(_)
        | Immediate::Float32(_) => Ok(()),
    }
}

fn source(source: ValueSource) -> Result<(), &'static str> {
    match source {
        ValueSource::Slot(_) => Ok(()),
        ValueSource::Immediate(value) => immediate(value),
        ValueSource::Cell(_) => Err(LOOP),
    }
}

fn number(num: Num) -> Result<(), &'static str> {
    match num {
        Num::Int64 | Num::UInt64 | Num::BigInt => Err(WIDE),
        Num::Int
        | Num::Int8
        | Num::Int16
        | Num::UInt8
        | Num::UInt16
        | Num::UInt32
        | Num::Float
        | Num::Float32 => Ok(()),
    }
}

fn binary(
    registers: &Registers<'_>,
    op: BinOp,
    left: ValueSource,
    right: ValueSource,
) -> Result<(), &'static str> {
    source(left)?;
    source(right)?;
    let scalar = |operand| match operand {
        ValueSource::Slot(register) => registers.known(register) == Some(Known::Number),
        ValueSource::Immediate(_) => true,
        ValueSource::Cell(_) => false,
    };
    match op {
        BinOp::Arith(_, num) => number(num),
        BinOp::And
        | BinOp::Or
        | BinOp::Same
        | BinOp::NotSame
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge => Ok(()),
        // both operands are of the type of the number
        BinOp::Eq | BinOp::NotEq if scalar(left) || scalar(right) => Ok(()),
        BinOp::Eq | BinOp::NotEq => Err(STRUCTURE),
        BinOp::Concat | BinOp::ListConcat => Err(ALLOCATES),
    }
}

fn intrinsic(prepared: &Prepared, kind: Intrinsic) -> Result<(), &'static str> {
    match kind {
        Intrinsic::IntUnsafeDiv
        | Intrinsic::IntUnsafeRem
        | Intrinsic::NumberToFloat
        | Intrinsic::FloatMin
        | Intrinsic::FloatMax
        | Intrinsic::List(ListIntrinsic::Length)
        | Intrinsic::Int(
            IntIntrinsic::Truncate
            | IntIntrinsic::Abs
            | IntIntrinsic::BitNot
            | IntIntrinsic::BitAnd
            | IntIntrinsic::BitOr
            | IntIntrinsic::BitXor
            | IntIntrinsic::ShiftLeft
            | IntIntrinsic::ShiftRight
            | IntIntrinsic::ShiftRightUnsigned,
        )
        | Intrinsic::Float(
            FloatIntrinsic::IsNaN
            | FloatIntrinsic::IsFinite
            | FloatIntrinsic::IsInteger
            | FloatIntrinsic::IsSafeInteger
            | FloatIntrinsic::Abs
            | FloatIntrinsic::Floor
            | FloatIntrinsic::Ceil
            | FloatIntrinsic::Round
            | FloatIntrinsic::Trunc
            | FloatIntrinsic::Sqrt
            | FloatIntrinsic::Log
            | FloatIntrinsic::NextPow2
            | FloatIntrinsic::RoundTo,
        )
        | Intrinsic::FixedWidth(
            FixedWidthIntrinsic::ToInt8
            | FixedWidthIntrinsic::ToInt16
            | FixedWidthIntrinsic::ToInt32
            | FixedWidthIntrinsic::ToUInt8
            | FixedWidthIntrinsic::ToUInt16
            | FixedWidthIntrinsic::ToUInt32
            | FixedWidthIntrinsic::ToFloat32
            | FixedWidthIntrinsic::ToFloat64,
        ) => Ok(()),
        // a buffer that a plugin holds is copied at its first read
        Intrinsic::Bytes(BytesIntrinsic::Length | BytesIntrinsic::At) => {
            if uses_plugins(prepared) {
                return Err("reads bytes that a plugin may hold, which copies them");
            }
            Ok(())
        }
        Intrinsic::FixedWidth(_) | Intrinsic::BigInt(_) => Err(WIDE),
        _ => Err(ALLOCATES),
    }
}

#[cfg(feature = "vm-plugins")]
fn uses_plugins(prepared: &Prepared) -> bool {
    (prepared.functions.iter())
        .flat_map(|function| &function.instructions)
        .any(|instr| matches!(instr, Instr::Plugin { .. }))
}

#[cfg(not(feature = "vm-plugins"))]
const fn uses_plugins(_: &Prepared) -> bool {
    false
}
