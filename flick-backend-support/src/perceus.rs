//! Perceus ownership insertion and functional in-place reuse for the portable memory IR.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::{error, fmt};

use crate::ir::memory::{self, Block, Exit, Function, Instruction, Local, Operation, ValueRep};

mod reuse;
mod reuse_shapes;
pub use reuse_shapes::{CandidateShape, LayoutKnowledge, arms_scrutinee_shape};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// Insertion accepts allocation-only ANF, never an already annotated body.
    Annotated,
    Unbound(Local),
    DuplicateBinding(Local),
    /// Independent validation found a mistake in ownership insertion.
    Balance(memory::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Annotated => f.write_str("ownership insertion requires unannotated memory IR"),
            Self::Unbound(local) => write!(f, "unbound memory local {local}"),
            Self::DuplicateBinding(local) => write!(f, "memory local {local} is bound twice"),
            Self::Balance(error) => error.fmt(f),
        }
    }
}

impl error::Error for Error {}

/// Inserts explicit reference-count operations (Stage 1: `dup`/`drop` plus
/// immediate borrowed-receiver reuse, matching `Formal/MemoryInsert.lean`).
pub fn insert(function: &Function) -> Result<Function, Error> {
    insert_mode(function, true)
}

/// Inserts explicit reference-count operations with reuse disabled (pure
/// `dup`/`drop` baseline for reuse-vs-non-reuse equivalence and measurements).
pub fn insert_without_reuse(function: &Function) -> Result<Function, Error> {
    insert_mode(function, false)
}

/// Applies frame-limited FBIP reuse (`DropReuse` + `Reuse`/`ReuseWithDicts`/
/// `ReuseRecord`) to an already validated token-balanced function.
pub fn optimize_reuse(function: &Function) -> Result<Function, Error> {
    memory::validate(function).map_err(Error::Balance)?;
    let output = reuse::optimize_function(function, &BTreeMap::new());
    memory::validate(&output).map_err(Error::Balance)?;
    Ok(output)
}

/// Inserts explicit reference-count operations and applies frame-limited FBIP reuse.
pub fn insert_fbip(function: &Function) -> Result<Function, Error> {
    let inserted = insert(function)?;
    optimize_reuse(&inserted)
}

/// Inserts ownership operations and pairs reuse candidates using known parameter shapes.
pub fn insert_fbip_with_hints(
    function: &Function,
    hints: &BTreeMap<Local, CandidateShape>,
) -> Result<Function, Error> {
    let inserted = insert(function)?;
    let output = reuse::optimize_function(&inserted, hints);
    memory::validate(&output).map_err(Error::Balance)?;
    Ok(output)
}

fn insert_mode(function: &Function, immediate_reuse: bool) -> Result<Function, Error> {
    let mut params = HashSet::new();
    for &param in &function.params {
        if !params.insert(param) {
            return Err(Error::DuplicateBinding(param));
        }
    }
    source(&function.body, params.clone())?;
    let output = Function {
        params: function.params.clone(),
        body: annotate(
            &function.body,
            &analyze(&function.body),
            params,
            HashSet::new(),
            immediate_reuse,
        ),
    };
    memory::validate(&output).map_err(Error::Balance)?;
    Ok(output)
}

/// The exact local arithmetic proved by `Formal/Memory.lean`: one token
/// plus these copies accounts for all consuming uses and, if needed,
/// one token retained for the continuation. Zero uses without retention
/// instead requires dropping the initial token.
pub fn copies(consumed: usize, keep: bool) -> usize {
    consumed.saturating_sub(usize::from(!keep))
}

/// Source binding validation is distinct from token validation: before
/// insertion a source local may be read any number of times.
fn source(block: &Block, mut bound: HashSet<Local>) -> Result<(), Error> {
    let used = |local, bound: &HashSet<Local>| {
        if bound.contains(&local) {
            Ok(())
        } else {
            Err(Error::Unbound(local))
        }
    };
    for instruction in &block.instructions {
        let Instruction::Let { binding, value } = instruction else {
            return Err(Error::Annotated);
        };
        if matches!(
            value,
            Operation::DropReuse(_)
                | Operation::Reuse { .. }
                | Operation::ReuseWithDicts { .. }
                | Operation::ReuseRecord { .. }
        ) {
            return Err(Error::Annotated);
        }
        for local in value.consumed().into_iter().chain(value.borrowed()) {
            used(local, &bound)?;
        }
        if !bound.insert(*binding) {
            return Err(Error::DuplicateBinding(*binding));
        }
    }
    match &block.exit {
        Exit::Return(local) => used(*local, &bound),
        Exit::Branch {
            condition,
            then_,
            else_,
        } => {
            used(*condition, &bound)?;
            source(then_, bound.clone())?;
            source(else_, bound)
        }
    }
}

struct Liveness {
    entry: HashSet<Local>,
    after: Vec<HashSet<Local>>,
    branches: Option<(Box<Liveness>, Box<Liveness>)>,
}

/// Local liveness, not syntactic occurrence counts across both branches.
fn before(instruction: &Instruction, live: &mut HashSet<Local>) {
    if let Instruction::Let { binding, value } = instruction {
        live.remove(binding);
        live.extend(value.consumed());
        live.extend(value.borrowed());
    }
}

/// Analyze every block once, bottom-up; annotation must not repeatedly
/// rescan complete successor trees for nested conditionals.
fn analyze(block: &Block) -> Liveness {
    let (mut live, branches) = match &block.exit {
        Exit::Return(local) => (HashSet::from([*local]), None),
        Exit::Branch {
            condition,
            then_,
            else_,
        } => {
            let then_ = Box::new(analyze(then_));
            let else_ = Box::new(analyze(else_));
            let mut live = then_.entry.clone();
            live.extend(&else_.entry);
            live.insert(*condition);
            (live, Some((then_, else_)))
        }
    };
    let mut after = Vec::with_capacity(block.instructions.len());
    for instruction in block.instructions.iter().rev() {
        after.push(live.clone());
        before(instruction, &mut live);
    }
    after.reverse();
    Liveness {
        entry: live,
        after,
        branches,
    }
}

fn trim(owned: &mut HashSet<Local>, live: &HashSet<Local>, instructions: &mut Vec<Instruction>) {
    let mut dropped = Vec::new();
    owned.retain(|local| {
        if live.contains(local) {
            true
        } else {
            dropped.push(*local);
            false
        }
    });
    dropped.sort_unstable();
    for local in dropped {
        instructions.push(Instruction::Drop(local));
    }
}

fn apply_pending_reuse(pending: &mut Option<Local>, value: &Operation) -> Operation {
    match (pending.take(), value) {
        (
            Some(object),
            Operation::Construct {
                tag,
                fields,
                rep: ValueRep::Cell,
                layout,
            },
        ) => Operation::Reuse {
            object,
            tag: tag.clone(),
            fields: fields.clone(),
            rep: ValueRep::Cell,
            layout: layout.clone(),
        },
        (
            Some(object),
            Operation::ConstructWithDicts {
                tag,
                fields,
                dicts,
                rep: ValueRep::Cell,
                layout,
            },
        ) => Operation::ReuseWithDicts {
            object,
            tag: tag.clone(),
            fields: fields.clone(),
            dicts: dicts.clone(),
            rep: ValueRep::Cell,
            layout: layout.clone(),
        },
        (None, value) => value.clone(),
        (Some(_), _) => unreachable!("only defer to an immediately following cell constructor"),
    }
}

fn can_defer_borrow(
    value: &Operation,
    local: Local,
    aggregates: &HashSet<Local>,
    next: Option<&Instruction>,
) -> bool {
    !aggregates.contains(&local)
        && !matches!(
            value,
            Operation::Project {
                rep: ValueRep::Aggregate,
                ..
            } | Operation::Match {
                rep: ValueRep::Aggregate,
                ..
            } | Operation::UnboxBorrow { .. }
        )
        && matches!(
            next,
            Some(Instruction::Let {
                value: Operation::Construct {
                    rep: ValueRep::Cell,
                    ..
                } | Operation::ConstructWithDicts {
                    rep: ValueRep::Cell,
                    ..
                },
                ..
            })
        )
}

fn record_aggregate_borrow(value: &Operation, aggregates: &mut HashSet<Local>) {
    if let Operation::Project {
        object,
        rep: ValueRep::Aggregate,
        ..
    }
    | Operation::Match {
        object,
        rep: ValueRep::Aggregate,
        ..
    } = value
    {
        aggregates.insert(*object);
    }
}

fn annotate(
    block: &Block,
    liveness: &Liveness,
    mut owned: HashSet<Local>,
    mut aggregates: HashSet<Local>,
    immediate_reuse: bool,
) -> Block {
    let mut instructions = Vec::new();
    trim(&mut owned, &liveness.entry, &mut instructions);
    // A just-borrowed, dead cell receiver may survive exactly to the next
    // cell constructor. Aggregate receivers and aggregate constructions are
    // never deferred into Reuse. No release is moved across arbitrary work or an edge.
    let mut pending = None;
    for (index, (instruction, after)) in block.instructions.iter().zip(&liveness.after).enumerate()
    {
        let Instruction::Let { binding, value } = instruction else {
            unreachable!("source validation rejects annotations");
        };
        let value = apply_pending_reuse(&mut pending, value);
        record_aggregate_borrow(&value, &mut aggregates);
        let mut consumed = HashMap::<Local, usize>::new();
        for local in value.consumed() {
            *consumed.entry(local).or_default() += 1;
        }
        let mut consumed_pairs: Vec<(Local, usize)> = consumed.into_iter().collect();
        consumed_pairs.sort_unstable_by_key(|(local, _)| *local);
        for (local, count) in consumed_pairs {
            for _ in 0..copies(count, after.contains(&local)) {
                instructions.push(Instruction::Dup(local));
            }
            if !after.contains(&local) {
                owned.remove(&local);
            }
        }
        let borrowed = value.borrowed();
        let defer = borrowed.is_some_and(|local| {
            immediate_reuse
                && can_defer_borrow(
                    &value,
                    local,
                    &aggregates,
                    block.instructions.get(index + 1),
                )
        });
        let result_is_aggregate = value.result_rep() == Some(ValueRep::Aggregate);
        instructions.push(Instruction::Let {
            binding: *binding,
            value,
        });
        if let Some(local) = borrowed
            && !after.contains(&local)
        {
            if defer {
                pending = Some(local);
            } else {
                instructions.push(Instruction::Drop(local));
                owned.remove(&local);
            }
        }
        if result_is_aggregate {
            aggregates.insert(*binding);
        }
        owned.insert(*binding);
        if !after.contains(binding) {
            instructions.push(Instruction::Drop(*binding));
            owned.remove(binding);
        }
    }
    let exit = match &block.exit {
        Exit::Return(local) => {
            trim(&mut owned, &HashSet::from([*local]), &mut instructions);
            Exit::Return(*local)
        }
        Exit::Branch {
            condition,
            then_,
            else_,
        } => {
            let (then_live, else_live) = liveness.branches.as_ref().expect("analyzed branch");
            let mut successors = then_live.entry.clone();
            successors.extend(&else_live.entry);
            if successors.contains(condition) {
                instructions.push(Instruction::Dup(*condition));
            } else {
                owned.remove(condition);
            }
            trim(&mut owned, &successors, &mut instructions);
            Exit::Branch {
                condition: *condition,
                then_: Box::new(annotate(
                    then_,
                    then_live,
                    owned.clone(),
                    aggregates.clone(),
                    immediate_reuse,
                )),
                else_: Box::new(annotate(
                    else_,
                    else_live,
                    owned,
                    aggregates,
                    immediate_reuse,
                )),
            }
        }
    };
    Block { instructions, exit }
}
