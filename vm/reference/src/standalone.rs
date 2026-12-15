//! Standalone single-function executor and local table for the Reference VM.

use std::collections::BTreeMap;
use std::mem;

use flick_core::ir::BinOp;
use flick_core::ir::memory::{self, Exit, Function, Instruction, Local, Operation};
use flick_vm_core::{Data, Error, Heap, Unmetered, Value};
use flick_vm_stdlib::{eval_binary, eval_list_concat_owned, eval_neg, eval_not};

const DENSE_LOCALS: usize = 256;

#[derive(Default)]
enum LocalSlot {
    #[default]
    Empty,
    One(Value),
    Many(Vec<Value>),
}

/// Fast inline local table for dense low-index locals with sparse fallback.
#[derive(Default)]
pub(crate) struct Locals {
    dense: Vec<LocalSlot>,
    sparse: BTreeMap<Local, Vec<Value>>,
    live: usize,
}

impl Locals {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.live == 0
    }

    pub(crate) fn insert_one(&mut self, local: Local, value: Value) {
        let idx = local as usize;
        if idx < DENSE_LOCALS {
            if idx >= self.dense.len() {
                self.dense.resize_with(idx + 1, LocalSlot::default);
            }
            match &mut self.dense[idx] {
                LocalSlot::Empty => {
                    self.dense[idx] = LocalSlot::One(value);
                    self.live += 1;
                }
                LocalSlot::One(old) => {
                    *old = value;
                }
                LocalSlot::Many(vec) => {
                    let old_len = vec.len();
                    self.dense[idx] = LocalSlot::One(value);
                    self.live = self.live + 1 - old_len;
                }
            }
        } else if let Some(old) = self.sparse.insert(local, vec![value]) {
            self.live = self.live + 1 - old.len();
        } else {
            self.live += 1;
        }
    }

    pub(crate) fn push(&mut self, local: Local, value: Value) {
        let idx = local as usize;
        if idx < DENSE_LOCALS {
            if idx >= self.dense.len() {
                self.dense.resize_with(idx + 1, LocalSlot::default);
            }
            let slot = mem::take(&mut self.dense[idx]);
            self.dense[idx] = match slot {
                LocalSlot::Empty => LocalSlot::One(value),
                LocalSlot::One(first) => LocalSlot::Many(vec![first, value]),
                LocalSlot::Many(mut vec) => {
                    vec.push(value);
                    LocalSlot::Many(vec)
                }
            };
        } else {
            self.sparse.entry(local).or_default().push(value);
        }
        self.live += 1;
    }

    pub(crate) fn peek(&self, local: Local) -> Result<&Value, Error> {
        let idx = local as usize;
        if idx < DENSE_LOCALS {
            match self.dense.get(idx) {
                Some(LocalSlot::One(v)) => Ok(v),
                Some(LocalSlot::Many(vec)) => vec.last().ok_or(Error::NoToken(local)),
                _ => Err(Error::NoToken(local)),
            }
        } else {
            self.sparse
                .get(&local)
                .and_then(|values| values.last())
                .ok_or(Error::NoToken(local))
        }
    }

    pub(crate) fn take(&mut self, local: Local) -> Result<Value, Error> {
        let idx = local as usize;
        if idx < DENSE_LOCALS {
            let slot = self.dense.get_mut(idx).ok_or(Error::NoToken(local))?;
            match mem::take(slot) {
                LocalSlot::Empty => Err(Error::NoToken(local)),
                LocalSlot::One(v) => {
                    self.live -= 1;
                    Ok(v)
                }
                LocalSlot::Many(mut vec) => {
                    let Some(v) = vec.pop() else {
                        return Err(Error::NoToken(local));
                    };
                    self.live -= 1;
                    *slot = match vec.len() {
                        0 => LocalSlot::Empty,
                        1 => LocalSlot::One(vec.pop().expect("single remaining")),
                        _ => LocalSlot::Many(vec),
                    };
                    Ok(v)
                }
            }
        } else {
            let values = self.sparse.get_mut(&local).ok_or(Error::NoToken(local))?;
            let value = values.pop().ok_or(Error::NoToken(local))?;
            if values.is_empty() {
                self.sparse.remove(&local);
            }
            self.live -= 1;
            Ok(value)
        }
    }

    pub(crate) fn drain_values(&mut self, out: &mut Vec<Value>) {
        if self.live == 0 {
            return;
        }
        for slot in &mut self.dense {
            match mem::take(slot) {
                LocalSlot::Empty => {}
                LocalSlot::One(v) => out.push(v),
                LocalSlot::Many(vec) => out.extend(vec),
            }
        }
        for values in mem::take(&mut self.sparse).into_values() {
            out.extend(values);
        }
        self.live = 0;
    }

    pub(crate) fn into_values_vec(mut self) -> Vec<Value> {
        let mut out = Vec::with_capacity(self.live);
        self.drain_values(&mut out);
        out
    }

    pub(crate) fn leftover(&self) -> Vec<(Local, usize)> {
        let mut out = Vec::new();
        for (idx, slot) in self.dense.iter().enumerate() {
            let count = match slot {
                LocalSlot::Empty => 0,
                LocalSlot::One(_) => 1,
                LocalSlot::Many(vec) => vec.len(),
            };
            if count > 0 {
                out.push((Local::try_from(idx).expect("dense local fits u32"), count));
            }
        }
        for (id, values) in &self.sparse {
            if !values.is_empty() {
                out.push((*id, values.len()));
            }
        }
        out
    }
}

/// Executes a validated ownership function. No automatic cleanup is done
/// on success or error: leaks remain observable in the heap statistics.
pub fn execute(
    heap: &mut Heap,
    function: &Function,
    arguments: Vec<Value>,
) -> Result<Value, Error> {
    memory::validate(function).map_err(Error::InvalidFunction)?;
    if function.params.len() != arguments.len() {
        return Err(Error::ArgumentCount {
            expected: function.params.len(),
            actual: arguments.len(),
        });
    }
    heap.ensure_owned(&arguments)?;
    heap.admit_values(&arguments)?;
    let mut locals = Locals::new();
    for (&param, value) in function.params.iter().zip(arguments) {
        locals.insert_one(param, value);
    }
    let mut block = &function.body;
    loop {
        for instruction in &block.instructions {
            match instruction {
                Instruction::Let { binding, value } => {
                    let value = operation(heap, &mut locals, value)?;
                    locals.insert_one(*binding, value);
                }
                Instruction::Dup(local) => {
                    let source = peek(&locals, *local)?;
                    heap.admit_not_reuse_token(source)?;
                    let value = heap.dup(source)?;
                    locals.push(*local, value);
                }
                Instruction::Drop(local) => heap.drop_value(take(&mut locals, *local)?)?,
            }
        }
        match &block.exit {
            Exit::Return(local) => {
                let result = take(&mut locals, *local)?;
                heap.admit_ordinary(&result)?;
                if locals.is_empty() {
                    return Ok(result);
                }
                return Err(Error::Leftover(locals.leftover()));
            }
            Exit::Branch {
                condition,
                then_,
                else_,
            } => {
                heap.admit_ordinary(peek(&locals, *condition)?)?;
                let Value::Bool(condition) = take(&mut locals, *condition)? else {
                    return Err(Error::ExpectedBoolean);
                };
                block = if condition { then_ } else { else_ };
            }
        }
    }
}

pub(crate) fn peek(locals: &Locals, local: Local) -> Result<&Value, Error> {
    locals.peek(local)
}

pub(crate) fn take(locals: &mut Locals, local: Local) -> Result<Value, Error> {
    locals.take(local)
}

fn admit_standalone_operands(heap: &Heap, locals: &Locals, value: &Operation) -> Result<(), Error> {
    match value {
        Operation::Reuse {
            object,
            fields,
            rep,
            ..
        } => {
            if rep.is_aggregate() {
                return Err(Error::AggregateReuseCandidate);
            }
            heap.admit_reuse_candidate(peek(locals, *object)?)?;
            for local in fields {
                heap.admit_ordinary(peek(locals, *local)?)?;
            }
        }
        Operation::ReuseWithDicts {
            object,
            fields,
            dicts,
            rep,
            ..
        } => {
            if rep.is_aggregate() {
                return Err(Error::AggregateReuseCandidate);
            }
            heap.admit_reuse_candidate(peek(locals, *object)?)?;
            for local in fields.iter().chain(dicts) {
                heap.admit_ordinary(peek(locals, *local)?)?;
            }
        }
        Operation::ReuseRecord { object, fields } => {
            heap.admit_reuse_candidate(peek(locals, *object)?)?;
            for (_, local) in fields {
                heap.admit_ordinary(peek(locals, *local)?)?;
            }
        }
        _ => {
            for local in value.consumed().into_iter().chain(value.borrowed()) {
                heap.admit_ordinary(peek(locals, local)?)?;
            }
        }
    }
    Ok(())
}

fn take_operands(locals: &mut Locals, fields: &[Local]) -> Result<Vec<Value>, Error> {
    fields.iter().map(|local| take(locals, *local)).collect()
}

fn standalone_reuse_operation(
    heap: &mut Heap,
    locals: &mut Locals,
    value: &Operation,
) -> Result<Value, Error> {
    match value {
        Operation::DropReuse(object) => {
            let candidate = take(locals, *object)?;
            heap.drop_reuse(candidate)
        }
        Operation::Reuse {
            object,
            tag,
            fields,
            rep: _,
            layout,
        } => {
            let candidate = take(locals, *object)?;
            heap.reuse_with_dicts_and_layout(
                candidate,
                tag,
                take_operands(locals, fields)?,
                vec![],
                layout.clone(),
            )
        }
        Operation::ReuseWithDicts {
            object,
            tag,
            fields,
            dicts,
            rep: _,
            layout,
        } => {
            let candidate = take(locals, *object)?;
            heap.reuse_with_dicts_and_layout(
                candidate,
                tag,
                take_operands(locals, fields)?,
                take_operands(locals, dicts)?,
                layout.clone(),
            )
        }
        Operation::ReuseRecord { object, fields } => {
            let candidate = take(locals, *object)?;
            let values = fields
                .iter()
                .map(|(name, local)| Ok((name.clone(), take(locals, *local)?)))
                .collect::<Result<Vec<_>, Error>>()?;
            heap.reuse_record(candidate, values)
        }
        _ => unreachable!("non-reuse operation"),
    }
}

fn standalone_aggregate_operation(
    heap: &mut Heap,
    locals: &mut Locals,
    value: &Operation,
) -> Result<Value, Error> {
    match value {
        Operation::Construct {
            tag,
            fields,
            rep,
            layout,
        } => heap.construct_with_rep_and_layout(
            tag,
            take_operands(locals, fields)?,
            vec![],
            *rep,
            layout.clone(),
        ),
        Operation::ConstructWithDicts {
            tag,
            fields,
            dicts,
            rep,
            layout,
        } => heap.construct_with_rep_and_layout(
            tag,
            take_operands(locals, fields)?,
            take_operands(locals, dicts)?,
            *rep,
            layout.clone(),
        ),
        Operation::BoxAggregate { value, layout } => {
            let aggregate = take(locals, *value)?;
            heap.box_aggregate(aggregate, layout.clone())
        }
        Operation::UnboxBorrow { object } => heap.unbox_borrow(peek(locals, *object)?),
        Operation::UnboxConsume { object } => {
            let boxed = take(locals, *object)?;
            heap.unbox_consume(boxed)
        }
        _ => unreachable!("non-aggregate operation"),
    }
}

fn operation(heap: &mut Heap, locals: &mut Locals, value: &Operation) -> Result<Value, Error> {
    admit_standalone_operands(heap, locals, value)?;
    match value {
        Operation::ServiceTag(key) => heap.service_tag(key),
        Operation::Label(name) => Ok(heap.allocate(Data::Label(name.clone()))),
        Operation::Literal(literal) => heap.literal(literal),
        Operation::Construct { .. }
        | Operation::ConstructWithDicts { .. }
        | Operation::BoxAggregate { .. }
        | Operation::UnboxBorrow { .. }
        | Operation::UnboxConsume { .. } => standalone_aggregate_operation(heap, locals, value),
        Operation::Project { object, field, .. } => heap.project(peek(locals, *object)?, *field),
        Operation::Record { fields } => {
            let values = fields
                .iter()
                .map(|(name, local)| Ok((name.clone(), take(locals, *local)?)))
                .collect::<Result<Vec<_>, Error>>()?;
            heap.record(values)
        }
        Operation::Field { object, field } | Operation::FieldSlot { object, field, .. } => {
            heap.project_named(peek(locals, *object)?, field)
        }
        Operation::Binary { op, left, right } => {
            let left = take(locals, *left)?;
            let right = take(locals, *right)?;
            if *op == BinOp::ListConcat {
                return eval_list_concat_owned(heap, left, right, &mut Unmetered);
            }
            let result = eval_binary(heap, *op, &left, &right, &mut Unmetered)?;
            heap.drop_values(vec![left, right])?;
            Ok(result)
        }
        Operation::Not(local) => {
            let value = take(locals, *local)?;
            let result = eval_not(&value)?;
            heap.drop_value(value)?;
            Ok(result)
        }
        Operation::Neg { num, value } => {
            let value = take(locals, *value)?;
            let result = eval_neg(heap, *num, &value, &mut Unmetered)?;
            heap.drop_value(value)?;
            Ok(result)
        }
        Operation::DropReuse(_)
        | Operation::Reuse { .. }
        | Operation::ReuseWithDicts { .. }
        | Operation::ReuseRecord { .. } => standalone_reuse_operation(heap, locals, value),
        Operation::RecoveryResult { .. }
        | Operation::Dictionary { .. }
        | Operation::Method { .. }
        | Operation::Structure { .. }
        | Operation::Closure { .. }
        | Operation::Match { .. }
        | Operation::Update { .. }
        | Operation::Task { .. }
        | Operation::Await(_)
        | Operation::Apply { .. }
        | Operation::Call { .. }
        | Operation::Within { .. }
        | Operation::ReadOwnerEvidence
        | Operation::WithOwnerEvidence { .. }
        | Operation::Global(_)
        | Operation::Intrinsic { .. }
        | Operation::Handle { .. }
        | Operation::Perform { .. }
        | Operation::VarMake(_)
        | Operation::VarGet(_)
        | Operation::VarSet { .. }
        | Operation::Loop { .. }
        | Operation::LoopExit { .. }
        | Operation::FunctionBoundary { .. }
        | Operation::UnwrapOption(_)
        | Operation::GenerateStrict { .. }
        | Operation::GenerateLazy { .. }
        | Operation::Yield(_)
        | Operation::SeqOpen(_)
        | Operation::SeqNext(_)
        | Operation::ForeignCall { .. } => Err(Error::NeedsProgram),
    }
}

#[cfg(test)]
mod tests {
    use super::execute;
    use flick_core::ir::memory::{Block, Exit, Function, Instruction, Operation, ValueRep};
    use flick_vm_core::{Error, Heap};

    #[test]
    fn private_argument_token_forgery_does_not_pass_reference_validation() {
        let mut heap = Heap::new();
        let pair = Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 2,
                    value: Operation::Construct {
                        tag: "Pair".into(),
                        fields: vec![0, 1],
                        rep: ValueRep::Cell,
                        layout: None,
                    },
                }],
                exit: Exit::Return(2),
            },
        };
        let value = heap.construct("OneToken", vec![]).expect("object");
        let id = value.object_id().expect("id");
        let forged = value.representation();
        let original = value.representation();
        assert_eq!(
            execute(&mut heap, &pair, vec![value, forged]),
            Err(Error::InsufficientReferences {
                object: id,
                required: 2,
                actual: 1
            })
        );
        assert_eq!(heap.stats().allocations, 1);
        assert_eq!(heap.stats().frees, 0);
        heap.drop_value(original)
            .expect("explicitly recover original token");
        assert!(heap.finish().is_ok());
    }
}
