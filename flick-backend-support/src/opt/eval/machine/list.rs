//! Explicit-frame execution of reviewed higher-order pure `List` combinators (#808).

use std::rc::Rc;

use flick_ir::Lang;

use super::{Control, FrameKind, Machine};
use crate::opt::eval::value::{Env, SLOT_BYTES, Value, empty_values};
use crate::opt::eval::{ListCombinator, StopReason};

/// Explicit continuation state for a higher-order pure `List` combinator.
pub(super) enum ListStep<'a> {
    Map {
        func: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        next: usize,
        done: Vec<Value<'a>>,
    },
    MapIndexedApply {
        func: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        index: usize,
        done: Vec<Value<'a>>,
    },
    MapIndexedCollect {
        func: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        next: usize,
        done: Vec<Value<'a>>,
    },
    Filter {
        pred: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        current: Value<'a>,
        next: usize,
        done: Vec<Value<'a>>,
    },
    FilterMap {
        func: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        next: usize,
        done: Vec<Value<'a>>,
    },
    FlatMap {
        func: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        next: usize,
        done: Vec<Value<'a>>,
    },
    FoldApply {
        func: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        second_arg: Value<'a>,
        next: usize,
        right: bool,
    },
    FoldNext {
        func: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        next: usize,
        right: bool,
    },
    AnyAll {
        pred: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        next: usize,
        is_any: bool,
    },
}

impl<'a> Machine<'a, '_> {
    fn push_list_step(&mut self, step: ListStep<'a>) -> Result<(), StopReason> {
        self.push_frame(FrameKind::List(Box::new(step)), Env::default())
    }

    pub(super) fn enter_list_combinator(
        &mut self,
        comb: ListCombinator,
        args: Vec<Value<'a>>,
    ) -> Result<Control<'a>, StopReason> {
        self.budget.charge_steps(1)?;
        match comb {
            ListCombinator::FoldLeft | ListCombinator::FoldRight => {
                let [func, init, list_val] =
                    <[Value<'a>; 3]>::try_from(args).map_err(|_| StopReason::UnsafeContext)?;
                let Value::List(items) = list_val else {
                    return Err(StopReason::UnsafeContext);
                };
                if items.is_empty() {
                    return Ok(Control::Return(init));
                }
                let right = comb == ListCombinator::FoldRight;
                self.start_fold_step(func, items, init, right)
            }
            _ => {
                let [func, list_val] =
                    <[Value<'a>; 2]>::try_from(args).map_err(|_| StopReason::UnsafeContext)?;
                let Value::List(items) = list_val else {
                    return Err(StopReason::UnsafeContext);
                };
                self.enter_unary_list_combinator(comb, func, items)
            }
        }
    }

    fn enter_unary_list_combinator(
        &mut self,
        comb: ListCombinator,
        func: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
    ) -> Result<Control<'a>, StopReason> {
        if items.is_empty() {
            return Ok(Control::Return(match comb {
                ListCombinator::Any => Value::Bool(false),
                ListCombinator::All => Value::Bool(true),
                _ => Value::List(empty_values()),
            }));
        }
        let first = items[0].clone();
        match comb {
            ListCombinator::Map => {
                self.push_list_step(ListStep::Map {
                    func: func.clone(),
                    items,
                    next: 1,
                    done: Vec::new(),
                })?;
                self.apply(func, first)
            }
            ListCombinator::MapIndexed => {
                self.push_list_step(ListStep::MapIndexedApply {
                    func: func.clone(),
                    items,
                    index: 0,
                    done: Vec::new(),
                })?;
                self.apply(func, Value::Int(0))
            }
            ListCombinator::Filter => {
                self.push_list_step(ListStep::Filter {
                    pred: func.clone(),
                    items,
                    current: first.clone(),
                    next: 1,
                    done: Vec::new(),
                })?;
                self.apply(func, first)
            }
            ListCombinator::FilterMap => {
                self.push_list_step(ListStep::FilterMap {
                    func: func.clone(),
                    items,
                    next: 1,
                    done: Vec::new(),
                })?;
                self.apply(func, first)
            }
            ListCombinator::FlatMap => {
                self.push_list_step(ListStep::FlatMap {
                    func: func.clone(),
                    items,
                    next: 1,
                    done: Vec::new(),
                })?;
                self.apply(func, first)
            }
            ListCombinator::Any | ListCombinator::All => {
                self.push_list_step(ListStep::AnyAll {
                    pred: func.clone(),
                    items,
                    next: 1,
                    is_any: comb == ListCombinator::Any,
                })?;
                self.apply(func, first)
            }
            ListCombinator::FoldLeft | ListCombinator::FoldRight => Err(StopReason::UnsafeContext),
        }
    }

    fn start_fold_step(
        &mut self,
        func: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        acc: Value<'a>,
        right: bool,
    ) -> Result<Control<'a>, StopReason> {
        if right {
            let last = items.len() - 1;
            let elem = items[last].clone();
            self.push_list_step(ListStep::FoldApply {
                func: func.clone(),
                items,
                second_arg: acc,
                next: last,
                right: true,
            })?;
            self.apply(func, elem)
        } else {
            let elem = items[0].clone();
            self.push_list_step(ListStep::FoldApply {
                func: func.clone(),
                items,
                second_arg: elem,
                next: 1,
                right: false,
            })?;
            self.apply(func, acc)
        }
    }

    #[allow(
        clippy::too_many_lines,
        reason = "exhaustive continuation dispatch for reviewed list combinators"
    )]
    pub(super) fn step_list_return(
        &mut self,
        step: ListStep<'a>,
        value: Value<'a>,
    ) -> Result<Control<'a>, StopReason> {
        match step {
            ListStep::Map {
                func,
                items,
                next,
                mut done,
            } => {
                self.budget.charge_bytes(SLOT_BYTES)?;
                done.push(value);
                if next < items.len() {
                    let elem = items[next].clone();
                    self.push_list_step(ListStep::Map {
                        func: func.clone(),
                        items,
                        next: next + 1,
                        done,
                    })?;
                    self.apply(func, elem)
                } else {
                    Ok(Control::Return(Value::List(Rc::new(done))))
                }
            }
            ListStep::MapIndexedApply {
                func,
                items,
                index,
                done,
            } => {
                let elem = items[index].clone();
                self.push_list_step(ListStep::MapIndexedCollect {
                    func,
                    items,
                    next: index + 1,
                    done,
                })?;
                self.apply(value, elem)
            }
            ListStep::MapIndexedCollect {
                func,
                items,
                next,
                mut done,
            } => {
                self.budget.charge_bytes(SLOT_BYTES)?;
                done.push(value);
                if next < items.len() {
                    let idx_i32 = i32::try_from(next).map_err(|_| StopReason::PossibleTrap)?;
                    self.push_list_step(ListStep::MapIndexedApply {
                        func: func.clone(),
                        items,
                        index: next,
                        done,
                    })?;
                    self.apply(func, Value::Int(idx_i32))
                } else {
                    Ok(Control::Return(Value::List(Rc::new(done))))
                }
            }
            ListStep::Filter {
                pred,
                items,
                current,
                next,
                mut done,
            } => {
                let Value::Bool(keep) = value else {
                    return Err(StopReason::UnsafeContext);
                };
                if keep {
                    self.budget.charge_bytes(SLOT_BYTES)?;
                    done.push(current);
                }
                if next < items.len() {
                    let elem = items[next].clone();
                    self.push_list_step(ListStep::Filter {
                        pred: pred.clone(),
                        items,
                        current: elem.clone(),
                        next: next + 1,
                        done,
                    })?;
                    self.apply(pred, elem)
                } else {
                    Ok(Control::Return(Value::List(Rc::new(done))))
                }
            }
            ListStep::FilterMap {
                func,
                items,
                next,
                mut done,
            } => {
                match value {
                    Value::Con { ctor, args, .. }
                        if self.lang.is(Lang::Some, &ctor.module, &ctor.name)
                            && args.len() == 1 =>
                    {
                        self.budget.charge_bytes(SLOT_BYTES)?;
                        done.push(args[0].clone());
                    }
                    Value::Con { ctor, args, .. }
                        if self.lang.is(Lang::None, &ctor.module, &ctor.name)
                            && args.is_empty() => {}
                    _ => return Err(StopReason::UnsafeContext),
                }
                if next < items.len() {
                    let elem = items[next].clone();
                    self.push_list_step(ListStep::FilterMap {
                        func: func.clone(),
                        items,
                        next: next + 1,
                        done,
                    })?;
                    self.apply(func, elem)
                } else {
                    Ok(Control::Return(Value::List(Rc::new(done))))
                }
            }
            ListStep::FlatMap {
                func,
                items,
                next,
                mut done,
            } => {
                let Value::List(chunk) = value else {
                    return Err(StopReason::UnsafeContext);
                };
                let add_bytes = u32::try_from(chunk.len())
                    .unwrap_or(u32::MAX)
                    .saturating_mul(SLOT_BYTES);
                self.budget.charge_bytes(add_bytes)?;
                for item in chunk.iter() {
                    done.push(item.clone());
                }
                if next < items.len() {
                    let elem = items[next].clone();
                    self.push_list_step(ListStep::FlatMap {
                        func: func.clone(),
                        items,
                        next: next + 1,
                        done,
                    })?;
                    self.apply(func, elem)
                } else {
                    Ok(Control::Return(Value::List(Rc::new(done))))
                }
            }
            ListStep::FoldApply {
                func,
                items,
                second_arg,
                next,
                right,
            } => {
                self.push_list_step(ListStep::FoldNext {
                    func,
                    items,
                    next,
                    right,
                })?;
                self.apply(value, second_arg)
            }
            ListStep::FoldNext {
                func,
                items,
                next,
                right,
            } => {
                if right {
                    if next == 0 {
                        return Ok(Control::Return(value));
                    }
                    let idx = next - 1;
                    let elem = items[idx].clone();
                    self.push_list_step(ListStep::FoldApply {
                        func: func.clone(),
                        items,
                        second_arg: value,
                        next: idx,
                        right: true,
                    })?;
                    self.apply(func, elem)
                } else {
                    if next >= items.len() {
                        return Ok(Control::Return(value));
                    }
                    let elem = items[next].clone();
                    self.push_list_step(ListStep::FoldApply {
                        func: func.clone(),
                        items,
                        second_arg: elem,
                        next: next + 1,
                        right: false,
                    })?;
                    self.apply(func, value)
                }
            }
            ListStep::AnyAll {
                pred,
                items,
                next,
                is_any,
            } => {
                let Value::Bool(flag) = value else {
                    return Err(StopReason::UnsafeContext);
                };
                if flag == is_any {
                    return Ok(Control::Return(Value::Bool(is_any)));
                }
                if next < items.len() {
                    let elem = items[next].clone();
                    self.push_list_step(ListStep::AnyAll {
                        pred: pred.clone(),
                        items,
                        next: next + 1,
                        is_any,
                    })?;
                    self.apply(pred, elem)
                } else {
                    Ok(Control::Return(Value::Bool(!is_any)))
                }
            }
        }
    }
}
