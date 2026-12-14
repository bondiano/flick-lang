//! Tier-neutral continuation state machine for `Intrinsic::ListSortBy`.
//!
//! Uses index-based stable binary insertion sort for small runs (`RUN = 16`)
//! followed by bottom-up index merge sort over a pair of `usize` buffers so the
//! backing list elements are never duplicated while comparing and equal-key input
//! order is always preserved.

use std::cmp::Ordering;
use std::{mem, slice};

use super::list_ops::{dup_reps, slice_reps};
use super::{Data, Error, Fuel, Heap, Value, charge};

const RUN: usize = 16;

/// Next control action requested of the driving VM tier while sorting a list.
#[derive(Debug)]
pub enum ListSortStep {
    /// Sorting completed with an owned `$list` value.
    Return(Value),
    /// Invoke `callee(arg)` on the VM frame stack and resume via [`resume_sort_by`].
    Call {
        callee: Value,
        arg: Value,
        state: Box<ListSortState>,
    },
}

#[derive(Debug)]
enum Stage {
    Insertion {
        lo: usize,
        run_end: usize,
        i: usize,
        bounds: Option<(usize, usize)>,
    },
    MergeCheck {
        width: usize,
        lo: usize,
        mid: usize,
        hi: usize,
        from_a: bool,
    },
    Merge {
        width: usize,
        lo: usize,
        mid: usize,
        hi: usize,
        from_a: bool,
        i: usize,
        j: usize,
        k: usize,
    },
    Idle,
}

#[derive(Debug)]
enum CallStage {
    First { rhs_idx: usize },
    Second,
}

/// Next control action for direct 2-argument comparators (`cmp(lhs, rhs)`).
#[derive(Debug)]
pub enum DirectSortStep {
    /// Sorting completed with an owned `$list` value.
    Return(Value),
    /// Invoke cached direct entry on `(lhs, rhs)` again (mutating `ListSortState` in place).
    Compare { lhs: Value, rhs: Value },
}

#[derive(Debug)]
enum SortAdvance {
    Done(Value),
    Compare { lhs_idx: usize, rhs_idx: usize },
}

/// Resumable sort state owned by a VM frame continuation (`Destination::ListSort` / `End::ListSort`).
#[derive(Debug)]
pub struct ListSortState {
    cmp: Value,
    list: Value,
    reps: Vec<Value>,
    buf_a: Vec<usize>,
    buf_b: Vec<usize>,
    stage: Stage,
    call: CallStage,
    binary_direct: Option<(usize, bool)>,
}

impl ListSortState {
    /// Returns the cached `(direct_code, has_captures)` entry when binary fusion is enabled.
    #[must_use]
    pub const fn binary_direct(&self) -> Option<(usize, bool)> {
        self.binary_direct
    }

    /// Records the cached direct binary entry for all subsequent comparisons in this sort.
    pub fn set_binary_direct(&mut self, direct_code: usize, has_captures: bool) {
        self.binary_direct = Some((direct_code, has_captures));
    }

    /// Borrows the original comparator closure kept alive by this sort state.
    #[must_use]
    pub const fn cmp_value(&self) -> &Value {
        &self.cmp
    }

    /// Returns `true` when the next expected callback is the first curried stage (`cmp(lhs)`).
    #[must_use]
    pub const fn is_first_stage(&self) -> bool {
        matches!(self.call, CallStage::First { .. })
    }

    /// Duplicates the right-hand comparison operand and transitions the sort state
    /// directly to awaiting the `Ordering` return value for `cmp(lhs, rhs)` fusion.
    pub fn advance_to_second_arg(&mut self, heap: &mut Heap) -> Result<Value, Error> {
        let CallStage::First { rhs_idx } = self.call else {
            return Err(Error::UnsupportedPrimitive(
                "list sort second-stage requested out of order".into(),
            ));
        };
        let rhs = heap.dup(&self.reps[rhs_idx])?;
        self.call = CallStage::Second;
        Ok(rhs)
    }

    /// Transfers all owned VM heap roots kept alive by this sort into `roots` for
    /// error, exception, effect-discard, or interruption unwinding.
    pub fn drain_roots(self, roots: &mut Vec<Value>) {
        roots.push(self.cmp);
        roots.push(self.list);
    }

    fn take_owned_roots(&mut self) -> Vec<Value> {
        let cmp = mem::replace(&mut self.cmp, Value::Unit);
        let list = mem::replace(&mut self.list, Value::Unit);
        self.reps.clear();
        vec![cmp, list]
    }

    fn drop_all_mut(&mut self, heap: &mut Heap) -> Result<(), Error> {
        let roots = self.take_owned_roots();
        heap.drop_values(roots)
    }

    fn drop_all(mut self, heap: &mut Heap) -> Result<(), Error> {
        self.drop_all_mut(heap)
    }

    /// Resumes `self` in place after a cached binary comparator returned `Ordering`,
    /// avoiding `Box<ListSortState>` reallocation and comparator duplication.
    pub fn resume_direct_in_place(
        &mut self,
        heap: &mut Heap,
        returned: Value,
        fuel: Fuel<'_>,
    ) -> Result<DirectSortStep, Error> {
        if let Err(err) = charge(fuel, 1) {
            let _ = heap.drop_value(returned);
            let _ = self.drop_all_mut(heap);
            return Err(err);
        }
        match resume_second_stage(self, heap, returned)? {
            SortAdvance::Done(value) => Ok(DirectSortStep::Return(value)),
            SortAdvance::Compare { lhs_idx, rhs_idx } => {
                let lhs = match heap.dup(&self.reps[lhs_idx]) {
                    Ok(lhs) => lhs,
                    Err(err) => {
                        let _ = self.drop_all_mut(heap);
                        return Err(err);
                    }
                };
                let rhs = match heap.dup(&self.reps[rhs_idx]) {
                    Ok(rhs) => rhs,
                    Err(err) => {
                        let _ = heap.drop_value(lhs);
                        let _ = self.drop_all_mut(heap);
                        return Err(err);
                    }
                };
                Ok(DirectSortStep::Compare { lhs, rhs })
            }
        }
    }
}

/// Begins `List.sort_by cmp list`, consuming owned `cmp` and `list`.
pub fn start_sort_by(
    heap: &mut Heap,
    cmp: Value,
    list: Value,
    fuel: Fuel<'_>,
) -> Result<ListSortStep, Error> {
    if let Err(err) = heap.admit_values(slice::from_ref(&cmp)) {
        let _ = heap.drop_values(vec![cmp, list]);
        return Err(err);
    }
    if let Err(err) = heap.admit_values(slice::from_ref(&list)) {
        let _ = heap.drop_values(vec![cmp, list]);
        return Err(err);
    }
    let reps = match slice_reps(heap, &list) {
        Ok(reps) => reps,
        Err(err) => {
            let _ = heap.drop_values(vec![cmp, list]);
            return Err(err);
        }
    };
    let n = reps.len();
    if let Err(err) = charge(fuel, 1) {
        let _ = heap.drop_values(vec![cmp, list]);
        return Err(err);
    }
    if n == 0 {
        heap.drop_values(vec![cmp, list])?;
        return Ok(ListSortStep::Return(heap.construct("$list", Vec::new())?));
    }
    if n == 1 {
        let elems = match dup_reps(heap, &reps) {
            Ok(elems) => elems,
            Err(err) => {
                let _ = heap.drop_values(vec![cmp, list]);
                return Err(err);
            }
        };
        heap.drop_values(vec![cmp, list])?;
        return Ok(ListSortStep::Return(heap.construct("$list", elems)?));
    }
    if let Err(err) = charge(fuel, n) {
        let _ = heap.drop_values(vec![cmp, list]);
        return Err(err);
    }

    let buf_a: Vec<usize> = (0..n).collect();
    let buf_b = vec![0; n];
    let lhs = buf_a[1];
    let rhs = buf_a[0];
    let state = Box::new(ListSortState {
        cmp,
        list,
        reps,
        buf_a,
        buf_b,
        stage: Stage::Insertion {
            lo: 0,
            run_end: RUN.min(n),
            i: 1,
            bounds: None,
        },
        call: CallStage::First { rhs_idx: rhs },
        binary_direct: None,
    });
    finish_curried_advance(
        state,
        SortAdvance::Compare {
            lhs_idx: lhs,
            rhs_idx: rhs,
        },
        heap,
    )
}

/// Resumes `state` after the comparator returned `returned`.
pub fn resume_sort_by(
    mut state: ListSortState,
    heap: &mut Heap,
    returned: Value,
    fuel: Fuel<'_>,
) -> Result<ListSortStep, Error> {
    if let Err(err) = charge(fuel, 1) {
        let _ = heap.drop_value(returned);
        let _ = state.drop_all(heap);
        return Err(err);
    }
    match state.call {
        CallStage::First { rhs_idx } => {
            let arg = match heap.dup(&state.reps[rhs_idx]) {
                Ok(arg) => arg,
                Err(err) => {
                    let _ = heap.drop_value(returned);
                    let _ = state.drop_all(heap);
                    return Err(err);
                }
            };
            state.call = CallStage::Second;
            Ok(ListSortStep::Call {
                callee: returned,
                arg,
                state: Box::new(state),
            })
        }
        CallStage::Second => {
            let advance = resume_second_stage(&mut state, heap, returned)?;
            finish_curried_advance(Box::new(state), advance, heap)
        }
    }
}

/// Resumes `state` directly after a cached binary comparator call returned `Ordering`.
pub fn resume_direct_sort_by(
    mut state: Box<ListSortState>,
    heap: &mut Heap,
    returned: Value,
    fuel: Fuel<'_>,
) -> Result<(DirectSortStep, Box<ListSortState>), Error> {
    let step = state.resume_direct_in_place(heap, returned, fuel)?;
    Ok((step, state))
}

fn resume_second_stage(
    state: &mut ListSortState,
    heap: &mut Heap,
    returned: Value,
) -> Result<SortAdvance, Error> {
    let ord = match read_ordering(heap, &returned) {
        Ok(ord) => ord,
        Err(err) => {
            let _ = heap.drop_value(returned);
            let _ = state.drop_all_mut(heap);
            return Err(err);
        }
    };
    if let Err(err) = heap.drop_value(returned) {
        let _ = state.drop_all_mut(heap);
        return Err(err);
    }
    step_stage(state, heap, ord == Ordering::Less)
}

fn step_stage(
    state: &mut ListSortState,
    heap: &mut Heap,
    is_less: bool,
) -> Result<SortAdvance, Error> {
    let current_stage = mem::replace(&mut state.stage, Stage::Idle);
    match current_stage {
        Stage::Insertion {
            lo,
            run_end,
            i,
            bounds,
        } => step_insertion(state, heap, lo, run_end, i, bounds, is_less),
        Stage::MergeCheck {
            width,
            lo,
            mid,
            hi,
            from_a,
        } => {
            if !is_less {
                let (from, to) = buffers_pair(&mut state.buf_a, &mut state.buf_b, from_a);
                to[lo..hi].copy_from_slice(&from[lo..hi]);
                return advance_merge_pass(state, heap, width, hi, from_a);
            }
            let (from, _) = buffers_pair(&mut state.buf_a, &mut state.buf_b, from_a);
            let lhs = from[mid];
            let rhs = from[lo];
            state.stage = Stage::Merge {
                width,
                lo,
                mid,
                hi,
                from_a,
                i: lo,
                j: mid,
                k: lo,
            };
            Ok(ask_compare(state, lhs, rhs))
        }
        Stage::Merge {
            width,
            lo,
            mid,
            hi,
            from_a,
            mut i,
            mut j,
            mut k,
        } => {
            let (from, to) = buffers_pair(&mut state.buf_a, &mut state.buf_b, from_a);
            if is_less {
                to[k] = from[j];
                j += 1;
            } else {
                to[k] = from[i];
                i += 1;
            }
            k += 1;
            if i < mid && j < hi {
                let lhs = from[j];
                let rhs = from[i];
                state.stage = Stage::Merge {
                    width,
                    lo,
                    mid,
                    hi,
                    from_a,
                    i,
                    j,
                    k,
                };
                return Ok(ask_compare(state, lhs, rhs));
            }
            if i < mid {
                to[k..hi].copy_from_slice(&from[i..mid]);
            } else if j < hi {
                to[k..hi].copy_from_slice(&from[j..hi]);
            }
            advance_merge_pass(state, heap, width, hi, from_a)
        }
        Stage::Idle => {
            let _ = state.drop_all_mut(heap);
            Err(Error::UnsupportedPrimitive(
                "list sort runner resumed while idle".into(),
            ))
        }
    }
}

fn step_insertion(
    state: &mut ListSortState,
    heap: &mut Heap,
    lo: usize,
    run_end: usize,
    i: usize,
    bounds: Option<(usize, usize)>,
    is_less: bool,
) -> Result<SortAdvance, Error> {
    match bounds {
        None => {
            if !is_less {
                return advance_insertion(state, heap, lo, run_end, i + 1);
            }
            let b_hi = i - 1;
            if lo < b_hi {
                let mid = lo + (b_hi - lo) / 2;
                let lhs = state.buf_a[i];
                let rhs = state.buf_a[mid];
                state.stage = Stage::Insertion {
                    lo,
                    run_end,
                    i,
                    bounds: Some((lo, b_hi)),
                };
                Ok(ask_compare(state, lhs, rhs))
            } else {
                state.buf_a[lo..=i].rotate_right(1);
                advance_insertion(state, heap, lo, run_end, i + 1)
            }
        }
        Some((mut b_lo, mut b_hi)) => {
            let mid = b_lo + (b_hi - b_lo) / 2;
            if is_less {
                b_hi = mid;
            } else {
                b_lo = mid + 1;
            }
            if b_lo < b_hi {
                let next_mid = b_lo + (b_hi - b_lo) / 2;
                let lhs = state.buf_a[i];
                let rhs = state.buf_a[next_mid];
                state.stage = Stage::Insertion {
                    lo,
                    run_end,
                    i,
                    bounds: Some((b_lo, b_hi)),
                };
                Ok(ask_compare(state, lhs, rhs))
            } else {
                state.buf_a[b_lo..=i].rotate_right(1);
                advance_insertion(state, heap, lo, run_end, i + 1)
            }
        }
    }
}

fn advance_insertion(
    state: &mut ListSortState,
    heap: &mut Heap,
    mut lo: usize,
    mut run_end: usize,
    mut i: usize,
) -> Result<SortAdvance, Error> {
    let n = state.reps.len();
    loop {
        if i < run_end {
            let lhs = state.buf_a[i];
            let rhs = state.buf_a[i - 1];
            state.stage = Stage::Insertion {
                lo,
                run_end,
                i,
                bounds: None,
            };
            return Ok(ask_compare(state, lhs, rhs));
        }
        lo = run_end;
        if lo + 1 < n {
            run_end = (lo + RUN).min(n);
            i = lo + 1;
            continue;
        }
        break;
    }
    advance_merge_pass(state, heap, RUN, 0, true)
}

fn advance_merge_pass(
    state: &mut ListSortState,
    heap: &mut Heap,
    mut width: usize,
    mut lo: usize,
    mut from_a: bool,
) -> Result<SortAdvance, Error> {
    let n = state.reps.len();
    loop {
        if width >= n {
            return finish_sort(state, heap, from_a);
        }
        if lo >= n {
            width *= 2;
            lo = 0;
            from_a = !from_a;
            continue;
        }
        let mid = (lo + width).min(n);
        let hi = (mid + width).min(n);
        let (from, to) = buffers_pair(&mut state.buf_a, &mut state.buf_b, from_a);
        if mid >= hi {
            to[lo..hi].copy_from_slice(&from[lo..hi]);
            lo = hi;
            continue;
        }
        let lhs = from[mid];
        let rhs = from[mid - 1];
        state.stage = Stage::MergeCheck {
            width,
            lo,
            mid,
            hi,
            from_a,
        };
        return Ok(ask_compare(state, lhs, rhs));
    }
}

fn finish_sort(
    state: &mut ListSortState,
    heap: &mut Heap,
    from_a: bool,
) -> Result<SortAdvance, Error> {
    let indices = if from_a { &state.buf_a } else { &state.buf_b };
    let mut elems = Vec::with_capacity(indices.len());
    for &idx in indices {
        match heap.dup(&state.reps[idx]) {
            Ok(owned) => elems.push(owned),
            Err(err) => {
                let _ = heap.drop_values(elems);
                let _ = state.drop_all_mut(heap);
                return Err(err);
            }
        }
    }
    if let Err(err) = state.drop_all_mut(heap) {
        let _ = heap.drop_values(elems);
        return Err(err);
    }
    let list_val = heap.construct("$list", elems)?;
    Ok(SortAdvance::Done(list_val))
}

fn ask_compare(state: &mut ListSortState, lhs_idx: usize, rhs_idx: usize) -> SortAdvance {
    state.call = CallStage::First { rhs_idx };
    SortAdvance::Compare { lhs_idx, rhs_idx }
}

fn finish_curried_advance(
    mut state: Box<ListSortState>,
    advance: SortAdvance,
    heap: &mut Heap,
) -> Result<ListSortStep, Error> {
    match advance {
        SortAdvance::Done(value) => Ok(ListSortStep::Return(value)),
        SortAdvance::Compare {
            lhs_idx,
            rhs_idx: _,
        } => {
            let callee = match heap.dup(&state.cmp) {
                Ok(callee) => callee,
                Err(err) => {
                    let _ = state.drop_all_mut(heap);
                    return Err(err);
                }
            };
            let arg = match heap.dup(&state.reps[lhs_idx]) {
                Ok(arg) => arg,
                Err(err) => {
                    let _ = heap.drop_value(callee);
                    let _ = state.drop_all_mut(heap);
                    return Err(err);
                }
            };
            Ok(ListSortStep::Call { callee, arg, state })
        }
    }
}

fn buffers_pair<'a>(
    buf_a: &'a mut [usize],
    buf_b: &'a mut [usize],
    from_a: bool,
) -> (&'a [usize], &'a mut [usize]) {
    if from_a {
        (buf_a, buf_b)
    } else {
        (buf_b, buf_a)
    }
}

fn read_ordering(heap: &Heap, value: &Value) -> Result<Ordering, Error> {
    let Value::Object(token) = value else {
        return Err(Error::PatternKind("Prelude.Ordering"));
    };
    let Data::Tagged {
        tag,
        ordinary_fields,
        fields,
        ..
    } = &heap.object(token.id())?.data
    else {
        return Err(Error::PatternKind("Prelude.Ordering"));
    };
    if *ordinary_fields != 0 || !fields.is_empty() {
        return Err(Error::PatternKind("Prelude.Ordering"));
    }
    match tag.as_str() {
        "Prelude.Ordering.LT" => Ok(Ordering::Less),
        "Prelude.Ordering.EQ" => Ok(Ordering::Equal),
        "Prelude.Ordering.GT" => Ok(Ordering::Greater),
        _ => Err(Error::PatternKind("Prelude.Ordering")),
    }
}

#[cfg(test)]
#[path = "list_sort_tests.rs"]
mod tests;
