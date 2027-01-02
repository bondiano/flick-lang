//! Definitions lowered side by side. Each is lowered as if it were the only
//! one, its codes and loops numbered from zero, and linked behind those before
//! it once the code asks for it. The program is the one that lowering them in
//! turn gives.

use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use std::sync::{Condvar, Mutex, PoisonError};
use std::thread;

use flick_ir::ItemKind;

use crate::ir::memory::{CodeId, Name, Operation, Program};
use crate::parallel::parallel;

use super::super::codes::{code_mut, each_operation_mut};
use super::loops::LOOP;
use super::{Context, Lower, LowerError};

/// Fewer definitions than these take less time than starting threads.
pub(super) const FEW: usize = 64;

/// A definition lowered on its own, and why that failed: the error counts
/// when it is linked.
pub(super) struct Definition<'a> {
    lower: Lower<'a>,
    result: Result<(), LowerError>,
}

/// Lowers `first` and all that they ask for.
fn lower_asked<'a>(cx: &'a Context<'a>, first: &[&Name]) -> HashMap<&'a Name, Definition<'a>> {
    // the rest is lowered in turn: the names of a pattern share a code, and so
    // do the calls of a function that must not allocate
    let alone = |name: &Name| {
        let (name, item) = cx.sources.get_key_value(name)?;
        let shares = matches!(item.kind, ItemKind::Destructure { .. });
        (!shares && !cx.demands.contains_key(name)).then_some(name)
    };
    let first = first.iter().filter_map(|name| alone(name)).collect();
    let lowered = follow(first, |name| {
        let mut lower = Lower::new(cx);
        let result = lower.global(name, None);
        let asked = lower.pending_globals.iter();
        let asked = asked.filter_map(|(name, _)| alone(name)).collect();
        (Definition { lower, result }, asked)
    });
    lowered.into_iter().collect()
}

struct Queue<T> {
    waiting: Vec<T>,
    seen: HashSet<T>,
    /// How many are in work: each may ask for more.
    in_work: usize,
}

impl<T: Copy + Eq + Hash> Queue<T> {
    fn ask(&mut self, items: Vec<T>) {
        for item in items {
            if self.seen.insert(item) {
                self.waiting.push(item);
            }
        }
    }
}

/// `f` of each item of `first` and of the items it asks for, each once, spread
/// over the available cores, in no particular order.
fn follow<T, R>(first: Vec<T>, f: impl Fn(T) -> (R, Vec<T>) + Sync) -> Vec<(T, R)>
where
    T: Copy + Eq + Hash + Send,
    R: Send,
{
    let mut queue = Queue {
        waiting: Vec::new(),
        seen: HashSet::new(),
        in_work: 0,
    };
    queue.ask(first);
    let (queue, change) = (Mutex::new(queue), Condvar::new());
    let lock = || queue.lock().unwrap_or_else(PoisonError::into_inner);
    let next = || {
        let mut queue = (change.wait_while(lock(), |q| q.waiting.is_empty() && q.in_work > 0))
            .unwrap_or_else(PoisonError::into_inner);
        let item = queue.waiting.pop()?;
        queue.in_work += 1;
        Some(item)
    };
    let cores = thread::available_parallelism().map_or(1, usize::from);
    let workers: Vec<usize> = (0..cores).collect();
    let done = parallel(&workers, |_| {
        let mut done = Vec::new();
        while let Some(item) = next() {
            // also when `f` panics, or the others would wait forever
            let _finished = Finally(|| {
                lock().in_work -= 1;
                change.notify_all();
            });
            let (result, asked) = f(item);
            lock().ask(asked);
            done.push((item, result));
        }
        done
    });
    done.into_iter().flatten().collect()
}

struct Finally<F: Fn()>(F);

impl<F: Fn()> Drop for Finally<F> {
    fn drop(&mut self) {
        (self.0)();
    }
}

/// Where the codes and loops of a definition start in the program.
#[derive(Clone, Copy)]
struct Place {
    code: CodeId,
    of_loops: usize,
}

impl<'a> Lower<'a> {
    /// Lowers all that the code asks for once that is worth starting threads.
    pub(super) fn lower_ahead(&mut self) {
        if !self.in_turn && self.pending_globals.len() >= FEW {
            self.in_turn = true;
            let first: Vec<&Name> = self.pending_globals.iter().map(|(name, _)| name).collect();
            self.apart = lower_asked(self.cx, &first);
        }
    }

    /// Adds a definition lowered on its own, as [`Self::global`] would lower
    /// it now.
    pub(super) fn link(&mut self, definition: Definition<'a>) -> Result<(), LowerError> {
        let Definition { lower, result } = definition;
        let at = Place {
            code: self.next,
            of_loops: self.loop_counter,
        };
        result.map_err(|error| match error {
            LowerError::Ownership { code, error } => LowerError::Ownership {
                code: code + at.code,
                error,
            },
            other => other,
        })?;
        self.next += lower.next;
        self.loop_counter += lower.loop_counter;
        (self.initializers)
            .extend((lower.initializers.into_iter()).map(|(name, code)| (name, code + at.code)));
        self.add(lower.program, at);
        if let (Some(all), Some(typed)) = (&mut self.typed, lower.typed) {
            all.add(typed, at.code);
        }
        if let (Some(all), Some(fused)) = (&mut self.list_fuse, lower.list_fuse) {
            all.add_report(fused);
        }
        for (name, span) in lower.pending_globals {
            self.enqueue_global(&name, span);
        }
        Ok(())
    }

    fn add(&mut self, program: Program, at: Place) {
        let Program {
            functions,
            globals,
            op_spans,
            op_evidence,
            op_ownership,
            debug,
            // of the whole program, or of code that is lowered in turn
            c_structs: _,
            sole_tags: _,
            no_alloc: _,
        } = program;
        let all = &mut self.program;
        let moved = |(code, index): (CodeId, usize)| (code + at.code, index);
        all.functions
            .extend(functions.into_iter().map(|(code, mut function)| {
                each_operation_mut(&mut function, |operation| move_operation(operation, at));
                (code + at.code, function)
            }));
        all.globals.extend(globals.into_iter().map(|mut global| {
            global.initializer += at.code;
            global
        }));
        (all.op_spans).extend(op_spans.into_iter().map(|(site, span)| (moved(site), span)));
        (all.op_evidence).extend(op_evidence.into_iter().map(|(site, e)| (moved(site), e)));
        (all.op_ownership).extend(op_ownership.into_iter().map(|(site, o)| (moved(site), o)));
        (all.debug.locals).extend(
            (debug.locals.into_iter()).map(|((code, site), local)| ((code + at.code, site), local)),
        );
        (all.debug.functions).extend(
            (debug.functions.into_iter()).map(|(code, function)| (code + at.code, function)),
        );
    }
}

fn move_operation(operation: &mut Operation, at: Place) {
    if let Some(code) = code_mut(operation) {
        *code += at.code;
    }
    if let Operation::Loop { id, .. } | Operation::LoopExit { id, .. } = operation
        && let Some(number) = id.strip_prefix(LOOP)
        && let Ok(number) = number.parse::<usize>()
    {
        *id = format!("{LOOP}{}", number + at.of_loops);
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};
    use std::panic::catch_unwind;

    use super::super::{AggregatePolicy, LowerFlags, lower_in_with_typed, scalar_context};
    use super::follow;
    use crate::build;
    use crate::ir::memory::{Name, Operation};
    use crate::opt::perceus::each_operation_mut;

    #[test]
    fn each_item_asked_for_is_worked_on_once() {
        let halves = |n: u32| (n * 10, vec![n / 2, n / 3]);
        let mut done = follow(vec![100, 7, 100], halves);
        done.sort_unstable();
        let expected = [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 16, 25, 33, 50, 100];
        assert_eq!(done, expected.map(|n| (n, n * 10)));
    }

    #[test]
    fn a_panic_ends_the_work_of_all() {
        let stops_at_3 = |n: u32| {
            assert_ne!(n, 3);
            ((), (n < 9).then_some(n + 1).into_iter().collect())
        };
        assert!(catch_unwind(|| follow(vec![0], stops_at_3)).is_err());
    }

    #[test]
    fn definitions_lowered_side_by_side_make_the_program_of_a_lowering_in_turn() {
        let modules = build::builtin_modules();
        let mut loops = 0;
        for module in ["List", "String", "HashMap", "Json", "Stream", "DateTime"] {
            let exports = (modules.iter().find(|m| m.name == module))
                .unwrap_or_else(|| panic!("{module}"))
                .exports
                .values
                .iter();
            let roots: Vec<Name> = exports.map(|v| Name::new(module, &v.name)).collect();
            let [together, in_turn] = [false, true].map(|in_turn| {
                let declarations = build::builtin_declarations().iter().map(AsRef::as_ref);
                let declarations = scalar_context::ScalarContext::new(declarations);
                lower_in_with_typed(
                    modules.iter(),
                    &roots.iter().collect::<Vec<_>>(),
                    Some(declarations.expect("the declarations")),
                    LowerFlags {
                        allow_foreign_bridge: true,
                        confirms_no_alloc: true,
                        in_turn,
                        ..LowerFlags::default()
                    },
                    BTreeMap::new(),
                    BTreeSet::new(),
                    AggregatePolicy::default(),
                    true,
                )
                .unwrap_or_else(|error| panic!("{module}: {error}"))
            });
            assert!(together.program == in_turn.program, "{module}");
            assert!(together.typed == in_turn.typed, "{module}: types");
            for mut function in together.program.functions.into_values() {
                each_operation_mut(&mut function, |operation| {
                    loops += usize::from(matches!(operation, Operation::Loop { .. }));
                });
            }
        }
        assert!(loops > 1, "no code has two loops to tell apart");
    }
}
