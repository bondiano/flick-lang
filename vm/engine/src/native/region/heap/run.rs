//! Compiles the regions and calls them.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use std::sync::Arc;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatHeap, FlatVal};
use flick_vm_core::record_shapes::RecordShapeConfig;

use super::super::layout::{
    BAILOUT_LEAVE, BAILOUT_RAISE, NOTE_EVALUATED, NOTE_TAKEN, val_initializing, val_uninit,
};
use super::exits::Place;
use super::left::{Left, LeftPart};
use super::literals::{MOST_CALLS, take_literals};
use super::module::encode;
use super::select::HeapPlan;
use crate::flat_list::take_items;
use crate::machine_state::GlobalState;
use crate::native::backend::{
    RegionBackend, RegionExecution, RegionInstance, RegionModule, RegionStart,
};
use crate::native::plan_descriptor::{
    RegionSiteId, SafepointMapping, ValidatedRegionPlan, active_boundary_descriptor,
};

/// The fuel after which the machine gets a loop back, a few milliseconds of it.
const LOOP_FUEL: i64 = 1_000_000;

/// The bytes a call that makes `Ref`s may add to the heap. Only the machine frees
/// those that hold themselves, so the interpreter runs a call that needs more.
const MOST_BYTES_WITH_REFS: u32 = 64 << 20;

/// The compiled regions of one program.
pub(crate) struct HeapRegions {
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) wasm: Arc<Vec<u8>>,
    /// Tells the instances of different modules apart.
    id: u64,
    module: Box<dyn RegionModule>,
    /// The VM globals some region reads, then the arms it runs: that of an operation
    /// is `first_arm` and its number.
    globals: Vec<usize>,
    first_arm: usize,
    /// The functions of the arms that native code can run for each operation.
    arms: BTreeMap<usize, BTreeSet<usize>>,
    /// In the order of the plan.
    entries: Vec<Entry>,
    /// Where the functions can be left.
    places: Vec<Place>,
    /// The first of the functions that only run a loop.
    first_loop: usize,
}

struct Entry {
    /// Whether a call can make objects.
    makes: bool,
    /// Whether a call can make a `Ref`.
    makes_refs: bool,
    yields: bool,
    /// The places in `HeapRegions::globals` of those the entry reads. A closure it
    /// applies can read more.
    globals: Vec<usize>,
}

impl fmt::Debug for HeapRegions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HeapRegions")
            .field("entries", &self.entries.len())
            .finish_non_exhaustive()
    }
}

/// The state of the machine that a call needs.
pub(crate) struct Call<'a> {
    pub(crate) execution: usize,
    pub(crate) globals: &'a mut [GlobalState],
    /// The arms that answer operations now. They stay with the caller.
    pub(crate) arms: &'a [(usize, Option<FlatVal>)],
    /// Gets the operations whose arm the call had to know.
    pub(crate) unanswered: &'a mut Vec<usize>,
    /// Gets each `Ref` the call made that is still there.
    pub(crate) refs: &'a mut Vec<FlatVal>,
    /// Gets what the call yielded.
    pub(crate) items: &'a mut Vec<FlatVal>,
    /// They stay with the caller.
    pub(crate) args: &'a [FlatVal],
    pub(crate) fuel: i64,
    pub(crate) stack_budget: i32,
    /// What a test forces.
    pub(crate) hook_flags: i32,
}

/// How a call ended.
pub(crate) enum HeapRun {
    /// The result, owned by the caller, and the fuel that is left.
    Completed(FlatVal, i64),
    /// Like that, but with the error the region raised.
    Raised(FlatVal, i64),
    /// The interpreter goes on with these functions, the outermost first. There
    /// are none when the region only runs a loop and was left between two turns.
    Left(Vec<LeftPart>, i64),
    /// The region gave up and changed nothing.
    Bailout,
    Trap,
}

/// An instance over one heap, which keeps it between calls.
struct Loaded {
    module: u64,
    instance: Box<dyn RegionInstance>,
    /// The places in `HeapRegions::globals` of those that code needed without being
    /// given them. Every call gets them from then on.
    needed: Vec<usize>,
    /// The calls so far. Their number tells the literals of a call from older ones.
    calls: u32,
}

impl HeapRegions {
    /// Hands the validated `plan` to `backend` before emitting Wasm bytes,
    /// preserving lazy Wasm encoding for backends that consume [`RegionImage`].
    pub(crate) fn compile(backend: &dyn RegionBackend, plan: &HeapPlan) -> Result<Self, String> {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed) + 1;
        let globals = plan.regions.referenced_globals.clone();
        let entries = (plan.regions.entries.iter())
            .map(|entry| Entry {
                makes: plan.makers.contains(&entry.code),
                makes_refs: plan.ref_makers.contains(&entry.code),
                yields: entry.yields,
                globals: (globals.iter().enumerate())
                    .filter(|(_, gid)| entry.referenced_globals.contains(gid))
                    .map(|(at, _)| at)
                    .collect(),
            })
            .collect();
        let sites: Vec<RegionSiteId> = plan
            .regions
            .entries
            .iter()
            .map(|entry| RegionSiteId {
                function_code: entry.code,
                loop_pc: None,
                generation: id,
            })
            .collect();
        let safepoints: Vec<SafepointMapping> = plan
            .regions
            .entries
            .iter()
            .map(|entry| SafepointMapping {
                pc: 0,
                live_slots: (0..u16::try_from(entry.param_count).unwrap_or(0)).collect(),
                owner_active: false,
            })
            .collect();
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        let captured_wasm: OnceLock<Arc<Vec<u8>>> = OnceLock::new();
        let emitted_places = OnceLock::new();
        let emit_wasm = || {
            let image = encode(plan);
            debug_assert!(image.is_ok(), "{image:?}");
            let (image, places) = image?;
            let _ = emitted_places.set(places);
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            let _ = captured_wasm.set(Arc::clone(&image.wasm));
            Ok(image)
        };
        let req = ValidatedRegionPlan {
            sites,
            abi: active_boundary_descriptor(),
            entries: &plan.regions.entries,
            globals: &globals,
            makers: &plan.makers,
            safepoints,
            generation: id,
            emit_wasm: &emit_wasm,
        };
        let module = backend.compile_region_plan(&req)?;
        Ok(Self {
            id,
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            wasm: captured_wasm
                .into_inner()
                .unwrap_or_else(|| Arc::new(Vec::new())),
            module,
            globals,
            first_arm: plan.program.globals.len(),
            arms: plan.operations.arms(),
            entries,
            // code that is not Wasm has no ways out
            places: emitted_places.into_inner().unwrap_or_default(),
            first_loop: plan.first_loop,
        })
    }

    /// Whether native code can run the arm `code` for the operation `op`.
    pub(crate) fn runs_arm(&self, op: usize, code: usize) -> bool {
        (self.arms.get(&op)).is_some_and(|arms| arms.contains(&code))
    }

    /// Runs `entry` on objects of `heap`.
    pub(crate) fn run(&self, entry: usize, heap: &mut FlatHeap, call: &mut Call<'_>) -> HeapRun {
        let Some(mut loaded) = self.loaded(heap) else {
            return HeapRun::Bailout;
        };
        let run = loaded.run(self, entry, heap, call);
        heap.put_native_instance(loaded);
        run
    }

    /// The instance over `heap`, made on the first call.
    fn loaded(&self, heap: &mut FlatHeap) -> Option<Box<Loaded>> {
        if let Some(loaded) = heap.take_native_instance()
            && let Ok(loaded) = loaded.downcast::<Loaded>()
            && loaded.module == self.id
            && loaded.instance.is_over(heap)
            && loaded.calls < MOST_CALLS
        {
            return Some(loaded);
        }
        Some(Box::new(Loaded {
            module: self.id,
            instance: self.module.instantiate(heap)?,
            needed: Vec::new(),
            calls: 0,
        }))
    }
}

impl Loaded {
    fn run(
        &mut self,
        regions: &HeapRegions,
        entry: usize,
        heap: &mut FlatHeap,
        call: &mut Call<'_>,
    ) -> HeapRun {
        let Entry {
            makes,
            makes_refs,
            yields,
            ref globals,
        } = regions.entries[entry];
        let Ok(execution) = u32::try_from(call.execution) else {
            return HeapRun::Bailout;
        };
        let state = if makes {
            // the code keeps the fields of a record in the order of the source
            if heap.record_shape_config() != RecordShapeConfig::Named {
                return HeapRun::Bailout;
            }
            let Some(state) = heap.begin_new_objects() else {
                return HeapRun::Bailout;
            };
            if makes_refs {
                heap.limit_new_objects(MOST_BYTES_WITH_REFS);
            }
            heap.pause_loops_below(call.fuel - LOOP_FUEL.min(call.fuel / 2));
            state.cast_signed()
        } else {
            0
        };
        let start = RegionStart {
            execution: execution.cast_signed(),
            state,
            fuel: call.fuel,
            hook_flags: call.hook_flags,
            stack_budget: call.stack_budget,
        };
        self.calls += 1;
        let mut evaluated = Vec::new();
        let mut run = None;
        let entered = self.instance.enter(heap, &mut |region| {
            run = enter(
                region,
                entry,
                start,
                call,
                Reads {
                    ids: &regions.globals,
                    first_arm: regions.first_arm,
                    entry: globals,
                    needed: &mut self.needed,
                },
                &mut evaluated,
            );
        });
        let mut kept = heap.take_kept_values();
        let literals = take_literals(&mut kept);
        let items = if yields { kept.pop() } else { None };
        let items = items.map(|(_, [list, _])| list).filter(|&list| list != 0);
        let made = Made {
            evaluated,
            literals,
            items: items.map(FlatVal::from_raw),
        };
        let ended = match run {
            Some(Ended::Completed(..)) if makes && heap.has_taken_cell() => None,
            Some(Ended::Bailout) => None,
            other => other,
        };
        let left = match ended {
            Some(Ended::Left(_)) => Left::new(&regions.places, kept, heap),
            _ => None,
        };
        // the region borrowed its arguments, and what it gives can be in them
        let adopted = match (ended, left) {
            (Some(Ended::Completed(result, fuel, is_raised)), _) => {
                let mut roots = vec![result];
                adopt(heap, makes, &mut roots, made, call).map(|()| {
                    if is_raised {
                        HeapRun::Raised(roots[0], fuel)
                    } else {
                        HeapRun::Completed(roots[0], fuel)
                    }
                })
            }
            (Some(Ended::Left(fuel)), Some(left)) => {
                let mut roots = left.values();
                let is_new: Vec<_> = roots.iter().map(|value| value.is_new_object()).collect();
                adopt(heap, makes, &mut roots, made, call)
                    .and_then(|()| {
                        let owned = roots.into_iter().zip(is_new);
                        left.into_frames(heap, owned, regions.first_loop)
                    })
                    .map(|frames| HeapRun::Left(frames, fuel))
            }
            _ => {
                if makes {
                    heap.abandon_new_objects();
                }
                return if entered && run.is_none() {
                    HeapRun::Trap
                } else {
                    HeapRun::Bailout
                };
            }
        };
        adopted.unwrap_or(HeapRun::Trap)
    }
}

#[derive(Clone, Copy)]
enum Ended {
    /// The result, the fuel that is left and whether the result is an error.
    Completed(FlatVal, i64, bool),
    /// The fuel that is left when each function kept its slots.
    Left(i64),
    Bailout,
}

/// The VM globals that a call gets.
struct Reads<'a> {
    /// All that the module can read, with the arms from `first_arm` on.
    ids: &'a [usize],
    first_arm: usize,
    /// The places in `ids` of those the entry reads.
    entry: &'a [usize],
    /// Those that turned out to be read as well.
    needed: &'a mut Vec<usize>,
}

/// Calls `entry` of the region. `evaluated` gets the globals it computed itself.
/// `None` on a trap.
fn enter(
    region: &mut dyn RegionExecution,
    entry: usize,
    start: RegionStart,
    call: &mut Call<'_>,
    reads: Reads<'_>,
    evaluated: &mut Vec<(usize, FlatVal)>,
) -> Option<Ended> {
    if !region.reset(start) {
        return None;
    }
    let Reads {
        ids,
        first_arm,
        entry: globals,
        needed,
    } = reads;
    for &at in globals.iter().chain(&*needed) {
        let value = match call.globals.get(ids[at]) {
            Some(GlobalState::Initializing) => val_initializing(),
            Some(GlobalState::Ready(value)) => value.raw(),
            _ => val_uninit(),
        };
        region.set_global(at, value);
    }
    for &(op, arm) in call.arms {
        if let (Some(arm), Ok(at)) = (arm, ids.binary_search(&(first_arm + op))) {
            region.set_global(at, arm.raw());
        }
    }
    let result = FlatVal::from_raw(region.call(entry, call.args)?);
    let end = region.end();
    let ended = match end.bailout {
        _ if end.unwind_loop != -1 => Ended::Bailout,
        0 => Ended::Completed(result, end.fuel, false),
        BAILOUT_RAISE => Ended::Completed(result, end.fuel, true),
        BAILOUT_LEAVE if end.notes & NOTE_TAKEN == 0 => Ended::Left(end.fuel),
        _ => Ended::Bailout,
    };
    if end.notes & NOTE_EVALUATED != 0 {
        for (at, &id) in ids.iter().enumerate() {
            let value = region.global(at);
            if id >= first_arm {
                if value == val_initializing() {
                    call.unanswered.push(id - first_arm);
                }
                continue;
            }
            let known =
                matches!(&call.globals[id], GlobalState::Ready(known) if known.raw() == value);
            if known || value == val_uninit() {
                continue;
            }
            if value != val_initializing() {
                evaluated.push((id, FlatVal::from_raw(value)));
            }
            if !globals.contains(&at) && !needed.contains(&at) {
                needed.push(at);
            }
        }
    }
    Some(ended)
}

/// What a call made besides its result.
struct Made {
    evaluated: Vec<(usize, FlatVal)>,
    literals: Vec<FlatVal>,
    /// The list of the items it yielded.
    items: Option<FlatVal>,
}

/// Takes over what a call gave: the `roots`, which the caller owns then, and what it
/// `made`. The call can make objects if `makes`.
fn adopt(
    heap: &mut FlatHeap,
    makes: bool,
    roots: &mut Vec<FlatVal>,
    made: Made,
    call: &mut Call<'_>,
) -> Result<(), Error> {
    let count = roots.len();
    roots.extend(made.evaluated.iter().map(|&(_, value)| value));
    roots.extend(made.literals);
    roots.extend(made.items);
    if makes {
        heap.adopt_new_objects(roots, call.refs)?;
    } else {
        for root in &mut *roots {
            *root = heap.dup(*root)?;
        }
    }
    if made.items.is_some()
        && let Some(list) = roots.pop()
    {
        *call.items = take_items(heap, list)?;
    }
    for literal in roots.drain(count + made.evaluated.len()..) {
        heap.drop_val(literal)?;
    }
    for ((id, _), value) in made.evaluated.into_iter().zip(roots.drain(count..)) {
        if matches!(call.globals[id], GlobalState::Empty) {
            call.globals[id] = GlobalState::Ready(value);
        } else {
            heap.drop_val(value)?;
        }
    }
    Ok(())
}
