//! Compiles the regions and calls them.

use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use std::sync::{Arc, OnceLock};
use std::{fmt, iter};

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatHeap, FlatVal};
use flick_vm_core::record_shapes::RecordShapeConfig;

use super::super::layout::{BAILOUT_RAISE, val_initializing, val_uninit};
use super::module::encode;
use super::select::HeapPlan;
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
    /// The VM globals some region reads.
    globals: Vec<usize>,
    /// In the order of the plan.
    entries: Vec<Entry>,
}

#[derive(Clone)]
struct Entry {
    /// Whether a call can make objects.
    makes: bool,
    /// Whether a call can make a `Ref`.
    makes_refs: bool,
    /// The places in `HeapRegions::globals` of those the entry reads. A closure it
    /// applies can read more, which an instance adds once one did.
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
    /// Gets each `Ref` the call made that is still there.
    pub(crate) refs: &'a mut Vec<FlatVal>,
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
    /// The region gave up and changed nothing.
    Bailout,
    Trap,
}

/// An instance over one heap, which keeps it between calls.
struct Loaded {
    module: u64,
    instance: Box<dyn RegionInstance>,
    entries: Vec<Entry>,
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
        let emit_wasm = || {
            let image = encode(plan);
            debug_assert!(image.is_ok(), "{image:?}");
            let image = image?;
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
            entries,
        })
    }

    /// Runs `entry` on objects of `heap`.
    pub(crate) fn run(&self, entry: usize, heap: &mut FlatHeap, call: &mut Call<'_>) -> HeapRun {
        let Some(mut loaded) = self.loaded(heap) else {
            return HeapRun::Bailout;
        };
        let run = loaded.run(&self.globals, entry, heap, call);
        heap.put_native_instance(loaded);
        run
    }

    /// The instance over `heap`, made on the first call.
    fn loaded(&self, heap: &mut FlatHeap) -> Option<Box<Loaded>> {
        if let Some(loaded) = heap.take_native_instance()
            && let Ok(loaded) = loaded.downcast::<Loaded>()
            && loaded.module == self.id
            && loaded.instance.is_over(heap)
        {
            return Some(loaded);
        }
        Some(Box::new(Loaded {
            module: self.id,
            instance: self.module.instantiate(heap)?,
            entries: self.entries.clone(),
        }))
    }
}

impl Loaded {
    fn run(
        &mut self,
        ids: &[usize],
        entry: usize,
        heap: &mut FlatHeap,
        call: &mut Call<'_>,
    ) -> HeapRun {
        let Entry {
            makes,
            makes_refs,
            globals,
        } = &mut self.entries[entry];
        // that of a closure takes 16 bits
        let Ok(execution) = u16::try_from(call.execution) else {
            return HeapRun::Bailout;
        };
        let state = if *makes {
            // the code keeps the fields of a record in the order of the source
            if heap.record_shape_config() != RecordShapeConfig::Named {
                return HeapRun::Bailout;
            }
            let Some(state) = heap.begin_new_objects() else {
                return HeapRun::Bailout;
            };
            if *makes_refs {
                heap.limit_new_objects(MOST_BYTES_WITH_REFS);
            }
            heap.pause_loops_below(call.fuel - LOOP_FUEL.min(call.fuel / 2));
            state.cast_signed()
        } else {
            0
        };
        let start = RegionStart {
            execution: execution.into(),
            state,
            fuel: call.fuel,
            hook_flags: call.hook_flags,
            stack_budget: call.stack_budget,
        };
        let mut evaluated = Vec::new();
        let mut run = None;
        let entered = self.instance.enter(heap, &mut |region| {
            run = enter(region, entry, start, call, ids, globals, &mut evaluated);
        });
        if *makes && matches!(run, Some(Ended::Completed(..))) && heap.has_taken_cell() {
            run = Some(Ended::Bailout);
        }
        let Some(Ended::Completed(result, fuel, is_raised)) = run else {
            if *makes {
                heap.abandon_new_objects();
            }
            return if entered && run.is_none() {
                HeapRun::Trap
            } else {
                HeapRun::Bailout
            };
        };
        // the region borrowed its arguments, and the result can be in them
        adopt(heap, *makes, result, &evaluated, call).map_or(HeapRun::Trap, |result| {
            if is_raised {
                HeapRun::Raised(result, fuel)
            } else {
                HeapRun::Completed(result, fuel)
            }
        })
    }
}

enum Ended {
    /// The result, the fuel that is left and whether the result is an error.
    Completed(FlatVal, i64, bool),
    Bailout,
}

/// Calls `entry` of the region. `globals` are the places in `ids` of the VM globals
/// it reads, and `evaluated` gets those it computed itself. `None` on a trap.
fn enter(
    region: &mut dyn RegionExecution,
    entry: usize,
    start: RegionStart,
    call: &Call<'_>,
    ids: &[usize],
    globals: &mut Vec<usize>,
    evaluated: &mut Vec<(usize, FlatVal)>,
) -> Option<Ended> {
    if !region.reset(start) {
        return None;
    }
    for &at in &*globals {
        let value = match call.globals.get(ids[at]) {
            Some(GlobalState::Initializing) => val_initializing(),
            Some(GlobalState::Ready(value)) => value.raw(),
            _ => val_uninit(),
        };
        region.set_global(at, value);
    }
    let result = FlatVal::from_raw(region.call(entry, call.args)?);
    let end = region.end();
    let is_raised = end.bailout == BAILOUT_RAISE;
    if (end.bailout != 0 && !is_raised) || end.unwind_loop != -1 {
        return Some(Ended::Bailout);
    }
    if end.evaluated != 0 {
        for (at, &id) in ids.iter().enumerate() {
            let value = region.global(at);
            let known =
                matches!(&call.globals[id], GlobalState::Ready(known) if known.raw() == value);
            if known || [val_uninit(), val_initializing()].contains(&value) {
                continue;
            }
            evaluated.push((id, FlatVal::from_raw(value)));
            if !globals.contains(&at) {
                globals.push(at);
            }
        }
    }
    Some(Ended::Completed(result, end.fuel, is_raised))
}

/// Takes over what a call gave: its result, which the caller owns then, and the
/// globals it `evaluated`. The call can make objects if `makes`.
fn adopt(
    heap: &mut FlatHeap,
    makes: bool,
    result: FlatVal,
    evaluated: &[(usize, FlatVal)],
    call: &mut Call<'_>,
) -> Result<FlatVal, Error> {
    if evaluated.is_empty() {
        let mut roots = [result];
        adopt_roots(heap, makes, &mut roots, call.refs)?;
        return Ok(roots[0]);
    }
    let values = evaluated.iter().map(|&(_, value)| value);
    let mut roots: Vec<_> = iter::once(result).chain(values).collect();
    adopt_roots(heap, makes, &mut roots, call.refs)?;
    for (&(id, _), &value) in evaluated.iter().zip(&roots[1..]) {
        if matches!(call.globals[id], GlobalState::Empty) {
            call.globals[id] = GlobalState::Ready(value);
        } else {
            heap.drop_val(value)?;
        }
    }
    Ok(roots[0])
}

fn adopt_roots(
    heap: &mut FlatHeap,
    makes: bool,
    roots: &mut [FlatVal],
    refs: &mut Vec<FlatVal>,
) -> Result<(), Error> {
    if makes {
        return heap.adopt_new_objects(roots, refs);
    }
    for root in roots {
        *root = heap.dup(*root)?;
    }
    Ok(())
}
