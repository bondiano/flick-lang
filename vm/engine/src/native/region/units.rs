//! Which functions of a program are native, and when they get so.
//!
//! The Engine counts the calls it interprets. A function with enough of them is
//! compiled, together with what it calls and what else has run a few times. That
//! makes a unit. A call from there to any other function leaves the native code, and
//! the interpreter goes on.
//!
//! Entering a function costs as much as some interpreted instructions, so a small
//! one stays in the interpreter when that calls it. It goes on being counted, and
//! then what calls it gets compiled. That way native code grows until it has the
//! loops around what is hot.
//!
//! A later unit has the functions of the one before and takes its place.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::{fmt, mem, thread};

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use wasmparser::Validator;

use super::RegionEntryMeta;
use super::heap::loop_entries::LoopEntries;
use super::heap::numbering::Numbering;
use super::heap::run::HeapRegions;
use super::heap::select::HeapPlan;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::hot::HotSet;
use crate::native::backend::{RegionBackend, active_region_backend};
use crate::opcode::{Instr, Prepared as EnginePrepared};

/// The interpreted calls, or turns of a loop, that make a function hot at first.
/// Each unit waits twice as long as the one before, up to [`MOST_CALLS`].
const HOT: u32 = 256;

const MOST_CALLS: u32 = 2048;

/// The calls that bring a function into the unit of another one that is hot. Fewer
/// units compile then, and what is around the hot function is native sooner.
const WARM: u32 = 16;

/// The instructions of a function that costs little to compile.
const SMALL: usize = 16;

/// How far up the stack a caller to compile is looked for.
const MOST_CALLERS: usize = 256;

/// Functions that were compiled together.
pub(crate) struct Unit {
    entries: Vec<RegionEntryMeta>,
    /// The place in `entries` of each function of the program and each loop.
    entry_by_code: Vec<Option<u32>>,
    loops: LoopEntries,
    regions: HeapRegions,
}

impl Unit {
    /// `None` when `plan` has nothing worth an entry.
    fn compile(
        plan: &HeapPlan,
        backend: &dyn RegionBackend,
        numbering: &Mutex<Numbering>,
    ) -> Result<Option<Self>, String> {
        if plan.regions.entries.is_empty() {
            return Ok(None);
        }
        let mut entry_by_code = vec![None; plan.functions()];
        for (at, entry) in (0..).zip(&plan.regions.entries) {
            entry_by_code[entry.code] = Some(at);
        }
        Ok(Some(Self {
            entries: plan.regions.entries.clone(),
            entry_by_code,
            loops: plan.loops.clone(),
            regions: HeapRegions::compile(backend, plan, numbering)?,
        }))
    }

    pub(crate) fn has_entry(&self, code: usize) -> bool {
        self.entry_by_code.get(code).is_some_and(Option::is_some)
    }

    /// The place of the entry for `code` in the compiled regions, and what is
    /// known of it.
    pub(crate) fn entry_for(&self, code: usize) -> Option<(usize, &RegionEntryMeta)> {
        let at = self.entry_by_code.get(code).copied()?? as usize;
        Some((at, &self.entries[at]))
    }

    /// The entry that runs the loop `id`, whose turns call `code`, and whether it
    /// yields.
    pub(crate) fn loop_entry(&self, code: usize, id: usize) -> Option<(usize, bool)> {
        let entry = *self.loops.get(&(code, id))?;
        let (_, meta) = self.entry_for(entry)?;
        Some((entry, meta.yields))
    }

    pub(crate) const fn regions(&self) -> &HeapRegions {
        &self.regions
    }
}

/// The native code of one program. All that run the program share it.
#[derive(Clone, Default)]
pub struct CompiledRegionModule(Arc<Shared>);

#[derive(Default)]
struct Shared {
    newest: Mutex<Option<Arc<Unit>>>,
    /// Changes with `newest`.
    version: AtomicU32,
    /// Compiles what gets hot; `None` when everything was compiled at once.
    growth: Option<Growth>,
}

struct Growth {
    program: Arc<EnginePrepared>,
    backend: Arc<dyn RegionBackend>,
    /// The interpreted calls of each function.
    calls: Box<[AtomicU32]>,
    /// The functions of the newest unit, or of the one that is being compiled.
    wanted: Mutex<BTreeSet<usize>>,
    /// Those that native code called since and does not have.
    missing: Mutex<BTreeSet<usize>>,
    numbering: Mutex<Numbering>,
    /// The calls that lead to the next unit.
    limit: AtomicU32,
    is_compiling: AtomicBool,
    /// Whether another thread compiles.
    in_background: bool,
}

impl fmt::Debug for CompiledRegionModule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompiledRegionModule")
            .field("compiled", &self.compiled_count())
            .finish_non_exhaustive()
    }
}

impl CompiledRegionModule {
    /// Compiles what gets hot while the program runs, on another thread if
    /// the backend can.
    #[must_use]
    pub fn compile_when_hot(program: &Arc<EnginePrepared>) -> Self {
        active_region_backend()
            .map_or_else(Self::default, |backend| Self::growing(program, backend))
    }

    fn growing(program: &Arc<EnginePrepared>, backend: Arc<dyn RegionBackend>) -> Self {
        let in_background = !backend.prefers_lazy_instantiation();
        Self(Arc::new(Shared {
            growth: Some(Growth {
                program: Arc::clone(program),
                backend,
                calls: program
                    .functions
                    .iter()
                    .map(|_| AtomicU32::new(0))
                    .collect(),
                wanted: Mutex::default(),
                missing: Mutex::default(),
                numbering: Mutex::default(),
                limit: AtomicU32::new(HOT),
                is_compiling: AtomicBool::new(false),
                in_background,
            }),
            ..Shared::default()
        }))
    }

    /// Compiles every function that native code covers, before the program runs.
    ///
    /// # Errors
    /// Returns what the backend said.
    pub fn compile_all(program: &Arc<EnginePrepared>) -> Result<Self, String> {
        active_region_backend().map_or_else(
            || Ok(Self::default()),
            |backend| Self::compile_all_with_backend(program, backend),
        )
    }

    /// Like [`Self::compile_all`] with an explicit [`RegionBackend`].
    ///
    /// # Errors
    /// Returns what the backend said.
    pub fn compile_all_with_backend(
        program: &Arc<EnginePrepared>,
        backend: Arc<dyn RegionBackend>,
    ) -> Result<Self, String> {
        // a browser waits for the code, so it only gets what is hot
        if backend.prefers_lazy_instantiation() {
            return Ok(Self::growing(program, backend));
        }
        Self::whole(&HeapPlan::plain(program), backend.as_ref())
    }

    /// Like [`Self::compile_all`], taking in the functions of `hot`.
    ///
    /// # Errors
    /// Returns what the backend said.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub fn compile_with_hot(program: &Arc<EnginePrepared>, hot: &HotSet) -> Result<Self, String> {
        active_region_backend().map_or_else(
            || Ok(Self::default()),
            |backend| Self::whole(&HeapPlan::analyze(program, None, hot), backend.as_ref()),
        )
    }

    fn whole(plan: &HeapPlan, backend: &dyn RegionBackend) -> Result<Self, String> {
        let module = Self::default();
        if let Some(unit) = Unit::compile(plan, backend, &Mutex::default())? {
            module.0.publish(unit);
        }
        Ok(module)
    }

    /// The entries of the newest unit.
    #[must_use]
    pub fn compiled_count(&self) -> usize {
        self.newest().map_or(0, |unit| unit.entries.len())
    }

    /// Whether the newest unit has an entry for `code`.
    #[must_use]
    pub fn has_entry(&self, code: usize) -> bool {
        self.newest().is_some_and(|unit| unit.has_entry(code))
    }

    /// Whether another thread compiles a unit.
    #[must_use]
    pub fn is_compiling(&self) -> bool {
        (self.0.growth.as_ref()).is_some_and(|growth| growth.is_compiling.load(Ordering::Acquire))
    }

    pub(crate) fn version(&self) -> u32 {
        self.0.version.load(Ordering::Acquire)
    }

    pub(crate) fn newest(&self) -> Option<Arc<Unit>> {
        lock(&self.0.newest).clone()
    }

    /// Whether there can be a unit after the first one.
    pub(crate) fn is_growing(&self) -> bool {
        !cfg!(target_arch = "wasm32") && self.0.growth.is_some()
    }

    /// Counts an interpreted call of `code`, or a turn of a loop that calls it, and
    /// says whether that is enough for [`Self::compile_next`].
    #[inline]
    pub(crate) fn count_call(&self, code: usize) -> bool {
        let Some(growth) = &self.0.growth else {
            return false;
        };
        // the function of a loop has no count, what its turns call has one
        let Some(count) = growth.calls.get(code) else {
            return false;
        };
        // losing a call of another thread does no harm
        let calls = count.load(Ordering::Relaxed).saturating_add(1);
        count.store(calls, Ordering::Relaxed);
        calls > growth.limit.load(Ordering::Relaxed)
    }

    /// Takes note that native code ended at a call of `code`, and says whether the next
    /// unit can have that.
    pub(crate) fn miss(&self, code: usize) -> bool {
        let Some(growth) = &self.0.growth else {
            return false;
        };
        // the functions of loops come after those of the program
        let is_known = code >= growth.calls.len() || lock(&growth.wanted).contains(&code);
        if !is_known {
            lock(&growth.missing).insert(code);
        }
        !is_known
    }

    /// Compiles everything now, unless something is compiled.
    pub(crate) fn compile_now(&self) {
        if let Some(growth) = &self.0.growth
            && self.newest().is_none()
        {
            self.0.compile_unit(growth, None);
            growth.stop();
        }
    }

    /// Compiles a unit with `code`, which was called by the first of `callers`, that
    /// one by the second and so on.
    #[cold]
    #[inline(never)]
    pub(crate) fn compile_next(&self, code: usize, callers: &mut dyn Iterator<Item = usize>) {
        let Some(growth) = &self.0.growth else {
            return;
        };
        // a page stands still while this compiles, and the browser optimizes every
        // module from the start, so it gets one with everything
        if cfg!(target_arch = "wasm32") {
            return self.compile_now();
        }
        if growth.is_compiling.load(Ordering::Relaxed) {
            return;
        }
        let mut wanted = lock(&growth.wanted);
        let mut hot = code;
        if wanted.contains(&code) {
            growth.calls[code].store(0, Ordering::Relaxed);
            // the machine cannot enter it, or that is not worth it, so what calls it
            // has to be native
            let mut callers = callers.take(MOST_CALLERS);
            let Some(caller) = callers.find(|caller| !wanted.contains(caller)) else {
                return;
            };
            hot = caller;
        }
        if growth.is_compiling.swap(true, Ordering::AcqRel) {
            return;
        }
        wanted.insert(hot);
        wanted.extend(mem::take(&mut *lock(&growth.missing)));
        for (warm, calls) in growth.calls.iter().enumerate() {
            if calls.load(Ordering::Relaxed) >= WARM {
                wanted.insert(warm);
            }
        }
        growth.add_called(&mut wanted);
        let limit = growth.limit.load(Ordering::Relaxed);
        growth
            .limit
            .store((limit * 2).min(MOST_CALLS), Ordering::Relaxed);
        let functions = wanted.clone();
        drop(wanted);
        if !growth.in_background {
            self.0.compile_unit(growth, Some(&functions));
            return;
        }
        let shared = Arc::clone(&self.0);
        let compile = move || {
            if let Some(growth) = &shared.growth {
                shared.compile_unit(growth, Some(&functions));
            }
        };
        let thread = thread::Builder::new().name("flick-region-compile".to_owned());
        if thread.spawn(compile).is_err() {
            growth.stop();
        }
    }

    /// The module of the newest unit.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    #[must_use]
    pub fn wasm_bytes(&self) -> Arc<Vec<u8>> {
        self.newest()
            .map_or_else(Arc::default, |unit| Arc::clone(&unit.regions.wasm))
    }

    /// Checks the module of the newest unit.
    ///
    /// # Errors
    /// Returns what is wrong with it.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub fn validate_standalone_wasm(&self) -> Result<(), String> {
        let wasm = self.wasm_bytes();
        if wasm.is_empty() {
            return Ok(());
        }
        Validator::new()
            .validate_all(&wasm)
            .map(|_| ())
            .map_err(|err| err.to_string())
    }
}

impl Shared {
    fn publish(&self, unit: Unit) {
        *lock(&self.newest) = Some(Arc::new(unit));
        self.version.fetch_add(1, Ordering::Release);
    }

    /// Compiles a unit for `wanted`. When that fails, the program goes on with
    /// what it has.
    fn compile_unit(&self, growth: &Growth, wanted: Option<&BTreeSet<usize>>) {
        let plan = HeapPlan::of(&growth.program, wanted);
        match Unit::compile(&plan, growth.backend.as_ref(), &growth.numbering) {
            Ok(Some(unit)) => self.publish(unit),
            Ok(None) => {}
            Err(_) => return growth.stop(),
        }
        growth.is_compiling.store(false, Ordering::Release);
    }
}

fn lock<T>(shared: &Mutex<T>) -> MutexGuard<'_, T> {
    shared.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Growth {
    fn has_run(&self, code: usize) -> bool {
        self.calls[code].load(Ordering::Relaxed) > 0
    }

    /// Whether to compile `code` with what calls it. The interpreter has a small
    /// function in place of many calls and does not count those.
    fn is_part(&self, code: usize) -> bool {
        self.has_run(code) || self.program.functions[code].instructions.len() <= SMALL
    }

    /// Adds what the functions `wanted` can call, but for larger ones that never ran.
    fn add_called(&self, wanted: &mut BTreeSet<usize>) {
        let mut work: Vec<_> = wanted.iter().copied().collect();
        while let Some(code) = work.pop() {
            for instr in &self.program.functions[code].instructions {
                instr.for_each_code_ref(|called| {
                    if self.is_part(called) && wanted.insert(called) {
                        work.push(called);
                    }
                });
                // the interpreter has some values without their globals
                if let Instr::Global { global, .. } = instr
                    && !self.has_run(self.program.globals[*global])
                {
                    wanted.insert(self.program.globals[*global]);
                }
            }
        }
    }

    /// Compiles nothing more.
    fn stop(&self) {
        self.limit.store(u32::MAX, Ordering::Relaxed);
        self.is_compiling.store(false, Ordering::Release);
    }
}

#[cfg(all(test, feature = "native-regions", not(target_arch = "wasm32")))]
mod tests;
