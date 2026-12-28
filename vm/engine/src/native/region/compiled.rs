//! The native code of a program, and when it is made.
//!
//! A run without limits starts in the interpreter, which counts the calls. After
//! enough of them another thread compiles the program, and the run enters the code
//! once it is ready. A program that ends before never pays for the compiler.

use std::fmt;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, OnceLock};
#[cfg(not(target_arch = "wasm32"))]
use std::thread;

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use flick_vm_heap::native::release_free_memory;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use wasmparser::Validator;

use super::RegionEntryMeta;
use super::heap::loop_entries::LoopEntries;
use super::heap::run::HeapRegions;
use super::heap::select::HeapPlan;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::hot::HotSet;
use crate::native::backend::{RegionBackend, active_region_backend};
use crate::opcode::Prepared as EnginePrepared;

/// The interpreted calls, and turns of loops with calls, for each instruction of a
/// program before it is compiled. A large one takes longer to compile, so it has to
/// run for longer first.
const CALLS_PER_INSTRUCTION: usize = 4;

fn calls_until_hot(program: &EnginePrepared) -> u32 {
    let functions = program.functions.iter();
    let instructions: usize = functions.map(|function| function.instructions.len()).sum();
    u32::try_from(instructions * CALLS_PER_INSTRUCTION).unwrap_or(u32::MAX)
}

/// The regions of a program.
pub(crate) struct Compiled {
    entries: Vec<RegionEntryMeta>,
    /// The place in `entries` of each function of the program and each loop.
    entry_by_code: Vec<Option<u32>>,
    loops: LoopEntries,
    regions: HeapRegions,
}

impl Compiled {
    /// `None` when `plan` has nothing worth an entry.
    fn new(plan: &HeapPlan, backend: &dyn RegionBackend) -> Result<Option<Self>, String> {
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
            regions: HeapRegions::compile(backend, plan)?,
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
#[derive(Default)]
pub struct CompiledRegionModule(Arc<Shared>);

#[derive(Default)]
struct Shared {
    /// `None` when there is nothing to enter, or the backend failed. The program
    /// stays interpreted then.
    compiled: OnceLock<Option<Compiled>>,
    /// What to compile once it is hot; `None` when that was done before the run.
    source: Option<Source>,
}

struct Source {
    program: Arc<EnginePrepared>,
    backend: Arc<dyn RegionBackend>,
    /// The interpreted calls so far, up to `hot`.
    calls: AtomicU32,
    hot: u32,
}

impl fmt::Debug for CompiledRegionModule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompiledRegionModule")
            .field("compiled", &self.compiled_count())
            .finish_non_exhaustive()
    }
}

impl CompiledRegionModule {
    /// Compiles the program once a run of it is hot.
    #[must_use]
    pub fn compile_when_hot(program: &Arc<EnginePrepared>) -> Self {
        active_region_backend()
            .map_or_else(Self::default, |backend| Self::with_source(program, backend))
    }

    fn with_source(program: &Arc<EnginePrepared>, backend: Arc<dyn RegionBackend>) -> Self {
        Self(Arc::new(Shared {
            source: Some(Source {
                program: Arc::clone(program),
                backend,
                calls: AtomicU32::new(0),
                hot: calls_until_hot(program),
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
        // a page would wait for the code before it starts
        if backend.prefers_lazy_instantiation() {
            return Ok(Self::with_source(program, backend));
        }
        Self::compile(&HeapPlan::plain(program), backend.as_ref())
    }

    /// Like [`Self::compile_all`], taking in the functions of `hot`.
    ///
    /// # Errors
    /// Returns what the backend said.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub fn compile_with_hot(program: &Arc<EnginePrepared>, hot: &HotSet) -> Result<Self, String> {
        active_region_backend().map_or_else(
            || Ok(Self::default()),
            |backend| Self::compile(&HeapPlan::analyze(program, hot), backend.as_ref()),
        )
    }

    fn compile(plan: &HeapPlan, backend: &dyn RegionBackend) -> Result<Self, String> {
        Ok(Self(Arc::new(Shared {
            compiled: OnceLock::from(Compiled::new(plan, backend)?),
            source: None,
        })))
    }

    pub(crate) fn compiled(&self) -> Option<&Compiled> {
        self.0.compiled.get()?.as_ref()
    }

    /// The entries of the native code there is so far.
    #[must_use]
    pub fn compiled_count(&self) -> usize {
        self.compiled().map_or(0, |compiled| compiled.entries.len())
    }

    /// Whether there is an entry for `code` so far.
    #[must_use]
    pub fn has_entry(&self, code: usize) -> bool {
        self.compiled()
            .is_some_and(|code_of| code_of.has_entry(code))
    }

    /// Whether the program was hot and its code is not ready.
    #[must_use]
    pub fn is_compiling(&self) -> bool {
        (self.0.source.as_ref())
            .is_some_and(|source| source.calls.load(Ordering::Relaxed) == source.hot)
            && self.0.compiled.get().is_none()
    }

    /// Counts a call that the interpreter runs, or a turn of a loop with a call.
    #[inline]
    pub(crate) fn count_call(&self) {
        if let Some(source) = &self.0.source {
            // losing a call of another thread does no harm
            let calls = source.calls.load(Ordering::Relaxed);
            if calls < source.hot {
                source.calls.store(calls + 1, Ordering::Relaxed);
                if calls + 1 == source.hot {
                    self.compile_hot(source);
                }
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn compile_hot(&self, source: &Source) {
        if source.backend.prefers_lazy_instantiation() {
            self.0.compile();
        } else {
            // a browser has no threads
            #[cfg(not(target_arch = "wasm32"))]
            {
                let shared = Arc::clone(&self.0);
                // without a thread the program stays interpreted
                let _ = thread::Builder::new()
                    .name("flick-region-compile".to_owned())
                    .spawn(move || {
                        shared.compile();
                        #[cfg(feature = "native-regions")]
                        release_free_memory();
                    });
            }
        }
    }

    /// Compiles the program unless that was done.
    pub(crate) fn compile_now(&self) {
        self.0.compile();
    }

    /// The module of the regions.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    #[must_use]
    pub fn wasm_bytes(&self) -> &[u8] {
        self.compiled()
            .map_or(&[], |compiled| compiled.regions.wasm.as_slice())
    }

    /// Checks the module of the regions.
    ///
    /// # Errors
    /// Returns what is wrong with it.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub fn validate_standalone_wasm(&self) -> Result<(), String> {
        if self.wasm_bytes().is_empty() {
            return Ok(());
        }
        Validator::new()
            .validate_all(self.wasm_bytes())
            .map(|_| ())
            .map_err(|err| err.to_string())
    }
}

impl Shared {
    fn compile(&self) {
        if let Some(Source {
            program, backend, ..
        }) = &self.source
        {
            self.compiled.get_or_init(|| {
                Compiled::new(&HeapPlan::plain(program), backend.as_ref())
                    .ok()
                    .flatten()
            });
        }
    }
}

#[cfg(all(test, feature = "native-regions", not(target_arch = "wasm32")))]
mod tests;
