//! The lowered built-in modules, which a build reads from a file that a run
//! before it wrote. After an edit of some of them, the file is made from the
//! one of before: only the modules whose check read something else are lowered.

use std::path::Path;
use std::thread;
use std::time::Instant;

use flick_core::build::{self, BuiltinModules, LoweredBuiltin};
use flick_core::parallel::reserve_heap;
use flick_core::types;
use flick_core::world::{PerWorld, current_world, enter_world};
use tracing::debug;

use super::bundle_index::IndexedBundleReader;
use super::bundle_write::{Encoded, assemble, each_place, encode_indexed, places};
use super::{
    INDEXED_MODULES, SEED, earlier, implicit_hash, location, preflight_beside, save_preflight,
    seed_name,
};
use crate::{fetch, saved, timings};

/// What `make` gives for each of `parts`, each made on its own thread.
pub(super) fn on_threads<T: Send>(
    parts: usize,
    make: impl Fn(usize) -> Option<T> + Sync,
) -> Option<Vec<T>> {
    let (make, world) = (&make, current_world());
    thread::scope(|scope| {
        let handles: Vec<_> = (0..parts)
            .map(|part| {
                thread::Builder::new()
                    .spawn_scoped(scope, move || {
                        enter_world(world);
                        reserve_heap();
                        make(part)
                    })
                    .map_err(|_| part)
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| match handle {
                Ok(thread) => thread.join().ok()?,
                // a thread the system refuses is work this one does
                Err(part) => make(part),
            })
            .collect()
    })
}

fn open_stored_index(stages_by_class: bool) -> Option<IndexedBundleReader> {
    let std_hash = Some(implicit_hash());
    let from_cache = || {
        let (dir, _, name) = location(stages_by_class)?;
        let path = dir.join(name).with_extension(INDEXED_MODULES);
        let action = path.file_name()?.to_string_lossy().into_owned();
        IndexedBundleReader::open(&path, &action, std_hash, stages_by_class)
    };
    from_cache().or_else(|| {
        let name = seed_name(stages_by_class)?.with_extension(INDEXED_MODULES);
        let action = name.file_name()?.to_string_lossy().into_owned();
        fetch::seed::dirs().iter().find_map(|dir| {
            IndexedBundleReader::open(
                &dir.join(SEED).join(&name),
                &action,
                std_hash,
                stages_by_class,
            )
        })
    })
}

fn cached_reader(stages_by_class: bool) -> Option<&'static IndexedBundleReader> {
    static INDEX_READERS: [PerWorld<IndexedBundleReader>; 2] = [PerWorld::new(), PerWorld::new()];
    let slot = &INDEX_READERS[usize::from(stages_by_class)];
    if slot.get().is_none() {
        // one that is not there may be written later in this run
        let started = Instant::now();
        let reader = open_stored_index(stages_by_class)?;
        timings::phase("built-in IR index header read", started.elapsed());
        let _ = slot.set(reader);
    }
    slot.get()
}

/// Lowers the built-in modules that this world does not find lowered, and
/// saves them; or says what the first one that does not check says.
pub(super) fn lower(stages_by_class: bool) -> Result<(), String> {
    again(stages_by_class).unwrap_or_else(|| build::try_builtin_bundle(stages_by_class))
}

/// [`lower`] from what an earlier run lowered of another `std`; `None` when
/// that has nothing to take or does not read.
pub(super) fn again(stages_by_class: bool) -> Option<Result<(), String>> {
    if cached_reader(stages_by_class).is_some() {
        return Some(Ok(()));
    }
    let started = Instant::now();
    let reads = types::builtin_reads(stages_by_class)?;
    let kept_at = earlier(stages_by_class, INDEXED_MODULES)?;
    let action = kept_at.file_name()?.to_string_lossy();
    let kept = IndexedBundleReader::open(&kept_at, &action, None, stages_by_class)?;
    let same = |i: &usize| kept.reads().get(*i) == Some(&reads[*i]);
    let (taken, stale): (Vec<usize>, Vec<usize>) = (0..reads.len()).partition(same);
    if taken.is_empty() {
        return None;
    }
    let lowered = match build::lower_builtins_at(stages_by_class, &stale) {
        Ok(lowered) => lowered,
        Err(problem) => return Some(Err(problem)),
    };
    let places = places();
    let modules = each_place(reads.len(), |i| match stale.binary_search(&i) {
        Ok(n) => Encoded::of_lowered(i, &lowered[n], &places),
        Err(_) => kept.encoded(i),
    })?;
    let (dir, _, name) = location(stages_by_class)?;
    let path = dir.join(name).with_extension(INDEXED_MODULES);
    let action = path.file_name()?.to_string_lossy();
    let bytes = assemble(modules, reads, stages_by_class, &action)?;
    saved::write(&path, &bytes).ok()?;
    if let Some(before) = preflight_beside(&kept_at) {
        let names = types::builtin_sources().iter().map(|(name, _)| *name);
        let lowered = lowered.iter().map(|lowered| &lowered.module);
        save_preflight(stages_by_class, &before.with(names, lowered));
    }
    timings::phase("built-in modules lowered again", started.elapsed());
    debug!(
        counter = "built-in modules lowered",
        count = stale.len() as u64
    );
    Some(Ok(()))
}

#[cfg(feature = "wasm-backends")]
pub(super) fn warm_index(stages_by_class: bool) {
    let _ = cached_reader(stages_by_class);
}

pub(super) fn load_one_module(stages_by_class: bool, idx: usize) -> Option<LoweredBuiltin> {
    cached_reader(stages_by_class)?.load_module(idx)
}

pub(super) fn load_edges(stages_by_class: bool) -> Option<Vec<Vec<usize>>> {
    cached_reader(stages_by_class).map(IndexedBundleReader::edges)
}

pub(super) fn load_all_indexed(stages_by_class: bool) -> Option<BuiltinModules> {
    let started = Instant::now();
    let bundle = cached_reader(stages_by_class)?.load_all()?;
    timings::phase(
        "built-in modules read from indexed cache",
        started.elapsed(),
    );
    Some(bundle)
}

pub(super) fn save_indexed_bundle(stages_by_class: bool, bundle: &BuiltinModules) {
    let Some((dir, _, name)) = location(stages_by_class) else {
        return;
    };
    let path = dir.join(name).with_extension(INDEXED_MODULES);
    let Some(action) = path.file_name().map(|n| n.to_string_lossy().into_owned()) else {
        return;
    };
    if let Some(bytes) = encode_indexed(bundle, stages_by_class, &action) {
        let _ = saved::write(&path, &bytes);
    }
}

pub(super) fn write_indexed_seed(
    dir: &Path,
    stages_by_class: bool,
    bundle: &BuiltinModules,
) -> Result<(), String> {
    let name = seed_name(stages_by_class)
        .ok_or("cannot read the executable of flick")?
        .with_extension(INDEXED_MODULES);
    let action = name.to_string_lossy().into_owned();
    let bytes = encode_indexed(bundle, stages_by_class, &action)
        .ok_or_else(|| format!("cannot encode indexed bundle `{action}`"))?;
    let path = dir.join(&name);
    saved::write(&path, &bytes).map_err(|e| format!("cannot write `{}`: {e}", path.display()))
}
