//! Parallel assertion doctest batching and SHA-256 content-hash disk cache.

use std::collections::HashSet;
use std::fmt::Write as _;
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::UNIX_EPOCH;
use std::{env, fs, thread};

use flick_core::diagnostics::{Diagnostic, Severity};
use flick_core::markdown::{self, Block, Mode};
use flick_core::types::world_digest;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::super::Checked;
use super::arrows::{TransformedOverlay, has_assertion_comments, transform_doctest_assertions};
use super::{DocOrigin, check_block};
use crate::commands::run_flick::{self, PreparedTarget, RunStatus};

/// Maximum number of assertion-style doctest modules compiled and executed in
/// one batched `compile_overlay` + backend run.
const BATCH_SIZE: usize = 24;

#[derive(Default, Serialize, Deserialize)]
struct ExampleCacheFile {
    version: u32,
    stamp: String,
    verified: HashSet<String>,
}

const CACHE_VERSION: u32 = 1;

struct ExampleTask<'a> {
    origin: &'a DocOrigin,
    block: Block,
    hash: String,
    overlay: Option<TransformedOverlay>,
}

/// Checks every ```` ```flick ```` block across `origins`, batching and
/// running assertion doctests in parallel, optionally skipping unchanged blocks
/// recorded in `cache_path`, and falling back to isolated single-block checking
/// on any batch failure so every diagnostic remaps to the exact `.fl` `///` span.
pub(in crate::commands::inspect) fn check_doc_origins(
    checked: &mut Checked,
    prepared: &PreparedTarget,
    origins: &[DocOrigin],
    cache_path: Option<&Path>,
) -> Vec<Diagnostic> {
    let stamp = compute_cache_stamp(prepared);
    let mut cache = cache_path
        .and_then(|p| load_cache(p, &stamp))
        .unwrap_or_else(|| ExampleCacheFile {
            version: CACHE_VERSION,
            stamp: stamp.clone(),
            verified: HashSet::new(),
        });

    let mut tasks = Vec::new();
    for origin in origins {
        for block in markdown::blocks(&origin.comment.text) {
            let hash = hash_example(origin, &block);
            if cache.verified.contains(&hash) {
                continue;
            }
            let overlay = if block.mode == Mode::Check && has_assertion_comments(&block.text) {
                Some(transform_doctest_assertions(&block.text))
            } else {
                None
            };
            tasks.push(ExampleTask {
                origin,
                block,
                hash,
                overlay,
            });
        }
    }

    if tasks.is_empty() {
        return Vec::new();
    }

    // Partition into batchable synthesized `// =>` assertion tasks vs general tasks.
    let mut batchable: Vec<usize> = Vec::new();
    let mut individual: Vec<usize> = Vec::new();
    for (idx, task) in tasks.iter().enumerate() {
        if task
            .overlay
            .as_ref()
            .is_some_and(|o| o.synthesized_assertions)
        {
            batchable.push(idx);
        } else {
            individual.push(idx);
        }
    }

    let mut failed_indices: Vec<usize> = Vec::new();

    // Execute assertion batches in parallel across CPU workers.
    let batches: Vec<&[usize]> = batchable.chunks(BATCH_SIZE).collect();
    if !batches.is_empty() {
        let batch_failed = run_assertion_batches(checked, prepared, &tasks, &batches);
        failed_indices.extend(batch_failed);
    }

    // If any batched example failed, run each example in that failing batch
    // individually to produce the exact remapped `.fl` diagnostic and abort.
    if !failed_indices.is_empty() {
        for idx in failed_indices {
            let task = &tasks[idx];
            let diags = check_block(checked, prepared, task.origin, &task.block);
            if diags.iter().any(|d| d.severity == Severity::Error) {
                return diags;
            }
        }
    }

    // Run non-batched examples (compile-only, `fail`, `ignore`, custom `module`,
    // explicit `main` blocks).
    for idx in individual {
        let task = &tasks[idx];
        let diags = check_block(checked, prepared, task.origin, &task.block);
        if diags.iter().any(|d| d.severity == Severity::Error) {
            return diags;
        }
        cache.verified.insert(task.hash.clone());
    }

    for idx in batchable {
        cache.verified.insert(tasks[idx].hash.clone());
    }

    if let Some(path) = cache_path {
        save_cache(path, &cache);
    }

    Vec::new()
}

fn run_assertion_batches(
    checked: &Checked,
    prepared: &PreparedTarget,
    tasks: &[ExampleTask<'_>],
    batches: &[&[usize]],
) -> Vec<usize> {
    let workers = thread::available_parallelism()
        .map_or(4, usize::from)
        .min(batches.len())
        .max(1);
    let next = AtomicUsize::new(0);
    let any_failed = AtomicBool::new(false);
    let failed_batch = Mutex::new(Vec::<usize>::new());

    thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    if any_failed.load(Ordering::Relaxed) {
                        break;
                    }
                    let batch_idx = next.fetch_add(1, Ordering::Relaxed);
                    if batch_idx >= batches.len() {
                        break;
                    }
                    let batch = batches[batch_idx];
                    if !execute_assertion_batch(checked, prepared, tasks, batch_idx, batch) {
                        any_failed.store(true, Ordering::Relaxed);
                        let mut guard = failed_batch
                            .lock()
                            .expect("doctest batch failure mutex poisoned");
                        if guard.is_empty() {
                            guard.extend_from_slice(batch);
                        }
                        break;
                    }
                }
            });
        }
    });

    failed_batch
        .into_inner()
        .expect("doctest batch failure mutex poisoned")
}

fn execute_assertion_batch(
    checked: &Checked,
    prepared: &PreparedTarget,
    tasks: &[ExampleTask<'_>],
    batch_idx: usize,
    batch: &[usize],
) -> bool {
    let driver_name = format!("DocBatch{batch_idx}");
    let mut overlays: Vec<(String, String)> = Vec::with_capacity(batch.len() + 1);
    let mut driver = format!("module {driver_name} exposing (main)\n");

    for (pos, &task_idx) in batch.iter().enumerate() {
        let mod_name = format!("DocEx{batch_idx}_{pos}");
        let overlay = tasks[task_idx]
            .overlay
            .as_ref()
            .expect("batchable task has synthesized overlay");
        let source = format!("module {mod_name} exposing (main)\n{}", overlay.source);
        overlays.push((mod_name.clone(), source));
        let _ = writeln!(driver, "import {mod_name}");
    }

    driver.push_str("\nmain : Unit -> Unit\nlet main () =\n");
    for pos in 0..batch.len() {
        let _ = writeln!(driver, "  DocEx{batch_idx}_{pos}.main ()");
    }
    driver.push_str("  ()\n");
    overlays.push((driver_name.clone(), driver));

    let (mut compile_sources, diagnostics, compilation, _) = run_flick::compile_overlay(
        &checked.host,
        checked.project.as_ref(),
        prepared.stages_by_class,
        &driver_name,
        &overlays,
    );
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return false;
    }

    match run_flick::run_compiled(
        &checked.host,
        checked.project.as_ref(),
        prepared,
        &compilation,
        &mut compile_sources,
        &driver_name,
        &[],
        #[cfg(feature = "wasm-backends")]
        None,
    ) {
        Ok(output) => matches!(output.status, RunStatus::Success),
        Err(_) => false,
    }
}

fn compute_cache_stamp(prepared: &PreparedTarget) -> String {
    let mut hasher = Sha256::new();
    hasher.update(format!("v{CACHE_VERSION}\0"));
    hasher.update(prepared.choice.short().as_bytes());
    hasher.update([0]);
    hasher.update(if prepared.stages_by_class { b"1" } else { b"0" });
    hasher.update([0]);
    hasher.update(world_digest().unwrap_or(0).to_le_bytes());
    if let Ok(exe) = env::current_exe()
        && let Ok(meta) = fs::metadata(&exe)
    {
        hasher.update(meta.len().to_le_bytes());
        if let Ok(mtime) = meta.modified()
            && let Ok(dur) = mtime.duration_since(UNIX_EPOCH)
        {
            hasher.update(dur.as_nanos().to_le_bytes());
        }
    }
    format!("{:x}", hasher.finalize())
}

fn hash_example(origin: &DocOrigin, block: &Block) -> String {
    let mut hasher = Sha256::new();
    hasher.update(origin.owner.as_bytes());
    hasher.update([0]);
    hasher.update(format!("{:?}", block.mode).as_bytes());
    hasher.update([0]);
    for code in &block.codes {
        hasher.update(code.as_bytes());
        hasher.update([0]);
    }
    hasher.update(block.text.as_bytes());
    format!("{:x}", hasher.finalize())
}

fn load_cache(path: &Path, expected_stamp: &str) -> Option<ExampleCacheFile> {
    let text = fs::read_to_string(path).ok()?;
    let cache: ExampleCacheFile = serde_json::from_str(&text).ok()?;
    if cache.version == CACHE_VERSION && cache.stamp == expected_stamp {
        Some(cache)
    } else {
        None
    }
}

fn save_cache(path: &Path, cache: &ExampleCacheFile) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    if let Ok(json) = serde_json::to_string(cache) {
        let tmp = path.with_extension("tmp");
        if fs::write(&tmp, json).is_ok() {
            let _ = fs::rename(&tmp, path);
        }
    }
}
