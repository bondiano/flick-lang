//! Batch backend output inspection over standalone overlaid modules.
//!
//! Reads a JSON array of `{ "id": "...", "source": "..." }` snippets from
//! standard input, loads each requested `--target` backend once, compiles the
//! snippets in isolation against the standard library, and writes a JSON array
//! of `{ "id": "...", "outputs": { "<target>": "<code>" } }` to standard
//! output. Snippets that fail to check or emit on a target omit that target
//! from `outputs`.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Read as _};
use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::{env, fs, process, thread};

use flick_backend::{ArtifactKind, Verb};
use flick_core::build::Extras;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::{self, PackageCache, TargetOverride};
use flick_core::source::SourceMap;
use serde::{Deserialize, Serialize};

use super::super::build::{BuildPlan, Purpose, artifacts, target_override};
use super::super::run_flick::OverlayHost;
use super::failure;
use crate::args::InspectBatchArguments;
use crate::backends::Selected;
use crate::backends::options::{self, ResolvedOptions, TargetChoice};
use crate::builtins as builtin_cache;
use crate::command::Outcome;
use crate::package_cache;
use crate::sources::FsHost;
use crate::vm;

const DEFAULT_MODULE: &str = "Main";

static NEXT_SCRATCH: AtomicU64 = AtomicU64::new(0);

#[derive(Deserialize)]
struct BatchItem {
    id: String,
    source: String,
}

#[derive(Serialize)]
struct BatchOutput {
    id: String,
    outputs: BTreeMap<String, String>,
}

struct PreparedBatchTarget {
    key: String,
    backend: Selected,
    choice: TargetChoice,
    target_overridden: bool,
    resolved: ResolvedOptions,
    stages_by_class: bool,
    override_cfg: TargetOverride,
}

struct ScratchDir {
    path: PathBuf,
}

impl ScratchDir {
    fn create() -> Result<Self, String> {
        let seq = NEXT_SCRATCH.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!("flick-inspect-batch-{}-{seq}", process::id()));
        fs::create_dir_all(&path).map_err(|err| format!("failed to create scratch dir: {err}"))?;
        Ok(Self { path })
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

pub fn inspect_batch(options: &InspectBatchArguments) -> Outcome {
    match run_batch(options) {
        Ok(json) => {
            println!("{json}");
            Outcome {
                sources: SourceMap::default(),
                diagnostics: Vec::new(),
            }
        }
        Err(outcome) => outcome,
    }
}

fn run_batch(options: &InspectBatchArguments) -> Result<String, Outcome> {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).map_err(|err| {
        failure(
            SourceMap::default(),
            codes::P010,
            format!("failed to read batch input from stdin: {err}"),
        )
    })?;
    let items: Vec<BatchItem> = serde_json::from_str(&input).map_err(|err| {
        failure(
            SourceMap::default(),
            codes::P010,
            format!("invalid inspect-batch JSON input: {err}"),
        )
    })?;

    let scratch =
        ScratchDir::create().map_err(|msg| failure(SourceMap::default(), codes::P010, msg))?;
    let host = FsHost::in_dir(scratch.path.clone());

    let mut targets = Vec::with_capacity(options.targets.len());
    let mut seen = BTreeSet::new();
    for raw_name in &options.targets {
        if !seen.insert(raw_name.clone()) {
            continue;
        }
        targets.push(prepare_batch_target(&host, raw_name)?);
    }

    if !items.is_empty() {
        warm_saved_packages(&host, &targets);
    }

    let results = compile_all(&host, &items, &targets);

    serde_json::to_string(&results).map_err(|err| {
        failure(
            SourceMap::default(),
            codes::P010,
            format!("failed to serialize inspect-batch output: {err}"),
        )
    })
}

fn prepare_batch_target(host: &FsHost, target_name: &str) -> Result<PreparedBatchTarget, Outcome> {
    let (backend, choice, target_overridden) = Selected::load_target(host, None, Some(target_name))
        .map_err(|d| Outcome {
            sources: SourceMap::default(),
            diagnostics: vec![d],
        })?;
    if matches!(backend, Selected::Vm) {
        return Err(Outcome {
            sources: SourceMap::default(),
            diagnostics: vec![vm::unsupported_inspect_diagnostic()],
        });
    }
    let descriptor = backend.descriptor();
    let resolved = match &descriptor {
        Some(descriptor) => options::resolve(descriptor, Verb::Inspect, None, &BTreeMap::new())
            .map_err(|diagnostics| Outcome {
                sources: SourceMap::default(),
                diagnostics,
            })?,
        None => ResolvedOptions::default(),
    };
    let stages_by_class = options::stages_by_class(descriptor.as_ref(), &resolved);
    if let Err(diagnostic) = builtin_cache::prepare_in(stages_by_class) {
        return Err(Outcome {
            sources: SourceMap::default(),
            diagnostics: vec![diagnostic],
        });
    }
    let mut override_cfg = target_override(
        &backend,
        &choice,
        target_overridden,
        &resolved,
        stages_by_class,
        false,
        Vec::new(),
    );
    override_cfg.skip_backend_check_target = true;
    Ok(PreparedBatchTarget {
        key: target_name.to_owned(),
        backend,
        choice,
        target_overridden,
        resolved,
        stages_by_class,
        override_cfg,
    })
}

fn warm_saved_packages(host: &FsHost, targets: &[PreparedBatchTarget]) {
    let mut warmed = BTreeSet::new();
    for target in targets {
        if !warmed.insert(target.stages_by_class) {
            continue;
        }
        let warm_root = host.cwd.join(format!("warmup_{}", target.key));
        let overlay = OverlayHost::new(
            host,
            &warm_root,
            [(
                DEFAULT_MODULE.to_owned(),
                format!("module {DEFAULT_MODULE} exposing (..)\nlet unit = ()\n"),
            )],
        );
        let roots: Vec<PathBuf> = overlay.paths().cloned().collect();
        let mut sources = SourceMap::default();
        let _ = package_cache::compile_for(
            &overlay,
            &mut sources,
            None,
            &roots,
            Some(&target.override_cfg),
            None,
        );
    }
}

fn compile_all(
    host: &FsHost,
    items: &[BatchItem],
    targets: &[PreparedBatchTarget],
) -> Vec<BatchOutput> {
    if items.is_empty() {
        return Vec::new();
    }
    let workers = thread::available_parallelism()
        .map_or(4, usize::from)
        .min(items.len())
        .max(1);
    let next = AtomicUsize::new(0);
    let slots: Mutex<Vec<Option<BatchOutput>>> =
        Mutex::new((0..items.len()).map(|_| None).collect());

    thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                package_cache::with_saved(|saved| {
                    loop {
                        let idx = next.fetch_add(1, Ordering::Relaxed);
                        if idx >= items.len() {
                            break;
                        }
                        let output = compile_item(host, idx, &items[idx], targets, saved);
                        let mut guard = slots
                            .lock()
                            .expect("inspect-batch worker panicked while holding results lock");
                        guard[idx] = Some(output);
                    }
                    ((), Vec::new())
                });
            });
        }
    });

    slots
        .into_inner()
        .expect("inspect-batch results lock poisoned")
        .into_iter()
        .map(|slot| slot.expect("every batch item slot populated"))
        .collect()
}

fn compile_item(
    host: &FsHost,
    idx: usize,
    item: &BatchItem,
    targets: &[PreparedBatchTarget],
    saved: Option<&PackageCache>,
) -> BatchOutput {
    let (module_name, prepared_source) = prepare_module_source(&item.source);
    let rel_path = project::module_path(&module_name);
    let path_str = rel_path.to_string_lossy();
    let stem = format!("{}.", path_str.strip_suffix(".fl").unwrap_or(&path_str));
    let item_root = host.cwd.join(format!("item_{idx}"));
    let overlay = OverlayHost::new(host, &item_root, [(module_name.clone(), prepared_source)]);
    let roots: Vec<PathBuf> = overlay.paths().cloned().collect();

    let mut outputs = BTreeMap::new();
    for target in targets {
        if let Some(code) =
            emit_for_target(host, &overlay, &roots, &module_name, &stem, target, saved)
        {
            outputs.insert(target.key.clone(), code);
        }
    }
    BatchOutput {
        id: item.id.clone(),
        outputs,
    }
}

fn emit_for_target(
    host: &FsHost,
    overlay: &OverlayHost<'_>,
    roots: &[PathBuf],
    module_name: &str,
    stem: &str,
    target: &PreparedBatchTarget,
    saved: Option<&PackageCache>,
) -> Option<String> {
    let mut sources = SourceMap::default();
    let (diagnostics, compilation, _) = project::compile_for(
        overlay,
        &mut sources,
        None,
        roots,
        saved,
        Some(&target.override_cfg),
        None,
    );
    if has_errors(&diagnostics) {
        return None;
    }
    let declarations = target.resolved.flag("typescript");
    let plan = BuildPlan {
        purpose: Purpose::Inspect,
        backend: target.backend.clone(),
        target: target.choice.short().to_owned(),
        target_overridden: target.target_overridden,
        options: target.resolved.clone(),
        inspect_module: Some(module_name.to_owned()),
        out_dir: overlay.paths().next()?.parent()?.join("dist"),
        entries: Vec::new(),
        typescript: declarations,
        stages_by_class: target.stages_by_class,
        suites: Vec::new(),
        extras: Extras {
            rt: target.stages_by_class,
            ..Extras::default()
        },
        release: false,
        cacheable: false,
    };
    let emission = artifacts(host, &mut sources, None, &compilation, &plan);
    if has_errors(&emission.diagnostics) {
        return None;
    }
    let primary = emission
        .artifacts
        .iter()
        .find(|a| {
            a.kind == ArtifactKind::Source
                && a.path.starts_with(stem)
                && !a.path[stem.len()..].contains('.')
        })
        .or_else(|| {
            emission
                .artifacts
                .iter()
                .find(|a| a.kind == ArtifactKind::Source)
        })?;
    String::from_utf8(primary.contents.clone()).ok()
}

fn has_errors(diagnostics: &[Diagnostic]) -> bool {
    diagnostics.iter().any(|d| d.severity == Severity::Error)
}

fn prepare_module_source(source: &str) -> (String, String) {
    if let Some(declared) = declared_module_name(source) {
        return (declared, source.to_owned());
    }
    (
        DEFAULT_MODULE.to_owned(),
        format!("module {DEFAULT_MODULE} exposing (..)\n{source}"),
    )
}

fn declared_module_name(source: &str) -> Option<String> {
    for line in source.lines() {
        let trimmed = line.trim_start();
        if trimmed.is_empty() || trimmed.starts_with("//") || trimmed.starts_with('@') {
            continue;
        }
        let rest = trimmed
            .strip_prefix("private module ")
            .or_else(|| trimmed.strip_prefix("module "))?;
        let name = rest.split(|c: char| c.is_whitespace() || c == '(').next()?;
        return project::is_module_name(name).then(|| name.to_owned());
    }
    None
}
