//! Pass 2 of `flick migrate explicit-std`: collect `FLICK-R022` missing imports,
//! `MOVED_NAMES` (when `std = { ..., prelude = false }`), and qualifier
//! shadowing ambiguities, iteratively catching cascading `R022` edits.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Diagnostic;
use flick_core::implicit_packages::STD;
use flick_core::project;
use flick_core::source::SourceMap;

use crate::command::Outcome;
use crate::sources::FsHost;

use super::diagnostics::{
    Ambiguity, check_shadowed_use, diagnostic_path, extract_moved_name, extract_r022_module,
    find_shadow, record_shadowing,
};
use super::discover::{ProjectFile, ShadowInfo, shadowed_qualifiers};
use super::edits::{SourcePlan, plan_source_imports};
use super::pass1::Converged;

/// Maximum import-insertion rounds in Pass 2 to catch cascading `R022` edits.
const PASS2_ROUNDS: usize = 3;

/// Plans deduplicated, sorted source-file import insertions across all project
/// modules, skipping unsafe shadowed qualifiers and reporting `FLICK-R010`.
#[allow(clippy::too_many_arguments)]
pub(super) fn plan_pass2(
    host: &FsHost,
    files: &[ProjectFile],
    file_map: &HashMap<PathBuf, &ProjectFile>,
    roots: &[PathBuf],
    manifest_path: &Path,
    original_manifest: &str,
    converged: &Converged,
    ambiguities: &mut Vec<Ambiguity>,
    outcome: &mut Outcome,
) -> Vec<SourcePlan> {
    let needs_base_imports = !converged.candidate_project.config.imports_std_prelude()
        && converged
            .candidate_project
            .config
            .dependencies
            .iter()
            .any(|d| d.name == STD);

    let mut current_texts: HashMap<PathBuf, String> = files
        .iter()
        .map(|f| (f.path.clone(), f.original.clone()))
        .collect();
    let mut planned_modules: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
    let mut planned_base: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
    let mut seen_shadows: BTreeSet<(PathBuf, String)> = BTreeSet::new();
    let mut source_plans: BTreeMap<PathBuf, SourcePlan> = BTreeMap::new();

    let mut round_sources = None;
    let mut round_diags = None;

    for round in 0..PASS2_ROUNDS {
        let check_sources = round_sources.as_ref().unwrap_or(&converged.check_sources);
        let diags = round_diags
            .as_deref()
            .unwrap_or(converged.diagnostics.as_slice());
        let shadows_now: HashMap<PathBuf, BTreeMap<String, ShadowInfo>> = files
            .iter()
            .map(|f| {
                let text = current_texts
                    .get(&f.path)
                    .map_or(f.original.as_str(), String::as_str);
                (f.path.clone(), shadowed_qualifiers(text))
            })
            .collect();

        let any_new_plan = collect_pass2_round(
            host,
            diags,
            check_sources,
            file_map,
            &current_texts,
            &shadows_now,
            needs_base_imports,
            converged.stages_by_class,
            &mut planned_modules,
            &mut planned_base,
            &mut seen_shadows,
            ambiguities,
            outcome,
        );
        if !any_new_plan {
            break;
        }
        let text_changed = rebuild_source_plans(
            files,
            &planned_modules,
            &planned_base,
            &mut current_texts,
            &mut source_plans,
        );
        if !text_changed || round + 1 == PASS2_ROUNDS {
            break;
        }
        let mut edits = current_texts.clone();
        if converged.candidate_manifest != original_manifest {
            edits.insert(
                manifest_path.to_path_buf(),
                converged.candidate_manifest.clone(),
            );
        }
        let next_host = FsHost::new().with_edits(edits);
        let mut next_sources = SourceMap::default();
        let (next_diags, _) = project::check_with(
            &next_host,
            &mut next_sources,
            Some(&converged.candidate_project),
            roots,
            None,
            None,
        );
        round_sources = Some(next_sources);
        round_diags = Some(next_diags);
    }

    source_plans.into_values().collect()
}

#[allow(clippy::too_many_arguments)]
fn collect_pass2_round(
    host: &FsHost,
    diags: &[Diagnostic],
    check_sources: &SourceMap,
    file_map: &HashMap<PathBuf, &ProjectFile>,
    current_texts: &HashMap<PathBuf, String>,
    shadows_now: &HashMap<PathBuf, BTreeMap<String, ShadowInfo>>,
    needs_base_imports: bool,
    stages_by_class: bool,
    planned_modules: &mut BTreeMap<PathBuf, BTreeSet<String>>,
    planned_base: &mut BTreeMap<PathBuf, BTreeSet<String>>,
    seen_shadows: &mut BTreeSet<(PathBuf, String)>,
    ambiguities: &mut Vec<Ambiguity>,
    outcome: &mut Outcome,
) -> bool {
    let mut any_new_plan = false;
    for diag in diags {
        let Some(path) = diagnostic_path(diag, check_sources, &host.cwd) else {
            continue;
        };
        let Some(file) = file_map.get(&path) else {
            continue;
        };
        let shadows = &shadows_now[&path];
        let text = current_texts
            .get(&path)
            .map_or(file.original.as_str(), String::as_str);

        if let Some((module, pkg)) = extract_r022_module(diag) {
            if let Some((qual, shadow)) = find_shadow(&module, shadows) {
                let span = diag.span.map_or((0, 0), |s| (s.start, s.end));
                record_shadowing(
                    file,
                    qual,
                    &module,
                    pkg,
                    span,
                    shadow,
                    seen_shadows,
                    &mut outcome.sources,
                    ambiguities,
                    &mut outcome.diagnostics,
                );
            } else if planned_modules
                .entry(path.clone())
                .or_default()
                .insert(module)
            {
                any_new_plan = true;
            }
            continue;
        }
        if needs_base_imports
            && let Some(moved) = extract_moved_name(diag)
            && planned_base
                .entry(path.clone())
                .or_default()
                .insert(moved.to_owned())
        {
            any_new_plan = true;
            continue;
        }
        check_shadowed_use(
            diag,
            file,
            text,
            shadows,
            stages_by_class,
            seen_shadows,
            &mut outcome.sources,
            ambiguities,
            &mut outcome.diagnostics,
        );
    }
    any_new_plan
}

fn rebuild_source_plans(
    files: &[ProjectFile],
    planned_modules: &BTreeMap<PathBuf, BTreeSet<String>>,
    planned_base: &BTreeMap<PathBuf, BTreeSet<String>>,
    current_texts: &mut HashMap<PathBuf, String>,
    source_plans: &mut BTreeMap<PathBuf, SourcePlan>,
) -> bool {
    let empty = BTreeSet::new();
    let mut text_changed = false;
    for file in files {
        let mods = planned_modules.get(&file.path);
        let base = planned_base.get(&file.path);
        if mods.is_none() && base.is_none() {
            continue;
        }
        if let Some((migrated, imports)) = plan_source_imports(
            &file.original,
            mods.unwrap_or(&empty),
            base.unwrap_or(&empty),
        ) {
            if current_texts.get(&file.path).map(String::as_str) != Some(migrated.as_str()) {
                text_changed = true;
                current_texts.insert(file.path.clone(), migrated.clone());
            }
            source_plans.insert(
                file.path.clone(),
                SourcePlan {
                    shown: file.shown.clone(),
                    original: file.original.clone(),
                    migrated,
                    imports,
                },
            );
        }
    }
    text_changed
}
