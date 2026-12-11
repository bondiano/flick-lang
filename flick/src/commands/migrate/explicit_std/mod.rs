//! `flick migrate explicit-std`: idempotent 2-pass migration adding minimal
//! direct official package dependencies to `flick.toml` (Pass 1), refreshing
//! `flick.lock` and reloading the `World`, and inserting missing `import`
//! declarations for official modules outside `Std.Prelude` (Pass 2).

mod diagnostics;
mod discover;
mod edits;
mod pass1;
mod pass2;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::lock::LOCK_FILE;
use flick_core::project::{self, CONFIG_FILE, Host, Project};

use crate::args::ExplicitStdArguments;
use crate::command::Outcome;
use crate::sources::FsHost;

use diagnostics::{Ambiguity, check_homonyms};
use discover::{
    ProjectFile, ShadowInfo, discover_files, local_modules, ordered_official, shadowed_qualifiers,
    static_needed_packages,
};
use edits::{Report, SourcePlan, human_report, json_report};
use pass1::{
    Converged, Pass1Context, Pass1a, converge_pass1, pass1a_check, refresh_lockfile,
    restore_lockfile,
};
use pass2::plan_pass2;

struct LoadedProject {
    project: Project,
    manifest_path: PathBuf,
    manifest_shown: String,
    lockfile_path: PathBuf,
    lockfile_shown: String,
    initial_lock: Option<String>,
    original_manifest: String,
    files: Vec<ProjectFile>,
}

pub(crate) fn run(
    options: &ExplicitStdArguments,
    explicit_project: Option<&str>,
    offline: bool,
) -> Outcome {
    let mut outcome = Outcome::default();
    let host = FsHost::new();
    let Some(loaded) = load_project(&host, explicit_project, &mut outcome) else {
        return outcome;
    };
    run_loaded(&host, &loaded, options, offline, &mut outcome);
    outcome
}

fn load_project(
    host: &FsHost,
    explicit_project: Option<&str>,
    outcome: &mut Outcome,
) -> Option<LoadedProject> {
    let project = discover_project(host, explicit_project, outcome)?;
    let manifest_path = project::normalize(&project.root.join(CONFIG_FILE));
    let manifest_shown = host.display(&manifest_path);
    let lockfile_path = project::normalize(&project.root.join(LOCK_FILE));
    let lockfile_shown = host.display(&lockfile_path);
    let initial_lock = fs::read_to_string(&lockfile_path).ok();
    let original_manifest = match fs::read_to_string(&manifest_path) {
        Ok(text) => text,
        Err(err) => {
            outcome.diagnostics.push(Diagnostic::new(
                codes::P001,
                Severity::Error,
                format!("cannot read `{manifest_shown}`: {err}"),
            ));
            return None;
        }
    };
    let files = discover_files(host, &project, outcome)?;
    Some(LoadedProject {
        project,
        manifest_path,
        manifest_shown,
        lockfile_path,
        lockfile_shown,
        initial_lock,
        original_manifest,
        files,
    })
}

fn run_loaded(
    host: &FsHost,
    loaded: &LoadedProject,
    options: &ExplicitStdArguments,
    offline: bool,
    outcome: &mut Outcome,
) {
    let write = options.write && !options.dry_run;
    let file_map: HashMap<PathBuf, &ProjectFile> =
        loaded.files.iter().map(|f| (f.path.clone(), f)).collect();
    let roots: Vec<PathBuf> = loaded.files.iter().map(|f| f.path.clone()).collect();

    let mut needed = BTreeSet::new();
    let mut ambiguities = Vec::new();
    let Some(converged) = run_pass1(
        host,
        loaded,
        &file_map,
        &roots,
        options.json,
        write,
        offline,
        &mut needed,
        &mut ambiguities,
        outcome,
    ) else {
        return;
    };

    let plans = plan_pass2(
        host,
        &loaded.files,
        &file_map,
        &roots,
        &loaded.manifest_path,
        &loaded.original_manifest,
        &converged,
        &mut ambiguities,
        outcome,
    );

    let added_packages = ordered_official(&needed);
    let manifest_changed = converged.candidate_manifest != loaded.original_manifest;
    let write_result = if write {
        let Some(result) = apply_writes(
            host,
            loaded,
            &converged,
            manifest_changed,
            offline,
            &plans,
            outcome,
        ) else {
            return;
        };
        result
    } else {
        WriteResult::default()
    };

    emit_report(
        options.json,
        &Report {
            write,
            manifest_shown: &loaded.manifest_shown,
            added_packages: &added_packages,
            manifest_written: write_result.manifest_written,
            lockfile_shown: &loaded.lockfile_shown,
            lockfile_updated: write_result.lockfile_updated,
            files: &plans,
            written_files: &write_result.written_files,
            ambiguities: &ambiguities,
        },
    );
}

#[allow(clippy::too_many_arguments)]
fn run_pass1(
    host: &FsHost,
    loaded: &LoadedProject,
    file_map: &HashMap<PathBuf, &ProjectFile>,
    roots: &[PathBuf],
    as_json: bool,
    write: bool,
    offline: bool,
    needed: &mut BTreeSet<&'static str>,
    ambiguities: &mut Vec<Ambiguity>,
    outcome: &mut Outcome,
) -> Option<Converged> {
    let local = local_modules(&loaded.files);
    let initial_shadows: HashMap<PathBuf, BTreeMap<String, ShadowInfo>> = loaded
        .files
        .iter()
        .map(|f| (f.path.clone(), shadowed_qualifiers(&f.original)))
        .collect();
    let existing_deps: BTreeSet<String> = loaded
        .project
        .config
        .dependencies
        .iter()
        .map(|d| d.name.clone())
        .collect();
    let own_package = loaded
        .project
        .config
        .package
        .as_ref()
        .map(|p| p.name.clone());
    let can_add = |pkg: &str| !existing_deps.contains(pkg) && own_package.as_deref() != Some(pkg);

    for pkg in static_needed_packages(&loaded.project, &loaded.files, &local) {
        if can_add(pkg) {
            needed.insert(pkg);
        }
    }

    let initial_check = match pass1a_check(
        host,
        &loaded.project,
        &loaded.manifest_shown,
        &loaded.original_manifest,
        roots,
        file_map,
        &local,
        &initial_shadows,
        &can_add,
        offline,
        needed,
        outcome,
    ) {
        Pass1a::Checked(check) => Some(check),
        Pass1a::NeedsInstall => None,
        Pass1a::Abort => return None,
    };

    let initial_effective: Vec<&str> = existing_deps
        .iter()
        .map(String::as_str)
        .chain(own_package.as_deref())
        .chain(needed.iter().copied())
        .collect();
    let early_homonyms = check_homonyms(
        &local,
        &initial_effective,
        file_map,
        &mut outcome.sources,
        ambiguities,
    );
    if !early_homonyms.is_empty() {
        outcome.diagnostics.extend(early_homonyms);
        emit_abort_report(
            as_json,
            write,
            loaded,
            &ordered_official(needed),
            ambiguities,
        );
        return None;
    }

    let pass1_ctx = Pass1Context {
        base_host: host,
        original_project: &loaded.project,
        manifest_path: &loaded.manifest_path,
        manifest_shown: &loaded.manifest_shown,
        original_manifest: &loaded.original_manifest,
        roots,
        file_map,
        local: &local,
        initial_shadows: &initial_shadows,
        can_add: &can_add,
        write,
        offline,
    };
    let converged = converge_pass1(&pass1_ctx, needed, initial_check, ambiguities, outcome);
    if converged.is_none() {
        if write {
            restore_lockfile(&loaded.project.root, loaded.initial_lock.as_deref());
        }
        if !ambiguities.is_empty() {
            emit_abort_report(
                as_json,
                write,
                loaded,
                &ordered_official(needed),
                ambiguities,
            );
        }
    }
    converged
}

fn discover_project(
    host: &FsHost,
    explicit_project: Option<&str>,
    outcome: &mut Outcome,
) -> Option<Project> {
    match project::discover(
        host,
        &mut outcome.sources,
        &host.cwd,
        explicit_project.map(Path::new),
    ) {
        Ok(Some(project)) => Some(project),
        Ok(None) => {
            outcome.diagnostics.push(project::no_project(format!(
                "no `{CONFIG_FILE}` in the working directory or any parent"
            )));
            None
        }
        Err(diag) => {
            outcome.diagnostics.push(diag);
            None
        }
    }
}

#[derive(Default)]
struct WriteResult {
    manifest_written: bool,
    lockfile_updated: bool,
    written_files: Vec<String>,
}

fn apply_writes(
    host: &FsHost,
    loaded: &LoadedProject,
    converged: &Converged,
    manifest_changed: bool,
    offline: bool,
    plans: &[SourcePlan],
    outcome: &mut Outcome,
) -> Option<WriteResult> {
    let mut result = WriteResult::default();
    if manifest_changed {
        if fs::read_to_string(&loaded.manifest_path).ok().as_deref()
            != Some(loaded.original_manifest.as_str())
        {
            restore_lockfile(&loaded.project.root, loaded.initial_lock.as_deref());
            outcome.diagnostics.push(Diagnostic::new(
                codes::P004,
                Severity::Error,
                format!(
                    "`{}` changed while it was migrated; run the migration again",
                    loaded.manifest_shown
                ),
            ));
            return None;
        }
        if let Err(message) = refresh_lockfile(
            &loaded.project.root,
            &converged.candidate_project.config.dependencies,
            offline,
        ) {
            restore_lockfile(&loaded.project.root, loaded.initial_lock.as_deref());
            outcome
                .diagnostics
                .push(Diagnostic::new(codes::P034, Severity::Error, message));
            return None;
        }
        let final_lock = fs::read_to_string(&loaded.lockfile_path).ok();
        result.lockfile_updated = final_lock != loaded.initial_lock;
        match fs::write(&loaded.manifest_path, &converged.candidate_manifest) {
            Ok(()) => result.manifest_written = true,
            Err(err) => {
                outcome.diagnostics.push(Diagnostic::new(
                    codes::P004,
                    Severity::Error,
                    format!("cannot write `{}`: {err}", loaded.manifest_shown),
                ));
                return None;
            }
        }
    }

    for plan in plans {
        let full_path = project::normalize(&host.cwd.join(&plan.shown));
        if fs::read_to_string(&full_path).ok().as_deref() != Some(plan.original.as_str()) {
            outcome.diagnostics.push(Diagnostic::new(
                codes::P004,
                Severity::Error,
                format!(
                    "`{}` changed while it was migrated; run the migration again",
                    plan.shown
                ),
            ));
            continue;
        }
        match fs::write(&full_path, &plan.migrated) {
            Ok(()) => result.written_files.push(plan.shown.clone()),
            Err(err) => outcome.diagnostics.push(Diagnostic::new(
                codes::P004,
                Severity::Error,
                format!("cannot write `{}`: {err}", plan.shown),
            )),
        }
    }
    Some(result)
}

fn emit_abort_report(
    as_json: bool,
    write: bool,
    loaded: &LoadedProject,
    added_packages: &[&'static str],
    ambiguities: &[Ambiguity],
) {
    emit_report(
        as_json,
        &Report {
            write,
            manifest_shown: &loaded.manifest_shown,
            added_packages,
            manifest_written: false,
            lockfile_shown: &loaded.lockfile_shown,
            lockfile_updated: false,
            files: &[],
            written_files: &[],
            ambiguities,
        },
    );
}

fn emit_report(as_json: bool, report: &Report<'_>) {
    let text = if as_json {
        json_report(report)
    } else {
        human_report(report)
    };
    let _ = io::stdout().lock().write_all(text.as_bytes());
}
