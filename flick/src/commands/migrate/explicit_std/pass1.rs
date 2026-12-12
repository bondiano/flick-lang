//! Pass 1 of `flick migrate explicit-std`: fixed-point candidate manifest
//! resolution, `World` reloading, lockfile refresh, and rollback helpers.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::project::config::{Dependency, Source};
use flick_core::project::lock::LOCK_FILE;
use flick_core::project::{self, CONFIG_FILE, Project};
use flick_core::source::SourceMap;
use flick_core::types;

use crate::command::Outcome;
use crate::progress::{Mode, Progress};
use crate::sources::FsHost;
use crate::{builtins, fetch, stdlib};

use super::diagnostics::{
    Ambiguity, check_homonyms, check_untrusted, diagnostic_path, extract_needed_package,
    extract_r022_module, project_syntax_errors,
};
use super::discover::{LocalModule, ProjectFile, ShadowInfo, ordered_official};
use super::edits::plan_manifest;

/// Outcome of Pass 1a against the project's initial manifest/world.
pub(super) enum Pass1a {
    Checked(Box<InitialCheck>),
    NeedsInstall,
    Abort,
}

/// Pass 1a: check the current world (when resolvable) for syntax errors,
/// untrusted sources, and scope-aware `FLICK-R021` diagnostics.
#[allow(clippy::too_many_arguments)]
pub(super) fn pass1a_check(
    host: &FsHost,
    project: &Project,
    manifest_shown: &str,
    original_manifest: &str,
    roots: &[PathBuf],
    file_map: &HashMap<PathBuf, &ProjectFile>,
    local: &BTreeMap<String, LocalModule>,
    initial_shadows: &HashMap<PathBuf, BTreeMap<String, ShadowInfo>>,
    can_add: &dyn Fn(&str) -> bool,
    offline: bool,
    needed: &mut BTreeSet<&'static str>,
    outcome: &mut Outcome,
) -> Pass1a {
    match enter_and_prepare(host, project, false, offline) {
        Ok(stages_by_class) => {
            let untrusted = check_untrusted(
                project,
                manifest_shown,
                original_manifest,
                &mut outcome.sources,
            );
            if !untrusted.is_empty() {
                outcome.diagnostics.extend(untrusted);
                return Pass1a::Abort;
            }
            let mut check_sources = SourceMap::default();
            let (diags, _) =
                project::check_with(host, &mut check_sources, Some(project), roots, None, None);
            let syntax = project_syntax_errors(
                &diags,
                &check_sources,
                file_map,
                &host.cwd,
                &mut outcome.sources,
            );
            if !syntax.is_empty() {
                outcome.diagnostics.extend(syntax);
                return Pass1a::Abort;
            }
            for diag in &diags {
                let path = diagnostic_path(diag, &check_sources, &host.cwd);
                let shadows = path.as_ref().and_then(|p| initial_shadows.get(p));
                if let Some(pkg) = extract_needed_package(diag, local, shadows)
                    && can_add(pkg)
                {
                    needed.insert(pkg);
                }
            }
            Pass1a::Checked(Box::new(InitialCheck {
                stages_by_class,
                sources: check_sources,
                diagnostics: diags,
            }))
        }
        Err(diag) => {
            if diag.code != codes::P034 {
                outcome.diagnostics.push(diag);
                return Pass1a::Abort;
            }
            Pass1a::NeedsInstall
        }
    }
}

/// Shared immutable inputs for Pass 1 fixed-point convergence.
pub(super) struct Pass1Context<'a> {
    pub base_host: &'a FsHost,
    pub original_project: &'a Project,
    pub manifest_path: &'a Path,
    pub manifest_shown: &'a str,
    pub original_manifest: &'a str,
    pub roots: &'a [PathBuf],
    pub file_map: &'a HashMap<PathBuf, &'a ProjectFile>,
    pub local: &'a BTreeMap<String, LocalModule>,
    pub initial_shadows: &'a HashMap<PathBuf, BTreeMap<String, ShadowInfo>>,
    pub can_add: &'a dyn Fn(&str) -> bool,
    pub write: bool,
    pub offline: bool,
}

/// Result of a Pass 1a check in the current world, reusable when no manifest
/// edits are needed.
pub(super) struct InitialCheck {
    pub stages_by_class: bool,
    pub sources: SourceMap,
    pub diagnostics: Vec<Diagnostic>,
}

/// Converged candidate manifest, reloaded project/world state, and latest
/// checker diagnostics feeding into Pass 2.
pub(super) struct Converged {
    pub candidate_manifest: String,
    pub candidate_project: Project,
    pub stages_by_class: bool,
    pub check_sources: SourceMap,
    pub diagnostics: Vec<Diagnostic>,
}

enum RoundOutcome {
    Done(Box<Converged>),
    Continue,
    Abort,
}

/// Iterates candidate manifest dependencies until no further official packages
/// are discovered (including those hidden inside unexpanded plugin blocks),
/// reloading the active `World` on each change.
pub(super) fn converge_pass1(
    ctx: &Pass1Context<'_>,
    needed: &mut BTreeSet<&'static str>,
    mut initial_check: Option<Box<InitialCheck>>,
    ambiguities: &mut Vec<Ambiguity>,
    outcome: &mut Outcome,
) -> Option<Converged> {
    for _ in 0..=IMPLICIT_PACKAGES.len() {
        let added = ordered_official(needed);
        let candidate_manifest = plan_manifest(ctx.original_manifest, &added);

        if added.is_empty()
            && let Some(initial) = initial_check.take()
        {
            match reuse_initial(
                ctx,
                candidate_manifest,
                *initial,
                needed,
                ambiguities,
                outcome,
            ) {
                RoundOutcome::Done(converged) => return Some(*converged),
                RoundOutcome::Continue => continue,
                RoundOutcome::Abort => return None,
            }
        }
        initial_check = None;

        match check_candidate_round(ctx, candidate_manifest, needed, ambiguities, outcome) {
            RoundOutcome::Done(converged) => return Some(*converged),
            RoundOutcome::Continue => {}
            RoundOutcome::Abort => return None,
        }
    }
    None
}

fn reuse_initial(
    ctx: &Pass1Context<'_>,
    candidate_manifest: String,
    initial: InitialCheck,
    needed: &mut BTreeSet<&'static str>,
    ambiguities: &mut Vec<Ambiguity>,
    outcome: &mut Outcome,
) -> RoundOutcome {
    let effective = effective_official(ctx.original_project);
    let homonyms = check_homonyms(
        ctx.local,
        &effective,
        ctx.file_map,
        &mut outcome.sources,
        ambiguities,
    );
    if !homonyms.is_empty() {
        outcome.diagnostics.extend(homonyms);
        return RoundOutcome::Abort;
    }
    let mut extra = false;
    for diag in &initial.diagnostics {
        if let Some((_, pkg)) = extract_r022_module(diag)
            && (ctx.can_add)(pkg)
            && needed.insert(pkg)
        {
            extra = true;
        }
    }
    if extra {
        return RoundOutcome::Continue;
    }
    let mut tmp = SourceMap::default();
    let Some(reloaded) = project::discover(
        ctx.base_host,
        &mut tmp,
        &ctx.base_host.cwd,
        Some(ctx.manifest_path),
    )
    .ok()
    .flatten() else {
        return RoundOutcome::Abort;
    };
    RoundOutcome::Done(Box::new(Converged {
        candidate_manifest,
        candidate_project: reloaded,
        stages_by_class: initial.stages_by_class,
        check_sources: initial.sources,
        diagnostics: initial.diagnostics,
    }))
}

fn check_candidate_round(
    ctx: &Pass1Context<'_>,
    candidate_manifest: String,
    needed: &mut BTreeSet<&'static str>,
    ambiguities: &mut Vec<Ambiguity>,
    outcome: &mut Outcome,
) -> RoundOutcome {
    let mut edits = HashMap::new();
    edits.insert(ctx.manifest_path.to_path_buf(), candidate_manifest.clone());
    let candidate_host = FsHost::new().with_edits(edits);
    let mut manifest_sources = SourceMap::default();
    let candidate_project = match project::discover(
        &candidate_host,
        &mut manifest_sources,
        &candidate_host.cwd,
        Some(ctx.manifest_path),
    ) {
        Ok(Some(project)) => project,
        Ok(None) => {
            outcome.diagnostics.push(project::no_project(format!(
                "no `{CONFIG_FILE}` at `{}`",
                ctx.manifest_shown
            )));
            return RoundOutcome::Abort;
        }
        Err(diag) => {
            outcome.sources = manifest_sources;
            outcome.diagnostics.push(diag);
            return RoundOutcome::Abort;
        }
    };

    let stages_by_class =
        match enter_and_prepare(&candidate_host, &candidate_project, ctx.write, ctx.offline) {
            Ok(stages) => stages,
            Err(diag) => {
                outcome.diagnostics.push(diag);
                return RoundOutcome::Abort;
            }
        };

    let untrusted = check_untrusted(
        &candidate_project,
        ctx.manifest_shown,
        &candidate_manifest,
        &mut outcome.sources,
    );
    if !untrusted.is_empty() {
        outcome.diagnostics.extend(untrusted);
        return RoundOutcome::Abort;
    }

    let effective = effective_official(&candidate_project);
    let homonyms = check_homonyms(
        ctx.local,
        &effective,
        ctx.file_map,
        &mut outcome.sources,
        ambiguities,
    );
    if !homonyms.is_empty() {
        outcome.diagnostics.extend(homonyms);
        return RoundOutcome::Abort;
    }

    let mut check_sources = SourceMap::default();
    let (diags, _) = project::check_with(
        &candidate_host,
        &mut check_sources,
        Some(&candidate_project),
        ctx.roots,
        None,
        None,
    );
    let syntax = project_syntax_errors(
        &diags,
        &check_sources,
        ctx.file_map,
        &candidate_host.cwd,
        &mut outcome.sources,
    );
    if !syntax.is_empty() {
        outcome.diagnostics.extend(syntax);
        return RoundOutcome::Abort;
    }

    if collect_round_packages(ctx, &diags, &check_sources, &candidate_host.cwd, needed) {
        RoundOutcome::Continue
    } else {
        RoundOutcome::Done(Box::new(Converged {
            candidate_manifest,
            candidate_project,
            stages_by_class,
            check_sources,
            diagnostics: diags,
        }))
    }
}

fn collect_round_packages(
    ctx: &Pass1Context<'_>,
    diags: &[Diagnostic],
    check_sources: &SourceMap,
    cwd: &Path,
    needed: &mut BTreeSet<&'static str>,
) -> bool {
    let mut found_new = false;
    for diag in diags {
        let path = diagnostic_path(diag, check_sources, cwd);
        let shadows = path.as_ref().and_then(|p| ctx.initial_shadows.get(p));
        if let Some(pkg) = extract_needed_package(diag, ctx.local, shadows)
            && (ctx.can_add)(pkg)
            && needed.insert(pkg)
        {
            found_new = true;
        }
        if let Some((_, pkg)) = extract_r022_module(diag)
            && (ctx.can_add)(pkg)
            && needed.insert(pkg)
        {
            found_new = true;
        }
    }
    found_new
}

fn effective_official(project: &Project) -> Vec<&'static str> {
    let own = project.config.package.as_ref().map(|p| p.name.as_str());
    let declared = project.config.dependencies.iter().map(|d| d.name.as_str());
    types::with_uses(own.into_iter().chain(declared))
}

/// Enters `project`'s `World` and prepares its built-in interfaces. When
/// `allow_fetch` is true and a package is missing from the store, installs it
/// first (respecting `offline`) and retries entering the world.
pub(super) fn enter_and_prepare(
    host: &FsHost,
    project: &Project,
    allow_fetch: bool,
    offline: bool,
) -> Result<bool, Diagnostic> {
    let entered = stdlib::enter_project(Some(project), &project.root).or_else(|err| {
        if allow_fetch && !offline {
            fetch::install(
                &project.root,
                &project.config.dependencies,
                &[],
                fetch::Options {
                    locked: false,
                    offline,
                },
                &Progress::new(Mode::Hidden),
            )
            .map_err(|install_err| format!("{err}; {install_err}"))?;
            stdlib::enter_project(Some(project), &project.root)
        } else {
            Err(err)
        }
    });
    if let Err(message) = entered {
        return Err(Diagnostic::new(codes::P034, Severity::Error, message));
    }
    let stages_by_class = project::stages_by_class(host, Some(project), None);
    builtins::prepare_in(stages_by_class)?;
    Ok(stages_by_class)
}

/// Refreshes `flick.lock` for `dependencies`. In a compiler checkout without
/// `FLICK_NO_CHECKOUT_STD`, default-version official packages served from the
/// checkout do not fail offline lockfile refresh when no seed directory exists.
pub(super) fn refresh_lockfile(
    root: &Path,
    dependencies: &[Dependency],
    offline: bool,
) -> Result<(), String> {
    let result = fetch::install(
        root,
        dependencies,
        &[],
        fetch::Options {
            locked: false,
            offline,
        },
        &Progress::new(Mode::Hidden),
    );
    if let Err(err) = result {
        let all_local_checkout = dependencies
            .iter()
            .filter(|d| !matches!(d.source, Source::Path(_)))
            .all(|d| stdlib::checkout_provides(root, d));
        if !all_local_checkout {
            return Err(err);
        }
    }
    Ok(())
}

/// Restores `flick.lock` to `initial` if an earlier Pass 1b fetch wrote it and
/// the migration subsequently aborted before writing `flick.toml`.
pub(super) fn restore_lockfile(root: &Path, initial: Option<&str>) {
    let lock_path = root.join(LOCK_FILE);
    let current = fs::read_to_string(&lock_path).ok();
    if current.as_deref() == initial {
        return;
    }
    match initial {
        Some(text) => {
            let _ = fs::write(&lock_path, text);
        }
        None => {
            let _ = fs::remove_file(&lock_path);
        }
    }
}
