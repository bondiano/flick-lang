use crate::artifact::{Artifact, validate_destination_paths};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::{self, Host, Project};
use flick_core::source::SourceMap;
use tracing::debug;

use super::{BuildCommand, BuildPlan, Emission};
use crate::cache;
use crate::fetch::PLUGIN_BUILD_STATE;
use crate::progress::Progress;
use crate::sources::FsHost;
use std::borrow::Cow;
use std::env;
use std::io;
use std::path::{Path, PathBuf};

/// Install builds keep all mutable build state beside the generated component.
/// The authoring project's paths still determine the compiler inputs and cache key.
pub(super) fn state_root(project: &Project) -> Cow<'_, Path> {
    env::var_os(PLUGIN_BUILD_STATE)
        .map(PathBuf::from)
        .filter(|root| root.is_absolute())
        .map_or_else(|| Cow::Borrowed(project.root.as_path()), Cow::Owned)
}

impl BuildCommand {
    pub(super) fn key(
        &self,
        host: &FsHost,
        project: &Project,
        roots: &[PathBuf],
        output: &BuildPlan,
    ) -> cache::Signed {
        let (settings, target_arg) = self.key_settings(host, project, output);
        cache::key_from(
            project,
            roots,
            &settings,
            target_arg,
            &output.options,
            |path| host.read(path),
        )
    }

    /// Whether a build would still have the settings and the files `key` is of.
    pub(super) fn fits(
        &self,
        host: &FsHost,
        project: &Project,
        roots: &[PathBuf],
        output: &BuildPlan,
        key: &cache::Signed,
    ) -> bool {
        let (settings, target_arg) = self.key_settings(host, project, output);
        cache::same_files(
            key,
            project,
            roots,
            (&settings, target_arg),
            &output.options,
        )
    }

    fn key_settings<'a>(
        &'a self,
        host: &FsHost,
        project: &Project,
        output: &BuildPlan,
    ) -> (String, Option<&'a str>) {
        // generations sit at one depth, so their artifacts are the same
        let out_dir = if self.generation {
            project.root.join(".flick/run/*")
        } else {
            output.out_dir.clone()
        };
        let package = project::project_name(host, project).unwrap_or_default();
        let backend = format!(
            "{} {:?} {} {} {}",
            output.backend.cache_identity(&output.options),
            output.purpose,
            output.target,
            output.target_overridden,
            output.options.cache_key(),
        );
        let settings = format!(
            "{} {:?} {} {} {:?} {} {} {package} {backend}",
            out_dir.display(),
            output.entries,
            output.typescript,
            output.stages_by_class,
            output.extras,
            output.release,
            self.options.no_native_overrides
        );
        let profile =
            super::settings::resolve_profile(self.options.profile, Some(&project.config.build));
        let target_arg = super::settings::effective_target(self.options.target.as_deref(), profile);
        (settings, target_arg)
    }

    /// The artifacts of an earlier build with the same key, written again; what
    /// that build said, with its files in `sources`.
    pub(super) fn cached(
        &self,
        sources: &mut SourceMap,
        project: &Project,
        output: &BuildPlan,
        progress: &Progress,
        key: &cache::Signed,
        validate: &dyn Fn() -> io::Result<()>,
    ) -> Option<Vec<Diagnostic>> {
        progress.stage("Checking build cache");
        let state = state_root(project);
        let Some((artifacts, said)) = cache::load(&state, key) else {
            debug!(miss = %cache::missed(&state, key));
            return None;
        };
        if !output.backend.accepts_cached(&artifacts) {
            return None;
        }
        let paths = super::publication::paths(&artifacts);
        let current = validate_destination_paths(&output.out_dir, paths.iter().map(String::as_str))
            .is_ok()
            && cache::artifacts_current(&output.out_dir, &artifacts);
        progress.stage("Restoring cached artifacts");
        self.record(output, None, &output.entries, &artifacts);
        if current && !self.generation {
            let mut diagnostics = said.restore(sources);
            let too_large = self.check_memory(output, &artifacts);
            if !too_large.is_empty() {
                diagnostics.extend(too_large);
                return Some(diagnostics);
            }
            if !cache::outputs_current(&state, &output.out_dir, &paths) {
                progress.stage("Recording build outputs");
                if let Err(err) = cache::record_if(&state, &output.out_dir, paths, validate) {
                    return Some(vec![Diagnostic::new(
                        codes::P013,
                        Severity::Error,
                        format!(
                            "cannot record artifacts in `{}`: {err}",
                            output.out_dir.display()
                        ),
                    )]);
                }
            }
            return Some(match validate() {
                Ok(()) => diagnostics,
                Err(error) => vec![super::stale_diagnostic(&error)],
            });
        }
        let mut emitted = Emission {
            artifacts,
            diagnostics: said.restore(sources),
        };
        self.publish(
            Some(project),
            output,
            &mut emitted,
            None,
            progress,
            validate,
        );
        Some(emitted.diagnostics)
    }

    /// Cache hits and fresh builds have the same publication and ownership policy.
    pub(super) fn publish(
        &self,
        project: Option<&Project>,
        output: &BuildPlan,
        emitted: &mut Emission,
        extra: Option<Artifact>,
        progress: &Progress,
        validate: &dyn Fn() -> io::Result<()>,
    ) {
        // a run writes what it runs, which no plugin's `emit` changes
        if !self.generation
            && let Some(project) = project
        {
            super::hooks::emit(project, emitted);
        }
        emitted.artifacts.extend(extra);
        // the report names a program by its files as they are written
        super::publication::seal(emitted);
        emitted
            .diagnostics
            .extend(self.check_memory(output, &emitted.artifacts));
        let root = project.filter(|_| !self.generation).map(state_root);
        super::publication::publish_if(output, emitted, progress, root.as_deref(), validate);
    }
}
