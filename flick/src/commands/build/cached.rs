use crate::artifact::{Artifact, validate_destination_paths};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::{self, Host, Project};
use tracing::debug;

use super::{BuildCommand, BuildPlan, Emission};
use crate::cache;
use crate::progress::Progress;
use crate::sources::FsHost;
use std::io;
use std::path::PathBuf;

impl BuildCommand {
    pub(super) fn key(
        &self,
        host: &FsHost,
        project: &Project,
        roots: &[PathBuf],
        output: &BuildPlan,
    ) -> cache::Signed {
        // generations sit at one depth, so their artifacts are the same
        let out_dir = if self.generation {
            project.root.join(".flick/run/*")
        } else {
            output.out_dir.clone()
        };
        let package = project::project_name(host, project).unwrap_or_default();
        let backend = format!(
            "{} {:?} {} {}",
            output.backend.cache_identity(&output.options),
            output.purpose,
            output.target,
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
        cache::key_from(
            project,
            roots,
            &settings,
            self.options.target.as_deref(),
            &output.options,
            |path| host.read(path),
        )
    }

    /// The artifacts of an earlier build with the same key, written again.
    pub(super) fn cached(
        &self,
        project: &Project,
        output: &BuildPlan,
        progress: &Progress,
        key: &cache::Signed,
        validate: &dyn Fn() -> io::Result<()>,
    ) -> Option<Vec<Diagnostic>> {
        progress.stage("Checking build cache");
        let Some(artifacts) = cache::load(&project.root, key) else {
            debug!(miss = %cache::missed(&project.root, key));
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
            if !cache::outputs_current(&project.root, &output.out_dir, &paths) {
                progress.stage("Recording build outputs");
                if let Err(err) = cache::record_if(&project.root, &output.out_dir, paths, validate)
                {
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
                Ok(()) => Vec::new(),
                Err(error) => vec![super::stale_diagnostic(&error)],
            });
        }
        let mut emitted = Emission {
            artifacts,
            diagnostics: Vec::new(),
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
        let root = project
            .filter(|_| !self.generation)
            .map(|project| project.root.as_path());
        super::publication::publish_if(output, emitted, progress, root, validate);
    }
}
