//! What a generation leaves behind: the launch manifest, the artifacts and
//! the outputs of the steps the backend asks the host to run.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::time::{Duration, Instant};

use flick_backend::{BUILD_ONLY_PLATFORM, Generated};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use wasm_encoder::{CustomSection, Encode as _, Section as _};
use wit_component::ComponentEncoder;

use super::super::request::Prepared;
use super::super::{execute, failure, launch};
use super::Package;
use super::support::required_launches;
use crate::artifact::Artifact;
use crate::cache::go_templates;
use crate::commands::build::{BuildPlan, Purpose};
use crate::component;
use crate::timings;

const WIT_COMPONENT_PACK_ID: &str = "wit-component-pack";

fn pack_wit_component(pack_bytes: &[u8], outputs: &mut [Artifact]) -> Result<(), Box<Diagnostic>> {
    let (output_path, metadata_bytes): (String, serde_bytes::ByteBuf) =
        ciborium::from_reader(pack_bytes).map_err(|e| {
            Box::new(failure(format!(
                "invalid WIT component pack metadata from backend: {e}"
            )))
        })?;
    let target = outputs
        .iter_mut()
        .find(|art| art.path == output_path)
        .ok_or_else(|| {
            Box::new(failure(format!(
                "WIT component pack references missing step output `{output_path}`"
            )))
        })?;
    let mut core = mem::take(&mut target.contents);
    let section = CustomSection {
        name: Cow::Borrowed("component-type"),
        data: Cow::Borrowed(&metadata_bytes),
    };
    core.push(section.id());
    section.encode(&mut core);
    let encoded = ComponentEncoder::default()
        .module(&core)
        .and_then(|enc| enc.validate(true).encode())
        .map_err(|e| Box::new(failure(format!("WIT component packaging failed: {e:#}"))))?;
    target.contents = encoded;
    Ok(())
}

impl Package {
    /// Adds the launch manifest, the artifacts of a generation and the
    /// outputs of its steps to the shared files.
    pub(super) fn outputs(
        &self,
        generated: &Generated,
        prepared: &mut Prepared,
        output: &BuildPlan,
        descriptor: &flick_backend::Descriptor,
        in_project: bool,
        steps_dur: &mut Duration,
    ) -> Result<(), Box<Diagnostic>> {
        let result = generated.result();
        let platform = &prepared.request.target.environment.platform;
        let effective_platform = output
            .options
            .get("triple")
            .filter(|t| t.starts_with("wasm32"))
            .map_or(platform.as_str(), |_| "wasm32");
        let missing_runtime = self.missing_runtime(descriptor, platform).is_some();
        let build_only = descriptor.capabilities.iter().any(|c| {
            c.version == "0.1.0"
                && c.name.strip_prefix(BUILD_ONLY_PLATFORM) == Some(effective_platform)
        });
        let require_runs = !(output.purpose == Purpose::Build && (missing_runtime || build_only));
        required_launches(result, output, require_runs).map_err(|why| Box::new(failure(why)))?;
        let private: BTreeSet<_> = result
            .artifacts
            .iter()
            .filter(|artifact| {
                artifact.id == WIT_COMPONENT_PACK_ID
                    || prepared.go_template_action(artifact).is_some()
            })
            .map(|a| a.id.as_str())
            .collect();
        let manifest = launch::artifact(
            &self.pin,
            (&prepared.root, &prepared.request.target),
            result,
            &private,
            mem::take(&mut prepared.static_areas),
        )
        .map_err(|why| Box::new(failure(why)))?;
        let mut outputs = self.steps(generated, &prepared.bytes, output, in_project, steps_dur)?;
        if let Some(pack) = result
            .artifacts
            .iter()
            .find(|a| a.id == WIT_COMPONENT_PACK_ID)
        {
            pack_wit_component(&pack.bytes, &mut outputs)?;
        }
        prepared.shared.push(manifest);
        for artifact in &result.artifacts {
            if artifact.id == WIT_COMPONENT_PACK_ID {
                continue;
            }
            if let Some((module, action)) = prepared.go_template_action(artifact) {
                go_templates::publish(module, action, &artifact.bytes);
            } else {
                prepared.shared.push(Artifact::from(artifact.clone()));
            }
        }
        prepared.shared.extend(outputs);
        Ok(())
    }

    /// Runs the steps of a generation once every tool they name is allowed.
    fn steps(
        &self,
        generated: &Generated,
        sources: &BTreeMap<String, Vec<u8>>,
        output: &BuildPlan,
        in_project: bool,
        steps_dur: &mut Duration,
    ) -> Result<Vec<Artifact>, Box<Diagnostic>> {
        let result = generated.result();
        let cancel = component::cancellation().map_err(|why| Box::new(failure(why)))?;
        let id = &self.pin.identity.id;
        if let Some(step) = (result.steps.iter()).find(|s| !self.allowed.contains(&s.toolchain.id))
        {
            let tool = &step.toolchain.id;
            let hint = if in_project {
                format!("allow it in `flick.toml`: `[tools]` `\"{id}\" = [\"{tool}\"]`")
            } else {
                format!("allow it with `--allow-tool {tool}`")
            };
            return Err(Box::new(
                Diagnostic::new(
                    codes::P051,
                    Severity::Error,
                    format!(
                        "backend `{id}` runs `{tool}` in step `{}`, which `[tools]` does not allow",
                        step.id
                    ),
                )
                .with_fix(|| (hint, Vec::new())),
            ));
        }
        let t_steps = timings::enabled().then(Instant::now);
        let ran = execute::run_cached(
            result,
            generated.execution_order(),
            sources,
            &execute::Reads::new(),
            &self.tools,
            &output.out_dir,
            cancel,
        );
        if let Some(t) = t_steps {
            *steps_dur = t.elapsed();
        }
        ran.map_err(|failure| {
            let (code, message) = match failure {
                execute::Failure::Cancelled => (codes::P050, "the build was cancelled".to_owned()),
                execute::Failure::Step(why) => (codes::P050, why),
                execute::Failure::Toolchain {
                    tool,
                    missing,
                    message,
                } => {
                    let code = if missing && tool == "go" {
                        codes::P029
                    } else {
                        codes::P015
                    };
                    (code, message)
                }
            };
            Box::new(Diagnostic::new(code, Severity::Error, message))
        })
    }
}
