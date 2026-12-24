//! What a finished build remembers for its summary.

use super::{BuildCommand, BuildPlan, Built};
use crate::artifact::Artifact;

impl BuildCommand {
    pub(super) fn record(
        &self,
        output: &BuildPlan,
        modules: Option<usize>,
        modules_of: &[(String, String)],
        artifacts: &[Artifact],
    ) {
        let paths = output.backend.run_paths(artifacts);
        let runners = modules_of
            .iter()
            .filter_map(|(name, module)| {
                paths
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, path)| (module.clone(), output.out_dir.join(path)))
            })
            .collect();
        let options = output
            .options
            .values
            .iter()
            .flat_map(|(key, values)| values.iter().map(move |value| (key.clone(), value.clone())))
            .collect();
        *self.built.borrow_mut() = Some(Built {
            #[cfg(feature = "wasm-backends")]
            backend: output.backend.pin(),
            modules,
            out_dir: output.out_dir.clone(),
            runners,
            launches: paths,
            options,
        });
    }
}
