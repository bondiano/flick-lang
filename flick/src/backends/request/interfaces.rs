//! Module interface side-input preparation and per-process built-in `.iface`
//! caching for backends that declare `flick.interface@0.1.0`.

use std::collections::HashSet;

use flick_backend::{InputKind, ModuleInput, ModuleRole};
use flick_core::codegen;
use flick_core::iface;
use flick_core::types;
use flick_core::world::PerWorld;

use super::Prepared;
use crate::commands::build::BuildPlan;

/// A built-in module's `.iface` document and SHA-256 digest, cached once per
/// process for backends that declare `flick.interface@0.1.0`.
pub(super) struct CachedBuiltinInterface {
    pub(super) module: String,
    pub(super) sha256: String,
    pub(super) bytes: Vec<u8>,
}

pub(super) fn builtin_interfaces(
    stages_by_class: bool,
) -> Result<&'static [CachedBuiltinInterface], String> {
    static CACHE: [PerWorld<Result<Vec<CachedBuiltinInterface>, String>>; 2] =
        [PerWorld::new(), PerWorld::new()];
    CACHE[usize::from(stages_by_class)]
        .get_or_init(|| {
            types::builtins_of(stages_by_class)
                .iter()
                .map(|interface| {
                    let bytes = iface::write_compact(interface)?.into_bytes();
                    let sha256 = flick_backend::sha256(&bytes);
                    Ok(CachedBuiltinInterface {
                        module: interface.module.clone(),
                        sha256,
                        bytes,
                    })
                })
                .collect()
        })
        .as_deref()
        .map_err(Clone::clone)
}

impl Prepared {
    /// Append reached built-in modules to the request, attaching cached `.iface`
    /// inputs only when the backend declares `flick.interface@0.1.0`.
    pub(super) fn append_builtin_modules(
        &mut self,
        builtins: &[&str],
        output: &BuildPlan,
        wants_interfaces: bool,
        seen: &mut HashSet<&str>,
    ) -> Result<(), String> {
        // Built-ins have explicit lowered bodies and the actual texts used
        // during lowering. They never alias the project's source identities.
        if wants_interfaces {
            for builtin in builtin_interfaces(output.stages_by_class)? {
                if !self.program.contains(&builtin.module) || !seen.insert(builtin.module.as_str())
                {
                    continue;
                }
                let input = self.input_hashed(
                    format!("interface/{}", builtin.module),
                    InputKind::Interface,
                    builtin.sha256.clone(),
                    builtin.bytes.clone(),
                );
                self.request.modules.push(ModuleInput {
                    name: builtin.module.clone(),
                    role: ModuleRole::Builtin,
                    package: None,
                    output: codegen::module_path(builtins, output.typescript, &builtin.module),
                    interface: Some(input),
                });
            }
        } else {
            for interface in types::builtins_of(output.stages_by_class) {
                if !self.program.contains(&interface.module)
                    || !seen.insert(interface.module.as_str())
                {
                    continue;
                }
                self.request.modules.push(ModuleInput {
                    name: interface.module.clone(),
                    role: ModuleRole::Builtin,
                    package: None,
                    output: codegen::module_path(builtins, output.typescript, &interface.module),
                    interface: None,
                });
            }
        }
        Ok(())
    }
}
