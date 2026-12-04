//! Package target bytes separately from the component that produced them.

use flick_backend::{Artifact, ArtifactKind, BuildRequest, BuildResult, Launch, LaunchKind};
use flick_ir::Program;

use super::world::World;
use super::{Result, abi, failure};

fn artifact(id: &str, path: &str, kind: ArtifactKind, bytes: Vec<u8>) -> Artifact {
    Artifact {
        id: id.into(),
        path: path.into(),
        kind,
        bytes,
    }
}

const LOADER: &str = r"export async function instantiate(source, imports = {}) {
    const bytes = source instanceof URL
        ? await (await fetch(source)).arrayBuffer()
        : source;
    if (bytes instanceof WebAssembly.Module) {
        return (await WebAssembly.instantiate(bytes, imports)).exports;
    }
    const { instance } = await WebAssembly.instantiate(bytes, imports);
    return instance.exports;
}
";

pub(super) fn generate(
    request: &BuildRequest,
    program: &Program,
    core: Vec<u8>,
    world: Option<&World>,
) -> Result<BuildResult> {
    let mut result = BuildResult {
        artifacts: Vec::new(),
        launches: Vec::new(),
        steps: Vec::new(),
        runtime_dependencies: Vec::new(),
        diagnostics: Vec::new(),
    };
    if let Some(world) = world {
        world.check(program, request)?;
        if world.wasi_command {
            let runtime = request.toolchains.iter().find(|t| t.id == "wasmtime");
            for entry in &request.entries {
                let bytes = abi::package(world, program, request, &core, Some(entry))?;
                let id = format!("command:{}", entry.name);
                let path = format!("{}.wasm", entry.name);
                result
                    .artifacts
                    .push(artifact(&id, &path, ArtifactKind::Executable, bytes));
                if let Some(runtime) = runtime {
                    result.launches.push(Launch {
                        name: entry.name.clone(),
                        kind: LaunchKind::Run,
                        artifact: id,
                        runtime: Some(runtime.clone()),
                        runtime_arguments: Vec::new(),
                        arguments: Vec::new(),
                        environment: Vec::new(),
                    });
                }
            }
        } else {
            let bytes = abi::package(world, program, request, &core, None)?;
            result.artifacts.push(artifact(
                "component",
                "component.wasm",
                ArtifactKind::Object,
                bytes,
            ));
        }
    } else {
        result.artifacts.push(artifact(
            "module",
            "program.wasm",
            ArtifactKind::Object,
            core,
        ));
        result.artifacts.push(artifact(
            "loader",
            "program.mjs",
            ArtifactKind::Source,
            LOADER.as_bytes().to_vec(),
        ));
        if request.target.environment.platform == "node" {
            let node = request.toolchains.iter().find(|t| t.id == "node");
            for entry in &request.entries {
                let name = format!("{}.{}", entry.symbol.module, entry.symbol.name);
                let key = serde_json::to_string(&name).map_err(|e| failure(e.to_string()))?;
                let launcher = format!(
                    "import {{ readFile }} from 'node:fs/promises';\nimport {{ instantiate }} from './program.mjs';\nconst api = await instantiate(await readFile(new URL('./program.wasm', import.meta.url)));\napi[{key}](0);\n"
                );
                let id = format!("launch:{}", entry.name);
                result.artifacts.push(artifact(
                    &id,
                    &format!("run-{}.mjs", entry.name),
                    ArtifactKind::Source,
                    launcher.into_bytes(),
                ));
                if let Some(node) = node {
                    result.launches.push(Launch {
                        name: entry.name.clone(),
                        kind: LaunchKind::Run,
                        artifact: id,
                        runtime: Some(node.clone()),
                        runtime_arguments: Vec::new(),
                        arguments: Vec::new(),
                        environment: Vec::new(),
                    });
                }
            }
        }
    }
    Ok(result)
}
