//! The compiler's embedded WIT contracts, including their shared command interface.

use anyhow::{Result, anyhow};
use wit_parser::{Resolve, SourceMap, UnresolvedPackageGroup, WorldId};

const PLUGIN: &[(&str, &str)] = &[
    (
        "plugin.wit",
        include_str!("../../../flick-plugin/wit/plugin.wit"),
    ),
    (
        "world.wit",
        include_str!("../../../flick-plugin/wit/world.wit"),
    ),
    (
        "written.wit",
        include_str!("../../../flick-plugin/wit/written.wit"),
    ),
    (
        "compiler.wit",
        include_str!("../../../flick-plugin/wit/compiler.wit"),
    ),
];
const BACKEND: &[(&str, &str)] = &[
    (
        "backend.wit",
        include_str!("../../../flick-backend/wit/backend.wit"),
    ),
    (
        "spans.wit",
        include_str!("../../../flick-backend/wit/spans.wit"),
    ),
];
const COMMAND: &[(&str, &str)] = &[(
    "command.wit",
    include_str!("../../../flick-backend/wit/deps/command/command.wit"),
)];

fn group(files: &[(&str, &str)]) -> Result<UnresolvedPackageGroup> {
    let mut group = SourceMap::default();
    for (name, source) in files {
        group.push_str(name, *source);
    }
    group
        .parse()
        .map_err(|(map, e)| anyhow!("{}", e.render(&map)))
}

/// Read a compiler plugin or backend world without filesystem access.
pub fn world(name: &str) -> Result<(Resolve, WorldId)> {
    let files = match name {
        "plugin" => PLUGIN,
        "backend" => BACKEND,
        _ => return Err(anyhow!("unknown compiler world {name}")),
    };
    let mut resolve = Resolve::default();
    let pkg = resolve.push_groups(group(files)?, vec![group(COMMAND)?])?;
    let id = resolve.select_world(&[pkg], Some(name))?;
    Ok((resolve, id))
}

/// Validate the binary's imports, exports and canonical types without running guest code.
pub fn validate_plugin(bytes: &[u8]) -> Result<()> {
    let (resolve, id) = world("plugin")?;
    wit_component::targets(&resolve, id, bytes, false)
}
