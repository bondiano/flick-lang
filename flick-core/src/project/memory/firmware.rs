//! What the firmware a program runs beside takes of each region: a manifest,
//! alone or with the link map it was made from.

use std::path::Path;

use serde::{Deserialize, Serialize};

use super::Region;
use crate::project::Host;

/// The version of the manifest this compiler reads.
const SCHEMA: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Firmware {
    pub name: String,
    /// What tells one build of the firmware from another.
    pub identity: String,
    pub sections: Vec<Section>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Section {
    pub name: String,
    /// The region it is in while the firmware runs.
    pub region: String,
    pub bytes: u64,
    /// The region that stores its initial values, when that is another one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub load: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct Manifest {
    schema: u32,
    name: String,
    identity: String,
    #[serde(default)]
    sections: Option<Vec<Section>>,
    /// The map GNU ld or LLD writes with `-Map` in the style of GNU, relative
    /// to the manifest.
    #[serde(default)]
    map: Option<String>,
}

impl Firmware {
    pub(super) fn read(host: &dyn Host, path: &Path, regions: &[Region]) -> Result<Self, String> {
        let text = text(host, path)?;
        let manifest: Manifest = serde_json::from_str(&text)
            .map_err(|error| format!("the firmware manifest is not valid: {error}"))?;
        if manifest.schema != SCHEMA {
            return Err(format!(
                "this compiler reads version {SCHEMA} of the firmware manifest, not {}",
                manifest.schema
            ));
        }
        let linked = match &manifest.map {
            Some(map) => {
                let map = path.parent().unwrap_or(Path::new("")).join(map);
                Some(linked_sections(&self::text(host, &map)?, regions)?)
            }
            None => None,
        };
        let sections = match (manifest.sections, linked) {
            (Some(sections), None) => sections,
            (None, Some(linked)) => linked,
            (Some(sections), Some(linked)) => {
                agree(&sections, &linked)?;
                sections
            }
            (None, None) => {
                return Err("the firmware manifest has neither `sections` nor a `map`".to_owned());
            }
        };
        for name in sections
            .iter()
            .flat_map(|s| [Some(&s.region), s.load.as_ref()])
            .flatten()
        {
            if !regions.iter().any(|region| region.name == *name) {
                return Err(format!(
                    "the firmware uses the region `{name}`, which the profile does not have"
                ));
            }
        }
        Ok(Self {
            name: manifest.name,
            identity: manifest.identity,
            sections,
        })
    }
}

pub(super) fn text(host: &dyn Host, path: &Path) -> Result<String, String> {
    let shown = host.display(path);
    let bytes = host
        .read(path)
        .map_err(|error| format!("`{shown}` cannot be read: {error}"))?;
    String::from_utf8(bytes).map_err(|_| format!("`{shown}` is not UTF-8 text"))
}

/// The manifest and the linker have to tell the same sizes.
fn agree(sections: &[Section], linked: &[Section]) -> Result<(), String> {
    for section in sections {
        match linked.iter().find(|other| other.name == section.name) {
            None => return Err(format!("the link map has no section `{}`", section.name)),
            Some(other) if other != section => {
                return Err(format!(
                    "the manifest puts {} bytes of `{}` in `{}`, the link map {} in `{}`",
                    section.bytes, section.name, section.region, other.bytes, other.region
                ));
            }
            Some(_) => {}
        }
    }
    match linked
        .iter()
        .find(|it| !sections.iter().any(|section| section.name == it.name))
    {
        Some(missing) => Err(format!(
            "the manifest leaves out the section `{}`",
            missing.name
        )),
        None => Ok(()),
    }
}

/// The output sections of a link map that take memory: a name at the start of
/// a line, its address and size, on the next line when the name is long, and
/// the load address of what is copied at the start.
fn linked_sections(map: &str, regions: &[Region]) -> Result<Vec<Section>, String> {
    let at = |address: u64| {
        let holds = |region: &&Region| {
            region
                .origin
                .is_some_and(|first| address >= first && address - first < region.size)
        };
        regions.iter().find(holds).map(|region| region.name.clone())
    };
    let hex = |word: &str| u64::from_str_radix(word.strip_prefix("0x")?, 16).ok();
    let body = map
        .split_once("Linker script and memory map")
        .map_or(map, |(_, body)| body);
    let mut lines = body.lines().peekable();
    let mut sections = Vec::new();
    while let Some(line) = lines.next() {
        if !line.starts_with(['.', '_']) {
            continue;
        }
        let mut words: Vec<&str> = line.split_whitespace().collect();
        if words.len() == 1
            && let Some(next) = lines.next_if(|next| next.trim_start().starts_with("0x"))
        {
            words.extend(next.split_whitespace());
        }
        let [name, address, size, rest @ ..] = &words[..] else {
            continue;
        };
        let (Some(address), Some(bytes)) = (hex(address), hex(size)) else {
            continue;
        };
        // debug information has no address and takes no memory
        if bytes == 0 || address == 0 {
            continue;
        }
        let region = at(address).ok_or_else(|| {
            format!("the section `{name}` at {address:#x} is in no region with an `origin`")
        })?;
        let load = match rest {
            ["load", "address", from] => hex(from).and_then(at).filter(|from| *from != region),
            _ => None,
        };
        sections.push(Section {
            name: (*name).to_owned(),
            region,
            bytes,
            load,
        });
    }
    if sections.is_empty() {
        return Err("the link map names no section that takes memory".to_owned());
    }
    Ok(sections)
}
