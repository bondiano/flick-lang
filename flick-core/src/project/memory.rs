//! The memory a target has: its regions, what each of them holds, the limits
//! of each use and what the firmware already takes. The same resolved profile
//! serves a build, its report and a host that simulates the regions.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::ptr;

use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use toml::Spanned;

use super::Host;
use super::config::memory::{Access, Bytes, RawRegion, TargetMemory};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::{SourceMap, Span};

mod firmware;
mod fit;
mod measured;
#[cfg(test)]
mod tests;

pub use firmware::{Firmware, Section};
pub use fit::{Entry, Fit, Known};
pub use measured::Measured;

/// The version of the tables this compiler reads.
pub const VERSION: u32 = 1;

/// What a program and the VM that runs it keep in memory.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Use {
    /// The program as it is stored: an image, a module or an executable.
    Image,
    Bytecode,
    Constants,
    /// Buffers and tables reserved for the whole run.
    Static,
    Heap,
    Frames,
    Registers,
    Arguments,
    Scheduler,
    /// The stack of the host task that runs the program.
    TaskStack,
    Scratch,
    /// Buffers lent to devices.
    Buffers,
    /// What checking an image takes before the program starts.
    Verifier,
}

impl Use {
    pub const ALL: [Self; 13] = [
        Self::Image,
        Self::Bytecode,
        Self::Constants,
        Self::Static,
        Self::Heap,
        Self::Frames,
        Self::Registers,
        Self::Arguments,
        Self::Scheduler,
        Self::TaskStack,
        Self::Scratch,
        Self::Buffers,
        Self::Verifier,
    ];

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Image => "image",
            Self::Bytecode => "bytecode",
            Self::Constants => "constants",
            Self::Static => "static",
            Self::Heap => "heap",
            Self::Frames => "frames",
            Self::Registers => "registers",
            Self::Arguments => "arguments",
            Self::Scheduler => "scheduler",
            Self::TaskStack => "task-stack",
            Self::Scratch => "scratch",
            Self::Buffers => "buffers",
            Self::Verifier => "verifier",
        }
    }

    /// Whether it is only read once the program is stored.
    const fn read_only(self) -> bool {
        matches!(self, Self::Image | Self::Bytecode | Self::Constants)
    }

    /// Whether it is given back before the program runs.
    #[must_use]
    pub const fn only_at_start(self) -> bool {
        matches!(self, Self::Verifier)
    }

    fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|it| it.name() == name)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Region {
    pub name: String,
    pub size: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub origin: Option<u64>,
    pub read_only: bool,
    pub align: u64,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub features: Vec<String>,
    /// What the host keeps for itself.
    pub reserve: u64,
    /// The region this one is another view of: the same bytes.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub alias_of: Option<String>,
}

/// The resolved memory of a target.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Profile {
    pub version: u32,
    pub regions: Vec<Region>,
    /// The region of each use that has one.
    pub uses: BTreeMap<Use, String>,
    pub limits: BTreeMap<Use, u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub firmware: Option<Firmware>,
    /// Says nothing about the target, so it is no part of the identity.
    #[serde(skip)]
    pub measured: Option<Measured>,
}

impl Profile {
    /// The memory `[target.<name>]` of the project at `root` describes,
    /// `None` when it describes none.
    pub fn resolve(
        host: &dyn Host,
        sources: &mut SourceMap,
        root: &Path,
        own: &TargetMemory,
    ) -> Result<Self, Vec<Diagnostic>> {
        let board = match &own.memory.board {
            Some(path) => Some(read_board(host, sources, root, own, path).map_err(|d| vec![d])?),
            None => None,
        };
        let mut problems = Vec::new();
        let layers: Vec<&TargetMemory> = board
            .as_ref()
            .map(|(b, _)| b)
            .into_iter()
            .chain([own])
            .collect();
        for layer in &layers {
            check_version(layer, &mut problems);
        }
        let regions = match &board {
            Some((board, _)) => {
                if let Some((name, _)) = own.memory.regions.first_key_value() {
                    problems.push(
                        invalid(own, name, "the board describes the regions; a project only places uses in them and lowers limits")
                            .with_related(own.span(own.memory.board.as_ref().expect("a board")), "the board is named here"),
                    );
                }
                regions(board, &mut problems)
            }
            None => regions(own, &mut problems),
        };
        if !problems.is_empty() {
            return Err(problems); // the uses would name regions that are missing for this reason
        }
        let mut uses = BTreeMap::new();
        let mut limits = BTreeMap::new();
        for layer in &layers {
            place_uses(layer, &regions, &mut uses, &mut problems);
            set_limits(layer, &mut limits, &mut problems);
        }
        let firmware = layers.iter().rev().find_map(|layer| {
            let path = layer.memory.firmware.as_ref()?;
            let base = match &board {
                Some((b, dir)) if ptr::eq(b, *layer) => dir.clone(),
                _ => root.to_owned(),
            };
            Some(
                Firmware::read(host, &base.join(path.get_ref()), &regions)
                    .map_err(|why| problems.push(invalid(layer, path, why)))
                    .ok(),
            )
        });
        let measured = own.memory.measured.as_ref().and_then(|path| {
            Measured::read(host, &root.join(path.get_ref()))
                .map_err(|why| problems.push(invalid(own, path, why)))
                .ok()
        });
        if !problems.is_empty() {
            return Err(problems);
        }
        Ok(Self {
            measured,
            version: VERSION,
            regions,
            uses,
            limits: limits
                .into_iter()
                .map(|(it, (_, bytes))| (it, bytes))
                .collect(),
            firmware: firmware.flatten(),
        })
    }

    /// Names everything the profile says: two builds with one identity were
    /// planned for the same memory.
    #[must_use]
    pub fn identity(&self) -> String {
        let text = serde_json::to_vec(self).expect("a profile is plain data");
        Sha256::digest(text)
            .iter()
            .fold(String::new(), |mut hex, byte| {
                write!(hex, "{byte:02x}").expect("a string");
                hex
            })
    }

    #[must_use]
    pub fn region(&self, name: &str) -> Option<&Region> {
        self.regions.iter().find(|region| region.name == name)
    }

    /// The region whose bytes `name` is: itself unless it is another view.
    #[must_use]
    pub fn backing<'a>(&'a self, name: &'a str) -> &'a str {
        (self.region(name))
            .and_then(|region| region.alias_of.as_deref())
            .unwrap_or(name)
    }
}

fn invalid<T>(at: &TargetMemory, place: &Spanned<T>, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(codes::P072, message, at.span(place))
}

fn read_board(
    host: &dyn Host,
    sources: &mut SourceMap,
    root: &Path,
    own: &TargetMemory,
    path: &Spanned<String>,
) -> Result<(TargetMemory, PathBuf), Diagnostic> {
    let file = root.join(path.get_ref());
    let text = host
        .read(&file)
        .map_err(|error| error.to_string())
        .and_then(|bytes| String::from_utf8(bytes).map_err(|_| "it is not UTF-8 text".to_owned()));
    let text = text.map_err(|why| {
        invalid(
            own,
            path,
            format!("the board file `{}` cannot be read: {why}", path.get_ref()),
        )
    })?;
    let id = sources.add(host.display(&file), text.clone());
    let board = TargetMemory::board(id, &text)?;
    if let Some(nested) = &board.memory.board {
        return Err(invalid(&board, nested, "a board file names no other board"));
    }
    Ok((board, file.parent().unwrap_or(root).to_owned()))
}

fn check_version(layer: &TargetMemory, problems: &mut Vec<Diagnostic>) {
    if let Some(version) = &layer.memory.version
        && *version.get_ref() != VERSION
    {
        problems.push(invalid(
            layer,
            version,
            format!("this compiler reads version {VERSION} of the memory profile"),
        ));
    }
}

fn regions(layer: &TargetMemory, problems: &mut Vec<Diagnostic>) -> Vec<Region> {
    let written = &layer.memory.regions;
    let mut regions: Vec<Region> = Vec::new();
    for (name, raw) in written {
        match region(layer, name.get_ref(), raw.get_ref()) {
            Ok(region) => regions.push(region),
            Err(problem) => problems.push(problem),
        }
    }
    for (name, raw) in written {
        let Some(base) = &raw.get_ref().alias_of else {
            continue;
        };
        let of = regions.iter().find(|r| r.name == *base.get_ref());
        let size = raw.get_ref().size.get_ref().0;
        let why = match of {
            // written, but refused above
            None if written.keys().any(|name| name.get_ref() == base.get_ref()) => continue,
            None => format!("no region is called `{}`", base.get_ref()),
            Some(of) if of.alias_of.is_some() || of.name == *name.get_ref() => {
                format!("`{}` is a view itself", of.name)
            }
            Some(of) if of.size < size => {
                format!("`{}` has only {} bytes", of.name, of.size)
            }
            Some(_) => continue,
        };
        problems.push(invalid(layer, base, why));
    }
    for (at, (name, _)) in written.iter().enumerate() {
        for (other, _) in written.iter().take(at) {
            let find = |n: &Spanned<String>| regions.iter().find(|r| r.name == *n.get_ref());
            if let (Some(a), Some(b)) = (find(name), find(other))
                && overlap(a, b)
            {
                problems.push(
                    invalid(
                        layer,
                        name,
                        format!("the regions `{}` and `{}` overlap", b.name, a.name),
                    )
                    .with_related(layer.span(other), "the other region"),
                );
            }
        }
    }
    regions
}

fn region(layer: &TargetMemory, name: &str, raw: &RawRegion) -> Result<Region, Diagnostic> {
    let size = raw.size.get_ref().0;
    let refuse = |at: &Spanned<Bytes>, why: String| Err(invalid(layer, at, why));
    if size == 0 {
        return refuse(&raw.size, format!("the region `{name}` is empty"));
    }
    let align = raw.align.as_ref().map_or(1, |align| align.get_ref().0);
    if let Some(at) = &raw.align
        && !align.is_power_of_two()
    {
        return refuse(at, "an alignment is a power of two".to_owned());
    }
    if let Some(origin) = &raw.origin {
        let first = origin.get_ref().0;
        if first.checked_add(size).is_none() {
            return refuse(
                origin,
                format!("the region `{name}` ends past the last address"),
            );
        }
        if first % align != 0 {
            return refuse(origin, format!("the address is not aligned to {align}"));
        }
    }
    let reserve = raw
        .reserve
        .as_ref()
        .map_or(0, |reserve| reserve.get_ref().0);
    if let Some(at) = &raw.reserve
        && reserve > size
    {
        return refuse(
            at,
            format!("the host keeps {reserve} bytes of a region of {size}"),
        );
    }
    Ok(Region {
        name: name.to_owned(),
        size,
        origin: raw.origin.as_ref().map(|origin| origin.get_ref().0),
        read_only: raw.access == Access::ReadOnly,
        align,
        features: raw.features.clone(),
        reserve,
        alias_of: raw.alias_of.as_ref().map(|of| of.get_ref().clone()),
    })
}

/// Whether two regions that are not views of the same bytes share addresses.
fn overlap(a: &Region, b: &Region) -> bool {
    let views = a.alias_of.is_some() || b.alias_of.is_some();
    match (a.origin, b.origin) {
        (Some(x), Some(y)) => !views && x < y + b.size && y < x + a.size,
        _ => false,
    }
}

fn place_uses(
    layer: &TargetMemory,
    regions: &[Region],
    uses: &mut BTreeMap<Use, String>,
    problems: &mut Vec<Diagnostic>,
) {
    for (name, place) in &layer.memory.uses {
        let Some(it) = known_use(layer, name, problems) else {
            continue;
        };
        match regions
            .iter()
            .find(|region| region.name == *place.get_ref())
        {
            None => problems.push(invalid(
                layer,
                place,
                format!("no region is called `{}`", place.get_ref()),
            )),
            Some(region) if region.read_only && !it.read_only() => problems.push(invalid(
                layer,
                place,
                format!(
                    "`{}` is written while the program runs, and `{}` is read-only",
                    it.name(),
                    region.name
                ),
            )),
            Some(region) => {
                uses.insert(it, region.name.clone());
            }
        }
    }
}

type Limits = BTreeMap<Use, (Span, u64)>;

fn set_limits(layer: &TargetMemory, limits: &mut Limits, problems: &mut Vec<Diagnostic>) {
    for (name, limit) in &layer.limits {
        let Some(it) = known_use(layer, name, problems) else {
            continue;
        };
        let bytes = limit.get_ref().0;
        if let Some(&(span, most)) = limits.get(&it)
            && bytes > most
        {
            problems.push(
                invalid(
                    layer,
                    limit,
                    format!(
                        "the board allows {most} bytes for `{}`; a project can only lower that",
                        it.name()
                    ),
                )
                .with_related(span, "the limit of the board"),
            );
            continue;
        }
        limits.insert(it, (layer.span(limit), bytes));
    }
}

fn known_use(
    layer: &TargetMemory,
    name: &Spanned<String>,
    problems: &mut Vec<Diagnostic>,
) -> Option<Use> {
    let found = Use::named(name.get_ref());
    if found.is_none() {
        let known = Use::ALL.map(Use::name).join("`, `");
        problems.push(invalid(
            layer,
            name,
            format!(
                "`{}` is not a use of memory: one of `{known}`",
                name.get_ref()
            ),
        ));
    }
    found
}
