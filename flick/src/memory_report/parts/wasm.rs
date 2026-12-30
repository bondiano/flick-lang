//! The sections of a WebAssembly module, or of the modules in a component.

use super::{Figure, Quantity, exact};
use crate::memory_report::Basis;

const PAGE: u64 = 64 * 1024;

#[derive(Default)]
struct Sizes {
    code: u64,
    data: u64,
    names: u64,
    /// Pages of linear memory at the start, and at most.
    pages: u64,
    limit: Option<u64>,
}

pub(super) fn figures(bytes: &[u8]) -> Vec<Figure> {
    let mut sizes = Sizes::default();
    if sizes.read(bytes).is_none() {
        let why = "the module cannot be read";
        return vec![Figure::unknown("sections", Quantity::File, why)];
    }
    let rest = bytes.len() as u64 - sizes.code - sizes.data - sizes.names;
    let section = "sections of the module";
    let mut figures = vec![
        exact("code", Quantity::File, sizes.code, section),
        exact("data", Quantity::File, sizes.data, section),
        exact("names", Quantity::File, sizes.names, section),
        exact("other sections", Quantity::File, rest, section),
        exact(
            "linear memory at the start",
            Quantity::GuestMemory,
            sizes.pages.saturating_mul(PAGE),
            "declared by the module",
        ),
    ];
    figures.push(match sizes.limit {
        Some(pages) => Figure {
            name: "linear memory at most".into(),
            of: Quantity::GuestMemory,
            bytes: Some(pages.saturating_mul(PAGE)),
            basis: Basis::Limit,
            source: "declared by the module".into(),
        },
        None => Figure::unknown(
            "linear memory at most",
            Quantity::GuestMemory,
            "the module declares no maximum",
        ),
    });
    figures
}

impl Sizes {
    /// Adds the sections of `module`, `None` when it is malformed.
    fn read(&mut self, module: &[u8]) -> Option<()> {
        let component = match module.get(4..8)? {
            [1, 0, 0, 0] => false,
            [_, _, 1, 0] => true,
            _ => return None,
        };
        let mut rest = module.get(8..)?;
        while let Some((&id, after)) = rest.split_first() {
            rest = after;
            let size = usize::try_from(number(&mut rest)?).ok()?;
            let (section, after) = rest.split_at_checked(size)?;
            rest = after;
            let bytes = size as u64;
            match (component, id) {
                // a core module, or a component, inside a component
                (true, 1 | 4) => self.read(section)?,
                (_, 0) => self.names += bytes,
                (false, 5) => self.memories(section)?,
                (false, 10) => self.code += bytes,
                (false, 11) => self.data += bytes,
                _ => {}
            }
        }
        Some(())
    }

    fn memories(&mut self, mut section: &[u8]) -> Option<()> {
        for _ in 0..number(&mut section)? {
            let (flags, after) = section.split_first()?;
            section = after;
            self.pages = self.pages.saturating_add(number(&mut section)?);
            if flags & 1 != 0 {
                let most = number(&mut section)?;
                self.limit = Some(self.limit.unwrap_or(0).saturating_add(most));
            }
        }
        Some(())
    }
}

/// An unsigned LEB128 number at the start of `bytes`.
pub(super) fn number(bytes: &mut &[u8]) -> Option<u64> {
    let mut value = 0u64;
    for shift in (0..64).step_by(7) {
        let (&byte, rest) = bytes.split_first()?;
        *bytes = rest;
        value |= u64::from(byte & 0x7f).checked_shl(shift)?;
        if byte & 0x80 == 0 {
            return Some(value);
        }
    }
    None
}
