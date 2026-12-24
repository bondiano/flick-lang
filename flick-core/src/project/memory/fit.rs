//! Whether what is known of a program fits the regions of a profile.

use std::collections::BTreeMap;

use serde::Serialize;

use super::{Profile, Use};

/// The exact sizes a build knows of its own output.
pub type Known = BTreeMap<Use, u64>;

/// Something that takes bytes of a region.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Entry {
    pub name: String,
    pub bytes: u64,
    /// Where the number comes from.
    pub from: Source,
    /// Whether it is given back before the program runs.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub only_at_start: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Source {
    /// Measured in the built output.
    Exact,
    /// Set in the profile.
    Limit,
    /// The manifest or the link map of the firmware.
    Firmware,
    /// `reserve` of the region.
    Reserve,
}

/// A region of physical memory and all that is planned for it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Fit {
    pub region: String,
    pub capacity: u64,
    pub entries: Vec<Entry>,
    /// What rounding up to the alignment of the region costs.
    pub padding: u64,
    /// Uses placed here without a limit or a known size.
    pub unknown: Vec<Use>,
    /// Everything together, as while the program starts.
    pub at_start: u64,
    /// Without what is given back before the program runs.
    pub running: u64,
}

impl Fit {
    /// The bytes nothing is planned for, when every size is known and fits.
    #[must_use]
    pub fn unassigned(&self) -> Option<u64> {
        self.unknown
            .is_empty()
            .then(|| self.capacity.checked_sub(self.at_start))
            .flatten()
    }

    /// How many bytes are missing.
    #[must_use]
    pub fn missing(&self) -> Option<u64> {
        self.at_start
            .checked_sub(self.capacity)
            .filter(|&bytes| bytes > 0)
    }

    fn add(&mut self, align: u64, entry: Entry) {
        let taken = entry
            .bytes
            .checked_next_multiple_of(align)
            .unwrap_or(u64::MAX);
        self.padding = self.padding.saturating_add(taken - entry.bytes);
        self.at_start = self.at_start.saturating_add(taken);
        if !entry.only_at_start {
            self.running = self.running.saturating_add(taken);
        }
        self.entries.push(entry);
    }
}

impl Profile {
    /// Every physical region with what is planned for it. A view counts
    /// towards the region it shows.
    #[must_use]
    pub fn fit(&self, known: &Known) -> Vec<Fit> {
        let physical = self
            .regions
            .iter()
            .filter(|region| region.alias_of.is_none());
        physical
            .map(|region| self.fill(&region.name, region.size, known))
            .collect()
    }

    /// The uses that take more than their limit: the use, what it takes and
    /// the limit.
    #[must_use]
    pub fn above_limit(&self, known: &Known) -> Vec<(Use, u64, u64)> {
        (known.iter())
            .filter_map(|(&it, &bytes)| Some((it, bytes, *self.limits.get(&it)?)))
            .filter(|(_, bytes, limit)| bytes > limit)
            .collect()
    }

    fn fill(&self, name: &str, capacity: u64, known: &Known) -> Fit {
        let mut fit = Fit {
            region: name.to_owned(),
            capacity,
            entries: Vec::new(),
            padding: 0,
            unknown: Vec::new(),
            at_start: 0,
            running: 0,
        };
        for region in self
            .regions
            .iter()
            .filter(|r| self.backing(&r.name) == name)
        {
            let entry = |name: String, bytes, from| Entry {
                name,
                bytes,
                from,
                only_at_start: false,
            };
            if region.reserve > 0 {
                fit.add(
                    1,
                    entry(
                        format!("{} (reserved)", region.name),
                        region.reserve,
                        Source::Reserve,
                    ),
                );
            }
            for section in self.firmware.iter().flat_map(|firmware| &firmware.sections) {
                if section.region == region.name {
                    fit.add(
                        1,
                        entry(section.name.clone(), section.bytes, Source::Firmware),
                    );
                }
                if section.load.as_ref() == Some(&region.name) {
                    let copy = format!("{} (initial values)", section.name);
                    fit.add(1, entry(copy, section.bytes, Source::Firmware));
                }
            }
            for &it in self
                .uses
                .iter()
                .filter(|(_, place)| **place == region.name)
                .map(|(it, _)| it)
            {
                // a limit is taken whole, whatever the program needs of it
                let size = (self.limits.get(&it).map(|&bytes| (bytes, Source::Limit)))
                    .or_else(|| known.get(&it).map(|&bytes| (bytes, Source::Exact)));
                match size {
                    Some((bytes, from)) => fit.add(
                        region.align,
                        Entry {
                            name: it.name().to_owned(),
                            bytes,
                            from,
                            only_at_start: it.only_at_start(),
                        },
                    ),
                    None => fit.unknown.push(it),
                }
            }
        }
        fit
    }
}
