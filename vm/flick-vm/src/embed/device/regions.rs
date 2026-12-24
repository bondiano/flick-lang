//! The regions of a board and the blocks programs hold in them.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::Problem;
use crate::embed::memory::Direction;
use crate::embed::value::EmbedValue;

/// Memory of a board that programs may take blocks of.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Region {
    pub name: String,
    pub bytes: usize,
    /// Every block starts at a multiple of this power of two.
    pub align: usize,
    pub read_only: bool,
    /// The devices that work with this region by themselves.
    pub transfers: Vec<Transfer>,
}

/// What a device needs of a block it reads from or writes to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Transfer {
    pub device: String,
    /// `Send` when the device reads the block, `Receive` when it fills it.
    pub direction: Direction,
    pub align: usize,
    pub max_bytes: usize,
}

/// The bytes of a region that blocks take.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Usage {
    pub live: usize,
    pub peak: usize,
    /// What the alignment of the live blocks left unused in front of them.
    pub padding: usize,
}

struct Request {
    region: String,
    bytes: usize,
    align: usize,
    device: Option<(String, Direction)>,
}

#[derive(Debug)]
struct Block {
    region: usize,
    start: usize,
    padding: usize,
    contents: Vec<u8>,
}

/// The memory of one board and the blocks a program holds in it. A copy is
/// the same memory, for the devices of the board.
#[derive(Debug, Clone)]
pub struct Memory(Rc<RefCell<Regions>>);

#[derive(Debug)]
struct Regions {
    all: Vec<(Region, Usage)>,
    blocks: BTreeMap<i32, Block>,
    next: i32,
}

impl Memory {
    /// `Err` names what is wrong with a region.
    pub fn new(regions: Vec<Region>) -> Result<Self, String> {
        let mut names = BTreeSet::new();
        for region in &regions {
            if !names.insert(&region.name) {
                return Err(format!("two regions have the name `{}`", region.name));
            }
            let mut aligns = region.transfers.iter().map(|rule| rule.align);
            if !region.align.is_power_of_two() || aligns.any(|align| !align.is_power_of_two()) {
                return Err(format!(
                    "an alignment of the region `{}` is not a power of two",
                    region.name
                ));
            }
        }
        Ok(Self(Rc::new(RefCell::new(Regions {
            all: (regions.into_iter())
                .map(|region| (region, Usage::default()))
                .collect(),
            blocks: BTreeMap::new(),
            next: 1,
        }))))
    }

    /// The bytes that blocks take in a region.
    #[must_use]
    pub fn usage(&self, region: &str) -> Option<Usage> {
        let regions = self.0.borrow();
        let mut all = regions.all.iter();
        all.find(|(it, _)| it.name == region)
            .map(|(_, usage)| *usage)
    }

    pub(crate) fn call(
        &self,
        function: &str,
        args: &[EmbedValue],
    ) -> Result<Result<EmbedValue, Problem>, String> {
        self.0.borrow_mut().call(function, args)
    }
}

impl Regions {
    /// Answers a function of [`super::MEMORY`]. `Err` when the arguments are
    /// not those of its type.
    fn call(
        &mut self,
        function: &str,
        args: &[EmbedValue],
    ) -> Result<Result<EmbedValue, Problem>, String> {
        let result = match (function, args) {
            ("take_block", [request]) => {
                let request = Request::read(request).ok_or("not a request for a block")?;
                request.and_then(|request| self.take(&request).map(EmbedValue::Int))
            }
            ("give_back_block", [EmbedValue::Int(number)]) => {
                self.give_back(*number);
                Ok(EmbedValue::Unit)
            }
            (
                "write_block",
                [
                    EmbedValue::Int(number),
                    EmbedValue::Int(at),
                    EmbedValue::Bytes(bytes),
                ],
            ) => self.write(*number, *at, bytes).map(|()| EmbedValue::Unit),
            (
                "read_block",
                [
                    EmbedValue::Int(number),
                    EmbedValue::Int(at),
                    EmbedValue::Int(n),
                ],
            ) => self.read(*number, *at, *n).map(EmbedValue::Bytes),
            _ => return Err(format!("`{function}` got arguments of another type")),
        };
        Ok(result)
    }

    fn take(&mut self, request: &Request) -> Result<i32, Problem> {
        let named = |(region, _): &(Region, Usage)| region.name == request.region;
        let index = (self.all.iter().position(named))
            .ok_or_else(|| Problem::Unsupported(format!("region {}", request.region)))?;
        let region = &self.all[index].0;
        if let Some((device, direction)) = &request.device {
            self.check_transfer(region, device, *direction, request)?;
        }
        let align = request.align.max(region.align);
        let (padding, start) = self
            .room(index, request.bytes, align)
            .ok_or_else(|| Problem::Exhausted(region.name.clone()))?;
        let number = self.next;
        self.next = number
            .checked_add(1)
            .ok_or_else(|| Problem::Exhausted("block numbers".into()))?;
        self.blocks.insert(
            number,
            Block {
                region: index,
                start,
                padding,
                contents: vec![0; request.bytes],
            },
        );
        let usage = &mut self.all[index].1;
        usage.live += request.bytes;
        usage.padding += padding;
        usage.peak = usage.peak.max(usage.live);
        Ok(number)
    }

    fn check_transfer(
        &self,
        region: &Region,
        device: &str,
        direction: Direction,
        request: &Request,
    ) -> Result<(), Problem> {
        let serves = |rule: &&Transfer| rule.device == device && rule.direction == direction;
        let Some(rule) = region.transfers.iter().find(serves) else {
            let mut elsewhere = self.all.iter().flat_map(|(other, _)| &other.transfers);
            return Err(if elsewhere.any(|rule| serves(&rule)) {
                Problem::Misplaced(region.name.clone())
            } else {
                Problem::Unsupported(format!("device {device}"))
            });
        };
        if !request.align.is_multiple_of(rule.align) {
            return Err(Problem::Misaligned(
                i32::try_from(rule.align).unwrap_or(i32::MAX),
            ));
        }
        if request.bytes > rule.max_bytes {
            return Err(Problem::Invalid(format!(
                "{device} moves at most {} bytes",
                rule.max_bytes
            )));
        }
        Ok(())
    }

    /// The first gap of a region with room for the block: the bytes left
    /// unused in front of it, and its start.
    fn room(&self, region: usize, bytes: usize, align: usize) -> Option<(usize, usize)> {
        let mut taken: Vec<(usize, usize)> = (self.blocks.values())
            .filter(|block| block.region == region)
            .map(|block| (block.start, block.start + block.contents.len()))
            .collect();
        let end = self.all[region].0.bytes;
        taken.push((end, end));
        taken.sort_unstable();
        let mut free = 0usize;
        for (start, next) in taken {
            let at = free.checked_next_multiple_of(align)?;
            if at.checked_add(bytes)? <= start {
                return Some((at - free, at));
            }
            free = next;
        }
        None
    }

    fn give_back(&mut self, number: i32) {
        if let Some(block) = self.blocks.remove(&number) {
            let usage = &mut self.all[block.region].1;
            usage.live -= block.contents.len();
            usage.padding -= block.padding;
        }
    }

    fn write(&mut self, number: i32, at: i32, bytes: &[u8]) -> Result<(), Problem> {
        let block = self.blocks.get_mut(&number).ok_or_else(gone)?;
        let region = &self.all[block.region].0;
        if region.read_only {
            return Err(Problem::Unsupported(format!(
                "{} is read-only",
                region.name
            )));
        }
        let start = usize::try_from(at).map_err(|_| outside())?;
        let place = start
            .checked_add(bytes.len())
            .and_then(|end| block.contents.get_mut(start..end))
            .ok_or_else(outside)?;
        place.copy_from_slice(bytes);
        Ok(())
    }

    fn read(&self, number: i32, at: i32, n: i32) -> Result<Vec<u8>, Problem> {
        let block = self.blocks.get(&number).ok_or_else(gone)?;
        let start = usize::try_from(at).map_err(|_| outside())?;
        let n = usize::try_from(n).map_err(|_| outside())?;
        let place = start
            .checked_add(n)
            .and_then(|end| block.contents.get(start..end));
        Ok(place.ok_or_else(outside)?.to_vec())
    }
}

fn outside() -> Problem {
    Problem::Invalid("outside of the block".into())
}

fn gone() -> Problem {
    Problem::Invalid("no such block".into())
}

impl Request {
    /// `None` when the value is not a `Device.Memory.Request`.
    fn read(value: &EmbedValue) -> Option<Result<Self, Problem>> {
        let EmbedValue::Record(fields) = value else {
            return None;
        };
        let (
            Some(EmbedValue::String(region)),
            Some(EmbedValue::Int(bytes)),
            Some(EmbedValue::Int(align)),
            Some(EmbedValue::Variant {
                tag,
                fields: used_by,
            }),
        ) = (
            fields.get("region"),
            fields.get("bytes"),
            fields.get("align"),
            fields.get("use"),
        )
        else {
            return None;
        };
        let device = match (tag.rsplit('.').next()?, used_by.as_slice()) {
            ("Program", []) => None,
            ("Send", [EmbedValue::String(device)]) => Some((device.clone(), Direction::Send)),
            ("Receive", [EmbedValue::String(device)]) => Some((device.clone(), Direction::Receive)),
            _ => return None,
        };
        let Some(bytes) = usize::try_from(*bytes).ok().filter(|&bytes| bytes > 0) else {
            return Some(Err(Problem::Invalid(
                "a block has at least one byte".into(),
            )));
        };
        let align = usize::try_from(*align).ok();
        let Some(align) = align.filter(|align| align.is_power_of_two()) else {
            return Some(Err(Problem::Invalid(
                "an alignment is a power of two".into(),
            )));
        };
        Some(Ok(Self {
            region: region.clone(),
            bytes,
            align,
            device,
        }))
    }
}
