//! The regions of a board and the blocks programs hold in them.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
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

/// What happened to a block, for a host that watches its memory. A block is
/// always in the region its request names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Event {
    Taken {
        region: String,
        block: i32,
        bytes: usize,
        padding: usize,
    },
    Refused {
        region: String,
        bytes: usize,
        problem: Problem,
    },
    /// The program gave the block back while its device still works with it.
    Kept {
        region: String,
        block: i32,
    },
    Freed {
        region: String,
        block: i32,
    },
}

struct Request {
    region: String,
    bytes: usize,
    align: usize,
    device: Option<(String, Direction)>,
}

struct Block {
    region: usize,
    start: usize,
    padding: usize,
    contents: Vec<u8>,
    /// The device it was taken for.
    device: Option<(String, Direction)>,
    /// Whether the device works with it now.
    in_transfer: bool,
    /// Whether the program gave it back during a transfer.
    given_back: bool,
}

/// The memory of one board and the blocks a program holds in it. A copy is
/// the same memory, for the devices of the board.
#[derive(Clone)]
pub struct Memory(Rc<RefCell<Regions>>);

struct Regions {
    all: Vec<(Region, Usage)>,
    blocks: BTreeMap<i32, Block>,
    next: i32,
    listener: Option<Box<dyn FnMut(Event)>>,
}

impl fmt::Debug for Memory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let regions = self.0.borrow();
        f.debug_tuple("Memory").field(&regions.all).finish()
    }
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
            listener: None,
        }))))
    }

    /// Calls `listener` with everything that happens to a block. It must not
    /// use this memory.
    pub fn on_event(&self, listener: impl FnMut(Event) + 'static) {
        self.0.borrow_mut().listener = Some(Box::new(listener));
    }

    /// The bytes that blocks take in a region.
    #[must_use]
    pub fn usage(&self, region: &str) -> Option<Usage> {
        let regions = self.0.borrow();
        let mut all = regions.all.iter();
        all.find(|(it, _)| it.name == region)
            .map(|(_, usage)| *usage)
    }

    /// The device starts to work with a block that was taken for it, and gets
    /// its bytes. Until the end of the transfer the program can neither use
    /// the block nor take its place, also when it gives the block back.
    pub fn begin_transfer(
        &self,
        block: i32,
        device: &str,
        direction: Direction,
    ) -> Result<Vec<u8>, Problem> {
        let mut regions = self.0.borrow_mut();
        let block = regions.blocks.get_mut(&block).ok_or_else(gone)?;
        let mut taken_for = block.device.iter();
        if !taken_for.any(|(name, way)| name == device && *way == direction) {
            return Err(Problem::Invalid(format!(
                "the block was not taken for {device}"
            )));
        }
        if block.in_transfer {
            return Err(Problem::Busy);
        }
        block.in_transfer = true;
        Ok(block.contents.clone())
    }

    /// The device stopped. `received` is what it wrote to the start of the
    /// block. `false` when no transfer of this block was going on.
    pub fn end_transfer(&self, number: i32, received: &[u8]) -> bool {
        let mut regions = self.0.borrow_mut();
        let block = regions.blocks.get_mut(&number);
        let Some(block) = block.filter(|block| block.in_transfer) else {
            return false;
        };
        let size = received.len().min(block.contents.len());
        block.contents[..size].copy_from_slice(&received[..size]);
        block.in_transfer = false;
        if block.given_back {
            regions.free(number);
        }
        true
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
                request.and_then(|request| self.answer(&request).map(EmbedValue::Int))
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

    fn tell(&mut self, event: Event) {
        if let Some(listener) = &mut self.listener {
            listener(event);
        }
    }

    fn answer(&mut self, request: &Request) -> Result<i32, Problem> {
        let taken = self.take(request);
        let region = request.region.clone();
        let bytes = request.bytes;
        self.tell(match &taken {
            Ok(block) => Event::Taken {
                region,
                block: *block,
                bytes,
                padding: self.blocks[block].padding,
            },
            Err(problem) => Event::Refused {
                region,
                bytes,
                problem: problem.clone(),
            },
        });
        taken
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
                device: request.device.clone(),
                in_transfer: false,
                given_back: false,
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
        match self.blocks.get_mut(&number) {
            Some(block) if block.in_transfer => {
                block.given_back = true;
                let region = self.all[block.region].0.name.clone();
                self.tell(Event::Kept {
                    region,
                    block: number,
                });
            }
            _ => self.free(number),
        }
    }

    fn free(&mut self, number: i32) {
        if let Some(block) = self.blocks.remove(&number) {
            let (region, usage) = &mut self.all[block.region];
            usage.live -= block.contents.len();
            usage.padding -= block.padding;
            let region = region.name.clone();
            self.tell(Event::Freed {
                region,
                block: number,
            });
        }
    }

    fn write(&mut self, number: i32, at: i32, bytes: &[u8]) -> Result<(), Problem> {
        let block = self.blocks.get_mut(&number).ok_or_else(gone)?;
        if block.in_transfer {
            return Err(Problem::Busy);
        }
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
        if block.in_transfer {
            return Err(Problem::Busy);
        }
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
