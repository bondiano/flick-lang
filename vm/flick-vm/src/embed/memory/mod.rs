//! Synchronous host mappings over initialized byte ranges. A profile is the
//! trusted authority for both the location and peripheral permissions. A
//! mapping borrows its owner and never turns a guest type name into an address.
//!
//! ```compile_fail
//! use flick_vm::embed::memory::{self, Profile, ReadOnlyFlash};
//! fn invalid(host: &dyn Profile, bytes: &mut [u8]) {
//!     let _ = memory::write::<ReadOnlyFlash>(host, bytes);
//! }
//! ```

use std::marker::PhantomData;
use std::ops::Range as ByteRange;

#[cfg(test)]
mod tests;

/// Location of the backing payload, independent of how it was allocated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Location {
    Managed,
    LinearMemory,
    InternalRam,
    ExternalRam,
    ReadOnlyFlash,
}

/// The device reads from memory on send and writes to it on receive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Send,
    Receive,
}

/// A failed check occurs before calling the transfer callback or writing bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Bounds,
    Location,
    ReadOnly,
    Alignment,
    Device,
    StaleProfile,
}

/// A host must check the entire actual slice. Return `None` for an unknown or
/// mixed range. Change the generation whenever mappings or permissions change.
/// Keep the mapping stable until each synchronous callback returns.
pub trait Profile {
    fn generation(&self) -> u64;
    fn location(&self, bytes: &[u8]) -> Option<Location>;
    fn writable(&self, bytes: &[u8]) -> bool;
    fn permits(&self, bytes: &[u8], device: &str, direction: Direction) -> bool;
}

mod sealed {
    pub trait Place {}
}

/// Closed set of locations that a profile can certify.
pub trait Place: sealed::Place {
    const LOCATION: Location;
}

/// Locations eligible for a write after the host verifies this range.
pub trait Writable: Place {}

macro_rules! places {
    ($($name:ident),+) => {$(
        pub enum $name {}
        impl sealed::Place for $name {}
        impl Place for $name {
            const LOCATION: Location = Location::$name;
        }
    )+};
}

places!(
    Managed,
    LinearMemory,
    InternalRam,
    ExternalRam,
    ReadOnlyFlash
);
impl Writable for Managed {}
impl Writable for LinearMemory {}
impl Writable for InternalRam {}
impl Writable for ExternalRam {}

/// Checked location and lifetime. The slice type carries the access right.
/// Every subrange must qualify independently, including device direction.
pub struct Range<'p, L, B> {
    profile: &'p dyn Profile,
    generation: u64,
    backing: B,
    place: PhantomData<L>,
}

pub type Reader<'p, 'a, L> = Range<'p, L, &'a [u8]>;
pub type Writer<'p, 'a, L> = Range<'p, L, &'a mut [u8]>;

/// Validate a mapping without taking ownership of the source.
pub fn read<'p, 'a, L: Place>(
    profile: &'p dyn Profile,
    bytes: &'a [u8],
) -> Result<Reader<'p, 'a, L>, Error> {
    Range::new(profile, bytes)
}

/// Validate an exclusive mapping. A mutable host reference alone cannot
/// certify a writable memory class.
pub fn write<'p, 'a, L: Writable>(
    profile: &'p dyn Profile,
    bytes: &'a mut [u8],
) -> Result<Writer<'p, 'a, L>, Error> {
    let range = Range::new(profile, bytes)?;
    if !profile.writable(range.backing) {
        return Err(Error::ReadOnly);
    }
    Ok(range)
}

fn bounds(start: usize, len: usize) -> Result<ByteRange<usize>, Error> {
    Ok(start..start.checked_add(len).ok_or(Error::Bounds)?)
}

impl<'p, L: Place, B: AsRef<[u8]>> Range<'p, L, B> {
    fn new(profile: &'p dyn Profile, backing: B) -> Result<Self, Error> {
        let range = Self {
            profile,
            generation: profile.generation(),
            backing,
            place: PhantomData,
        };
        range.bytes()?;
        Ok(range)
    }

    /// Access only a current mapping, without exposing an address to Flick.
    pub fn bytes(&self) -> Result<&[u8], Error> {
        if self.profile.generation() != self.generation {
            return Err(Error::StaleProfile);
        }
        let bytes = self.backing.as_ref();
        if self.profile.location(bytes) != Some(L::LOCATION) {
            return Err(Error::Location);
        }
        Ok(bytes)
    }

    pub fn slice(&self, start: usize, len: usize) -> Result<Reader<'p, '_, L>, Error> {
        let bytes = self
            .bytes()?
            .get(bounds(start, len)?)
            .ok_or(Error::Bounds)?;
        read(self.profile, bytes)
    }

    /// An explicit copy validates the destination before the first write.
    pub fn copy_into<'a, D: Writable>(
        &self,
        dst: &'a mut [u8],
    ) -> Result<Writer<'p, 'a, D>, Error> {
        let src = self.bytes()?;
        if dst.len() != src.len() {
            return Err(Error::Bounds);
        }
        let target = write(self.profile, dst)?;
        target.backing.copy_from_slice(src);
        Ok(target)
    }

    fn direct<const ALIGN: usize>(&self, device: &str, direction: Direction) -> Result<(), Error> {
        let bytes = self.bytes()?;
        if !ALIGN.is_power_of_two() || !bytes.as_ptr().addr().is_multiple_of(ALIGN) {
            return Err(Error::Alignment);
        }
        if !self.profile.permits(bytes, device, direction) {
            return Err(Error::Device);
        }
        Ok(())
    }

    /// Lend the exact range synchronously. An incompatible request never copies.
    pub fn send<const ALIGN: usize, R>(
        &self,
        device: &str,
        callback: impl FnOnce(&[u8]) -> R,
    ) -> Result<R, Error> {
        self.direct::<ALIGN>(device, Direction::Send)?;
        Ok(callback(self.backing.as_ref()))
    }
}

impl<'p, L: Writable> Writer<'p, '_, L> {
    pub fn slice_mut(&mut self, start: usize, len: usize) -> Result<Writer<'p, '_, L>, Error> {
        self.bytes()?;
        let bytes = self
            .backing
            .get_mut(bounds(start, len)?)
            .ok_or(Error::Bounds)?;
        write(self.profile, bytes)
    }

    /// Exclusively lend a writable range for one synchronous device operation.
    pub fn receive<const ALIGN: usize, R>(
        &mut self,
        device: &str,
        callback: impl FnOnce(&mut [u8]) -> R,
    ) -> Result<R, Error> {
        self.direct::<ALIGN>(device, Direction::Receive)?;
        if !self.profile.writable(self.backing) {
            return Err(Error::ReadOnly);
        }
        Ok(callback(self.backing))
    }
}
