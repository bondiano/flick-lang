use super::*;
use std::cell::Cell;

#[repr(align(32))]
struct Block([u8; 64]);

struct Host {
    generation: Cell<u64>,
    ram: ByteRange<usize>,
    flash: ByteRange<usize>,
}

impl Profile for Host {
    fn generation(&self) -> u64 {
        self.generation.get()
    }

    fn location(&self, bytes: &[u8]) -> Option<Location> {
        let start = bytes.as_ptr().addr();
        let end = start.checked_add(bytes.len())?;
        if start >= self.ram.start && end <= self.ram.end {
            Some(Location::InternalRam)
        } else if start >= self.flash.start && end <= self.flash.end {
            Some(Location::ReadOnlyFlash)
        } else {
            None
        }
    }

    fn writable(&self, bytes: &[u8]) -> bool {
        self.location(bytes) == Some(Location::InternalRam) && bytes.len() != 13
    }

    fn permits(&self, bytes: &[u8], device: &str, direction: Direction) -> bool {
        self.location(bytes) == Some(Location::InternalRam)
            && bytes.len() == 32
            && device == "sensor"
            && direction == Direction::Receive
    }
}

fn addresses(block: &Block) -> ByteRange<usize> {
    let start = block.0.as_ptr().addr();
    start..start + block.0.len()
}

#[test]
fn transfer_checks_the_exact_slice_before_calling_the_device() -> Result<(), Error> {
    let mut ram = Block([9; 64]);
    let flash = Block([2; 64]);
    let host = Host {
        generation: Cell::new(1),
        ram: addresses(&ram),
        flash: addresses(&flash),
    };
    assert!(matches!(
        read::<ExternalRam>(&host, &ram.0),
        Err(Error::Location)
    ));
    assert!(matches!(
        write::<InternalRam>(&host, &mut [0; 32]),
        Err(Error::Location)
    ));
    let mut mapped = write::<InternalRam>(&host, &mut ram.0)?;
    assert!(matches!(mapped.slice_mut(0, 13), Err(Error::ReadOnly)));
    assert!(matches!(mapped.slice(1, usize::MAX), Err(Error::Bounds)));
    assert!(mapped.slice(64, 0)?.bytes()?.is_empty());
    assert_eq!(
        mapped
            .slice_mut(1, 32)?
            .receive::<32, _>("sensor", |_| panic!()),
        Err::<(), _>(Error::Alignment)
    );
    assert_eq!(
        mapped.slice(0, 32)?.send::<32, _>("sensor", |_| panic!()),
        Err::<(), _>(Error::Device)
    );
    assert_eq!(
        mapped.receive::<32, _>("sensor", |_| panic!()),
        Err::<(), _>(Error::Device)
    );
    assert_eq!(
        mapped
            .slice_mut(32, 32)?
            .receive::<32, _>("other", |_| panic!()),
        Err::<(), _>(Error::Device)
    );
    assert_eq!(mapped.bytes()?, &[9; 64]);
    let mut tail = mapped.slice_mut(32, 32)?;
    tail.receive::<32, _>("sensor", |data| data.fill(7))?;
    assert_eq!(mapped.bytes()?[..32], [9; 32]);
    assert_eq!(mapped.bytes()?[32..], [7; 32]);
    host.generation.set(2);
    assert_eq!(mapped.bytes(), Err(Error::StaleProfile));
    assert!(matches!(mapped.slice(0, 1), Err(Error::StaleProfile)));
    assert_eq!(
        mapped.receive::<32, _>("sensor", |_| panic!()),
        Err::<(), _>(Error::StaleProfile)
    );
    Ok(())
}

#[test]
fn explicit_copy_requires_a_fresh_writable_destination() -> Result<(), Error> {
    let mut ram = Block([0; 64]);
    let mut flash = Block([3; 64]);
    let host = Host {
        generation: Cell::new(1),
        ram: addresses(&ram),
        flash: addresses(&flash),
    };
    assert!(matches!(
        write::<InternalRam>(&host, &mut flash.0),
        Err(Error::Location)
    ));
    let source = read::<ReadOnlyFlash>(&host, &flash.0)?;
    assert_eq!(
        source.send::<32, _>("sensor", |_| panic!()),
        Err::<(), _>(Error::Device)
    );
    assert!(matches!(
        source.copy_into::<ExternalRam>(&mut ram.0),
        Err(Error::Location)
    ));
    assert!(matches!(
        source.copy_into::<InternalRam>(&mut ram.0[..63]),
        Err(Error::Bounds)
    ));
    assert_eq!(ram.0, [0; 64]);
    let mut dest = source.copy_into::<InternalRam>(&mut ram.0)?;
    assert_eq!(dest.bytes()?, &[3; 64]);
    dest.slice_mut(0, 32)?
        .receive::<32, _>("sensor", |data| data.fill(8))?;
    assert_eq!(source.bytes()?, &[3; 64]);
    assert_eq!(ram.0[..32], [8; 32]);
    Ok(())
}
