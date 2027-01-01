//! Arenas, buffer pools and static areas of `native/wasm32`, in a core module
//! and behind WIT: values, bounds, what they reserve and what they give back.

use std::fs::read_to_string;
use std::path::PathBuf;

use wasmtime::component::{Component, Linker};
use wasmtime::{Engine, Instance, Module, Store, StoreLimits, StoreLimitsBuilder, Trap};

use super::super::common::{flick_in, project};
use super::{NATIVE_TOOLS, require_llvm_tools};

pub(super) const PAGE: usize = 65536;

/// What each export answers. The VM answers the same.
const ANSWERS: [(&str, i32, i32); 32] = [
    // exact fit, one byte short, no room for a slot, no budget
    ("Slots.fits", 40, 70023),
    ("Slots.fits", 39, 21020),
    ("Slots.fits", 20, 21001),
    ("Slots.fits", 18, 19018),
    ("Slots.fits", 0, -9),
    // the third lease of two slots
    ("Slots.third", 2, 220),
    ("Slots.third", 1, 110),
    ("Slots.third", 0, -8),
    // UInt8, UInt16, Int and Float32 between two other buffers
    ("Slots.layouts", 0, 655),
    ("Slots.layouts", 1, 185_535),
    ("Slots.layouts", 2, -1_073_741_828),
    ("Slots.layouts", 3, -5),
    ("Slots.nested", 3, 70057),
    ("Slots.reclaimed", 0, 12),
    ("Slots.reclaimed", 4, 502),
    ("Ranges.views", 0, 3),
    ("Ranges.views", 5, 102),
    ("Ranges.views", 6, -1),
    ("Ranges.views", -1, -1),
    ("Ranges.copies", 4, 20),
    ("Ranges.copies", 3, -5),
    ("Ranges.placements", 4, 1012),
    ("Ranges.caught", 0, 1),
    ("Ranges.caught", 7, 71),
    ("Ranges.rounds", 200, 598),
    // finalizers see every slot on loan, then how the scope ended: 8 well, 9 with an error
    ("Scopes.closes", 0, 3833),
    ("Scopes.closes", 1, 1913),
    ("Scopes.turns", 20, 40),
    // far more turns than a stack has room for
    ("Loops.typed", 160_000, 10_000),
    ("Loops.generic", 160_000, 10_000),
    ("Loops.linear", 1000, 1000),
    ("Loops.linear", 0, -9),
];

pub(super) fn storage_project(
    name: &str,
    environment: &str,
    target: &str,
    extra: &[&str],
) -> PathBuf {
    let dir = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/backends/llvm_wasm_migration/storage"
    );
    let std_path = concat!(env!("CARGO_MANIFEST_DIR"), "/../packages/std");
    let manifest = format!(
        "schema-version = 1\n[project]\nkind = \"lib\"\n\
         [dependencies]\nstd = {{ path = \"{std_path}\" }}\n\
         [build]\nenvironment = \"native/{environment}\"\n\
         [target.native]\n{target}\n{NATIVE_TOOLS}"
    );
    let files: Vec<(String, String)> = [
        "src/Slots.fl",
        "src/Ranges.fl",
        "src/Loops.fl",
        "src/Scopes.fl",
    ]
    .iter()
    .chain(extra)
    .map(|path| {
        let from = format!("{dir}/{}", path.trim_start_matches("src/"));
        let text = read_to_string(&from).unwrap_or_else(|e| panic!("{from}: {e}"));
        ((*path).to_owned(), text)
    })
    .chain([("flick.toml".to_owned(), manifest)])
    .collect();
    let files: Vec<(&str, &str)> = files.iter().map(|(p, t)| (&**p, &**t)).collect();
    project(name, &files)
}

pub(super) fn build(root: &PathBuf, profile: &str) {
    let out = flick_in(root, &["build", "--offline", "--profile", profile]);
    assert!(
        out.status.success(),
        "{profile}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// An instance whose memory may have at most `limit` bytes.
pub(super) struct Guest {
    store: Store<StoreLimits>,
    instance: Instance,
}

impl Guest {
    pub(super) fn new(engine: &Engine, module: &Module, limit: usize) -> wasmtime::Result<Self> {
        let limits = StoreLimitsBuilder::new().memory_size(limit).build();
        let mut store = Store::new(engine, limits);
        store.limiter(|limits| limits);
        let instance = Instance::new(&mut store, module, &[])?;
        Ok(Self { store, instance })
    }

    pub(super) fn call(&mut self, name: &str, n: i32) -> wasmtime::Result<i32> {
        let run = (self.instance).get_typed_func::<i32, i32>(&mut self.store, name)?;
        run.call(&mut self.store, n)
    }

    pub(super) fn counter(&mut self, name: &str) -> i32 {
        let read = (self.instance)
            .get_typed_func::<(), i32>(&mut self.store, name)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        read.call(&mut self.store, ()).expect("a counter")
    }

    /// Objects, their bytes, reserved payload and records, all of them live.
    fn live(&mut self) -> [i32; 4] {
        [
            "flick_heap_live_objects",
            "flick_heap_live_bytes",
            "flick_storage_payload_bytes",
            "flick_storage_record_bytes",
        ]
        .map(|name| self.counter(name))
    }

    pub(super) fn pages(&mut self) -> u64 {
        let memory = (self.instance).get_memory(&mut self.store, "memory");
        memory.expect("a memory").size(&self.store)
    }
}

#[test]
fn storage_in_linear_memory_keeps_to_its_bounds_and_gives_everything_back() -> wasmtime::Result<()>
{
    if !require_llvm_tools() {
        return Ok(());
    }
    let root = storage_project("wasm32_storage", "wasm32-node", "wasm-cabi = true", &[]);
    let engine = Engine::default();
    for profile in ["debug", "release"] {
        build(&root, profile);
        let module = Module::from_file(&engine, root.join("dist/module.wasm"))?;

        let mut guest = Guest::new(&engine, &module, 4 * PAGE)?;
        let initial = guest.pages();
        for (name, n, expected) in ANSWERS {
            assert_eq!(guest.call(name, n)?, expected, "{profile} {name} {n}");
            assert_eq!(guest.live(), [0; 4], "{profile} {name} {n}");
        }
        // no answer above needed another page
        assert_eq!(guest.pages(), initial, "{profile}");
        assert_eq!(guest.counter("flick_memory_grown_pages"), 0, "{profile}");

        reserves_what_it_says(&mut guest, profile)?;
        refuses_what_does_not_fit(&mut guest, profile)?;
        areas_belong_to_their_instance(&engine, &module, profile)?;
        repeats_without_growth(&engine, &module, profile)?;
        refuses_an_arena_whose_record_does_not_fit(&engine, &module, profile)?;
        stops_a_deep_stack_above_nothing(&engine, &module, profile)?;
    }
    // the optimized build of the last turn, as this writes 4 GiB
    let module = Module::from_file(&engine, root.join("dist/module.wasm"))?;
    uses_the_largest_block_again(&engine, &module)
}

/// Twice a block of 2 GiB is more than an address can say.
fn uses_the_largest_block_again(engine: &Engine, module: &Module) -> wasmtime::Result<()> {
    let mut guest = Guest::new(engine, module, 3 << 30)?;
    for _ in 0..2 {
        assert_eq!(guest.call("Loops.linear", i32::MAX)?, i32::MAX);
    }
    Ok(())
}

fn reserves_what_it_says(guest: &mut Guest, profile: &str) -> wasmtime::Result<()> {
    let grown = |guest: &mut Guest| u64::try_from(guest.counter("flick_memory_grown_pages"));
    let initial = guest.pages();
    assert_eq!(guest.call("Loops.linear", 100_000)?, 100_000, "{profile}");
    let payload = guest.counter("flick_storage_payload_peak_bytes");
    assert_eq!(payload, 100_000, "{profile}");
    let pages = guest.pages();
    assert!(pages > initial, "{profile}: 100,000 bytes need a page");
    assert_eq!(grown(guest)?, pages - initial, "{profile}");
    // the block went back, so the next one takes its place
    assert_eq!(guest.call("Loops.linear", 100_000)?, 100_000, "{profile}");
    assert_eq!(guest.pages(), pages, "{profile}");
    Ok(())
}

/// A budget the memory cannot hold is refused before anything changes.
fn refuses_what_does_not_fit(guest: &mut Guest, profile: &str) -> wasmtime::Result<()> {
    let before = (guest.pages(), guest.live());
    for bytes in [300_000, i32::MAX] {
        assert_eq!(guest.call("Loops.linear", bytes)?, -1, "{profile} {bytes}");
        assert_eq!((guest.pages(), guest.live()), before, "{profile} {bytes}");
    }
    assert_eq!(guest.call("Slots.fits", 40)?, 70023, "{profile}");
    Ok(())
}

fn areas_belong_to_their_instance(
    engine: &Engine,
    module: &Module,
    profile: &str,
) -> wasmtime::Result<()> {
    let mut first = Guest::new(engine, module, 4 * PAGE)?;
    let mut second = Guest::new(engine, module, 4 * PAGE)?;
    assert_eq!(first.call("Slots.keeps", 5)?, 21, "{profile}");
    assert_eq!(second.call("Slots.keeps", 1)?, 21, "{profile}");
    let area = first.live();
    assert_eq!(first.call("Slots.keeps", 6)?, 19, "{profile}");
    assert_eq!(second.call("Slots.keeps", 1)?, 15, "{profile}");
    // the area stays reserved, once
    assert_eq!(first.live(), area, "{profile}");
    assert_eq!(second.live(), area, "{profile}");
    // arenas and pools that close leave it alone
    assert_eq!(first.call("Slots.nested", 3)?, 70057, "{profile}");
    assert_eq!(first.call("Slots.keeps", 0)?, 20, "{profile}");
    Ok(())
}

/// More turns over a buffer cost no allocation, and more calls no page.
fn repeats_without_growth(engine: &Engine, module: &Module, profile: &str) -> wasmtime::Result<()> {
    let mut guest = Guest::new(engine, module, 4 * PAGE)?;
    for name in ["Loops.typed", "Loops.generic"] {
        let mut cost = |turns| -> wasmtime::Result<i32> {
            let before = guest.counter("flick_heap_allocations");
            guest.call(name, turns)?;
            Ok(guest.counter("flick_heap_allocations") - before)
        };
        assert_eq!(cost(16)?, cost(16_000)?, "{profile} {name}");
    }
    let (pages, records) = (
        guest.pages(),
        guest.counter("flick_storage_record_peak_bytes"),
    );
    // a budget of 96 bytes: sixteen numbers and two slot records
    let payload = guest.counter("flick_storage_payload_peak_bytes");
    assert_eq!(payload, 96, "{profile}");
    for _ in 0..1000 {
        guest.call("Loops.typed", 16)?;
    }
    assert_eq!(guest.pages(), pages, "{profile}");
    // a scope that borrows one slot again and again returns it with one record
    guest.call("Ranges.rounds", 20)?;
    let few = guest.counter("flick_storage_record_peak_bytes");
    guest.call("Ranges.rounds", 200)?;
    let many = guest.counter("flick_storage_record_peak_bytes");
    assert_eq!((few, many), (records, records), "{profile}");
    // and so do two scopes that take turns
    guest.call("Scopes.turns", 20)?;
    let few = guest.counter("flick_storage_record_peak_bytes");
    guest.call("Scopes.turns", 200)?;
    let many = guest.counter("flick_storage_record_peak_bytes");
    assert_eq!(few, many, "{profile}");
    Ok(())
}

/// Around the largest block there is room for, its record or its finalizer may
/// be what does not fit. That is a refusal too.
fn refuses_an_arena_whose_record_does_not_fit(
    engine: &Engine,
    module: &Module,
    profile: &str,
) -> wasmtime::Result<()> {
    let guest = || Guest::new(engine, module, 4 * PAGE);
    let (mut fits, mut refused) = (1, 300_000);
    while refused - fits > 1 {
        let bytes = i32::midpoint(fits, refused);
        match guest()?.call("Loops.linear", bytes) {
            Ok(got) if got == bytes => fits = bytes,
            _ => refused = bytes,
        }
    }
    for bytes in (fits - 64..fits + 512).step_by(8) {
        let mut guest = guest()?;
        let got = guest.call("Loops.linear", bytes)?;
        assert_eq!(got, if bytes <= fits { bytes } else { -1 }, "{profile}");
        assert_eq!(guest.live(), [0; 4], "{profile} {bytes}");
    }
    Ok(())
}

/// A recursion too deep for the stack stops the instance before it reaches data.
fn stops_a_deep_stack_above_nothing(
    engine: &Engine,
    module: &Module,
    profile: &str,
) -> wasmtime::Result<()> {
    let mut guest = Guest::new(engine, module, 4 * PAGE)?;
    assert_eq!(guest.call("Scopes.deep", 10)?, 10, "{profile}");
    assert_eq!(guest.call("Scopes.literal", 2)?, 50, "{profile}");
    let literal: Vec<u8> = "a text no frame may reach"
        .encode_utf16()
        .flat_map(u16::to_le_bytes)
        .collect();
    let memory = (guest.instance).get_memory(&mut guest.store, "memory");
    let memory = memory.expect("a memory");
    let found = |guest: &Guest| {
        let data = memory.data(&guest.store);
        data.windows(literal.len())
            .position(|bytes| bytes == literal)
    };
    let at = found(&guest);
    assert!(at.is_some(), "{profile}: the text is in the module");
    let trap = guest.call("Scopes.deep", 100_000).expect_err("a trap");
    let trap = trap.downcast_ref::<Trap>();
    assert_eq!(trap, Some(&Trap::MemoryOutOfBounds), "{profile}");
    assert_eq!(found(&guest), at, "{profile}");
    Ok(())
}

#[test]
fn storage_in_linear_memory_works_between_wit_frames() -> wasmtime::Result<()> {
    if !require_llvm_tools() {
        return Ok(());
    }
    let root = storage_project(
        "wasm32_storage_wit",
        "wasm32-component",
        "wit = \"storage.wit\"",
        &["src/Frames.fl", "storage.wit"],
    );
    let engine = Engine::default();
    for profile in ["debug", "release"] {
        build(&root, profile);
        let component = Component::from_file(&engine, root.join("dist/component.wasm"))?;
        let instance = || -> wasmtime::Result<_> {
            let limits = StoreLimitsBuilder::new().memory_size(4 * PAGE).build();
            let mut store = Store::new(&engine, limits);
            store.limiter(|limits| limits);
            let instance = Linker::new(&engine).instantiate(&mut store, &component)?;
            Ok((store, instance))
        };
        let (mut store, first) = instance()?;
        for (name, n, expected) in ANSWERS {
            let export = name.split_once('.').expect("a module").1;
            let run = first.get_typed_func::<(i32,), (i32,)>(&mut store, export)?;
            assert_eq!(run.call(&mut store, (n,))?, (expected,), "{profile} {name}");
        }
        let doubled = first.get_typed_func::<(Vec<i32>,), (Vec<i32>,)>(&mut store, "doubled")?;
        let keeps = first.get_typed_func::<(i32,), (i32,)>(&mut store, "keeps")?;
        assert_eq!(keeps.call(&mut store, (5,))?, (21,), "{profile}");
        // two pages would not hold what 3000 calls leave behind
        for n in 0..3000 {
            let (got,) = doubled.call(&mut store, (vec![n, -n, 7],))?;
            assert_eq!(got, [2 * n, -2 * n, 14], "{profile}");
        }
        assert_eq!(keeps.call(&mut store, (5,))?, (19,), "{profile}");

        let (mut store, second) = instance()?;
        let keeps = second.get_typed_func::<(i32,), (i32,)>(&mut store, "keeps")?;
        assert_eq!(keeps.call(&mut store, (1,))?, (21,), "{profile}");
    }
    Ok(())
}
