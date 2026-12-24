use std::collections::BTreeMap;
use std::io;
use std::path::Path;

use super::*;
use crate::project::config;
use crate::source::FileId;

struct Files(BTreeMap<&'static str, String>);

impl Host for Files {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        (self.0.get(path.to_str().expect("text")))
            .map(|text| text.clone().into_bytes())
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "no such file"))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

const PROJECT: &str = "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"Main\"\n";

/// The profile of `[target.vm]` with these tables, or the messages, each with
/// the text it points at.
fn resolve(tables: &str, files: &[(&'static str, &str)]) -> Result<Profile, Vec<String>> {
    let text = format!("{PROJECT}{tables}");
    let mut sources = SourceMap::default();
    let file = sources.add("flick.toml".to_owned(), text.clone());
    let config = config::parse(&text, file).unwrap_or_else(|d| panic!("{}", d.message));
    let host = Files(
        files
            .iter()
            .map(|(path, text)| (*path, (*text).to_owned()))
            .collect(),
    );
    Profile::resolve(&host, &mut sources, Path::new(""), &config.memory["vm"]).map_err(|problems| {
        let shown = problems.iter().map(|d| {
            let at = d.span.expect("a place");
            let text = &sources.get(at.file).text;
            format!(
                "{} @ {}",
                d.message,
                &text[at.start as usize..at.end as usize]
            )
        });
        shown.collect()
    })
}

const BOARD: &str = r#"
[target.vm.memory]
version = 1

[target.vm.memory.regions.sram]
size = "1KiB"
origin = 0x1000
align = 16
features = ["dma"]
reserve = 100

[target.vm.memory.regions.icache]
size = 512
origin = 0x8000
alias-of = "sram"

[target.vm.memory.regions.flash]
size = 4096
origin = 0x4000_0000
access = "read-only"

[target.vm.memory.uses]
heap = "sram"
frames = "sram"
verifier = "icache"
image = "flash"

[target.vm.limits]
heap = 600
frames = 200
verifier = 60
"#;

#[test]
fn a_region_fits_to_the_last_byte() {
    let profile = resolve(BOARD, &[]).expect("a profile");
    let known = Known::from([(Use::Image, 4096)]);
    let [flash, sram] = &profile.fit(&known)[..] else {
        panic!("two physical regions, the view counts towards the first");
    };
    assert_eq!(
        (flash.at_start, flash.unassigned(), flash.missing()),
        (4096, Some(0), None)
    );
    // 100 reserved, 600 and 200 rounded up to 16, 60 for the check in the view
    assert_eq!(sram.padding, 8 + 8);
    assert_eq!(sram.running, 100 + 608 + 208);
    assert_eq!(sram.at_start, sram.running + 60);
    assert_eq!(sram.unassigned(), Some(1024 - sram.at_start));

    let over = &profile.fit(&Known::from([(Use::Image, 4097)]))[0];
    assert_eq!((over.unassigned(), over.missing()), (None, Some(1)));
    // a size nobody knows is not zero
    let unknown = &profile.fit(&Known::new())[0];
    assert_eq!(
        (&unknown.unknown[..], unknown.unassigned()),
        (&[Use::Image][..], None)
    );
}

#[test]
fn a_changed_profile_has_another_identity() {
    let identity = |tables: &str| resolve(tables, &[]).expect("a profile").identity();
    assert_eq!(identity(BOARD), identity(BOARD));
    assert_ne!(
        identity(BOARD),
        identity(&BOARD.replace("heap = 600", "heap = 599"))
    );
    assert_ne!(
        identity(BOARD),
        identity(&BOARD.replace("frames = \"sram\"", "frames = \"icache\""))
    );
}

#[test]
fn contradictions_are_refused_where_they_are_written() {
    let cases = [
        (
            "origin = 0x4000_0000",
            "origin = 0x1200",
            "the regions `flash` and `sram` overlap @ sram",
        ),
        (
            "heap = \"sram\"",
            "heap = \"flash\"",
            "`heap` is written while the program runs, and `flash` is read-only @ \"flash\"",
        ),
        (
            "heap = \"sram\"",
            "heap = \"psram\"",
            "no region is called `psram` @ \"psram\"",
        ),
        (
            "alias-of = \"sram\"",
            "alias-of = \"flash2\"",
            "no region is called `flash2` @ \"flash2\"",
        ),
        (
            "size = 512",
            "size = 2048",
            "`sram` has only 1024 bytes @ \"sram\"",
        ),
        (
            "align = 16",
            "align = 12",
            "an alignment is a power of two @ 12",
        ),
        (
            "origin = 0x1000",
            "origin = 0x1004",
            "the address is not aligned to 16 @ 0x1004",
        ),
        (
            "reserve = 100",
            "reserve = 1025",
            "the host keeps 1025 bytes of a region of 1024 @ 1025",
        ),
        (
            "version = 1",
            "version = 2",
            "this compiler reads version 1 of the memory profile @ 2",
        ),
        (
            "origin = 0x4000_0000",
            "origin = 0x7fff_ffff_ffff_ffff\n",
            "",
        ),
    ];
    for (from, to, message) in cases {
        let found = resolve(&BOARD.replace(from, to), &[])
            .err()
            .unwrap_or_default();
        let expected: Vec<&str> = [message].into_iter().filter(|m| !m.is_empty()).collect();
        assert_eq!(found, expected, "{to}");
    }
    let unknown = resolve(&BOARD.replace("heap = 600", "stack = 600"), &[]).expect_err("refused");
    assert!(
        unknown[0].starts_with("`stack` is not a use of memory: one of `image`"),
        "{unknown:?}"
    );
}

const BOARD_FILE: &str = r#"
[memory]
firmware = "firmware.json"
[memory.regions.sram]
size = 4096
origin = 0x1000
[memory.regions.flash]
size = 8192
origin = 0x10000
access = "read-only"
[memory.uses]
heap = "sram"
[limits]
heap = 1024
"#;

const FIRMWARE: &str = r#"{ "schema": 1, "name": "vm", "identity": "abc", "map": "vm.map" }"#;

const MAP: &str = "\
Memory Configuration

Name             Origin             Length             Attributes
Linker script and memory map

.text           0x0000000000010000      0x800
 .text.main     0x0000000000010000      0x400 main.o
.data           0x0000000000001000       0x40 load address 0x0000000000010800
.bss_with_a_very_long_name
                0x0000000000001040       0x20
.debug_info     0x0000000000000000     0x9000
";

#[test]
fn a_board_file_sets_the_most_a_project_may_ask_for() {
    let files = [
        ("boards/one.toml", BOARD_FILE),
        ("boards/firmware.json", FIRMWARE),
        ("boards/vm.map", MAP),
    ];
    let own = "[target.vm.memory]\nboard = \"boards/one.toml\"\n[target.vm.limits]\nheap = 512\n";
    let profile = resolve(own, &files).expect("a profile");
    assert_eq!(profile.limits[&Use::Heap], 512);
    let [flash, sram] = &profile.fit(&Known::new())[..] else {
        panic!("two regions");
    };
    // the initial values of `.data` are stored too
    assert_eq!(
        (flash.at_start, sram.at_start),
        (0x800 + 0x40, 0x40 + 0x20 + 512)
    );

    let more = resolve(&own.replace("512", "1025"), &files).expect_err("refused");
    assert_eq!(
        more,
        ["the board allows 1024 bytes for `heap`; a project can only lower that @ 1025"]
    );
    let region = format!("{own}[target.vm.memory.regions.extra]\nsize = 1\n");
    let region = resolve(&region, &files).expect_err("refused");
    assert_eq!(
        region,
        [
            "the board describes the regions; a project only places uses in them and lowers limits @ extra"
        ]
    );
    let missing = resolve(own, &files[1..]).expect_err("refused");
    assert_eq!(
        missing,
        ["the board file `boards/one.toml` cannot be read: no such file @ \"boards/one.toml\""]
    );
}

#[test]
fn a_firmware_manifest_agrees_with_its_link_map() {
    let manifest = |data: u64| {
        format!(
            r#"{{ "schema": 1, "name": "vm", "identity": "abc", "map": "vm.map", "sections": [
                {{ "name": ".text", "region": "flash", "bytes": 2048 }},
                {{ "name": ".data", "region": "sram", "bytes": {data}, "load": "flash" }},
                {{ "name": ".bss_with_a_very_long_name", "region": "sram", "bytes": 32 }} ] }}"#
        )
    };
    let read = |firmware: &str| {
        let files = [
            ("one.toml", BOARD_FILE),
            ("firmware.json", firmware),
            ("vm.map", MAP),
        ];
        resolve("[target.vm.memory]\nboard = \"one.toml\"\n", &files)
    };
    let firmware = read(&manifest(64))
        .expect("a profile")
        .firmware
        .expect("firmware");
    assert_eq!(firmware.sections.len(), 3);
    assert_eq!(
        read(&manifest(65)).expect_err("refused"),
        [
            "the manifest puts 65 bytes of `.data` in `sram`, the link map 64 in `sram` @ \"firmware.json\""
        ]
    );
    let nothing = r#"{ "schema": 1, "name": "vm", "identity": "abc" }"#;
    assert_eq!(
        read(nothing).expect_err("refused"),
        ["the firmware manifest has neither `sections` nor a `map` @ \"firmware.json\""]
    );
}

#[test]
fn sizes_are_integers_or_text_with_a_unit() {
    let size = |written: &str| {
        let text = format!("{PROJECT}[target.vm.limits]\nheap = {written}\n");
        config::parse(&text, FileId::default()).map(|c| {
            c.memory["vm"]
                .limits
                .first_key_value()
                .expect("a limit")
                .1
                .get_ref()
                .0
        })
    };
    assert_eq!(size("\"320KiB\"").expect("a size"), 320 * 1024);
    assert_eq!(size("\"2 MiB\"").expect("a size"), 2 << 20);
    for wrong in ["-1", "\"KiB\"", "\"3 kb\"", "\"99999999999GiB\"", "1.5"] {
        assert!(size(wrong).is_err(), "{wrong}");
    }
}

#[test]
fn a_measurement_belongs_to_what_ran() {
    let run = r#"{ "schema": 1, "target": "vm", "artifact": "ab", "peaks": { "heap": 700 } }"#;
    let tables = BOARD.replace("version = 1", "version = 1\nmeasured = \"run.json\"");
    let profile = resolve(&tables, &[("run.json", run)]).expect("a profile");
    let measured = profile.measured.as_ref().expect("a measurement");
    assert_eq!(measured.run.peaks[&Use::Heap], 700);
    assert_eq!(measured.differs("vm", "ab", None), None);
    assert_eq!(measured.differs("wasm", "ab", None), Some("target"));
    assert_eq!(measured.differs("vm", "cd", None), Some("artifact"));
    let firmware = Firmware {
        name: "app".into(),
        identity: "1".into(),
        sections: Vec::new(),
    };
    assert_eq!(
        measured.differs("vm", "ab", Some(&firmware)),
        Some("firmware")
    );

    let plain = resolve(BOARD, &[]).expect("a profile");
    assert_eq!(profile.identity(), plain.identity());
    let refused = resolve(&tables, &[("run.json", "{}")]).expect_err("no fields");
    assert!(
        refused[0].contains("the measurement is not valid"),
        "{refused:?}"
    );
}
