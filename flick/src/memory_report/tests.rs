use std::io;

use flick_backend::ArtifactKind;
use flick_core::project::{Host, config};
use flick_core::source::SourceMap;
use serde_json::{Value, json};

use super::*;

/// A module with one page of memory, at most four, and `code` bytes of code.
fn module(code: usize) -> Vec<u8> {
    let mut module = b"\0asm\x01\0\0\0".to_vec();
    module.extend([5, 4, 1, 1, 1, 4]);
    module.extend([10, u8::try_from(code).expect("a short section")]);
    module.extend(vec![0; code]);
    module.extend([11, 3, 1, 2, 3]);
    module
}

fn file(path: &str, kind: ArtifactKind, contents: Vec<u8>) -> Artifact {
    Artifact {
        path: path.into(),
        contents,
        kind,
    }
}

fn input<'a>(entries: &'a [(String, String)], artifacts: &'a [Artifact]) -> Input<'a> {
    Input {
        target: "wasm",
        release: true,
        entries,
        runners: &[],
        artifacts,
        profile: None,
        heap_limit: None,
        static_areas: &NO_AREAS,
        runtime: &[],
    }
}

static NO_AREAS: StaticAreas = StaticAreas::new();

fn bytes(report: &Report, name: &str) -> Option<u64> {
    let mut figures = report.programs[0].figures.iter();
    figures.find(|it| it.name == name).expect(name).bytes
}

#[test]
fn the_sections_of_a_module_add_up_to_its_file() {
    let entries = [("main".to_owned(), "App.Main".to_owned())];
    let plain = module(20);
    let mut component = b"\0asm\x0d\0\x01\0".to_vec();
    component.extend([1, u8::try_from(plain.len()).expect("a short module")]);
    component.extend(&plain);
    for contents in [plain, component] {
        let size = contents.len() as u64;
        let artifacts = [file("main.wasm", ArtifactKind::Executable, contents)];
        let report = Report::new(&input(&entries, &artifacts));
        let parts: u64 = (report.programs[0].figures.iter())
            .filter(|figure| figure.of == Quantity::File)
            .filter_map(|figure| figure.bytes)
            .sum();
        assert_eq!(parts, size);
        assert_eq!(bytes(&report, "code"), Some(20));
        assert_eq!(bytes(&report, "data"), Some(3));
        assert_eq!(bytes(&report, "linear memory at the start"), Some(65536));
        assert_eq!(bytes(&report, "linear memory at most"), Some(4 * 65536));
        assert_eq!(bytes(&report, "process"), None);
    }
}

#[test]
fn a_damaged_module_has_unknown_sections() {
    let entries = [("main".to_owned(), "App.Main".to_owned())];
    let mut damaged = module(20);
    damaged.truncate(20);
    let artifacts = [file("main.wasm", ArtifactKind::Executable, damaged)];
    assert_eq!(
        bytes(&Report::new(&input(&entries, &artifacts)), "sections"),
        None
    );
}

#[test]
fn a_module_that_a_script_starts_is_the_program() {
    let entries = [("main".to_owned(), "App.Main".to_owned())];
    let runners = [("main".to_owned(), "run-main.mjs".to_owned())];
    let artifacts = [
        file("program.mjs", ArtifactKind::Source, vec![0; 7]),
        file("run-main.mjs", ArtifactKind::Source, vec![0; 30]),
        file("program.wasm", ArtifactKind::Object, module(20)),
        file("assets/filter.wasm", ArtifactKind::Resource, module(9)),
    ];
    let report = Report::new(&Input {
        runners: &runners,
        ..input(&entries, &artifacts)
    });
    let built = report.programs[0].artifact.as_ref().expect("a file");
    assert_eq!(built.path, "program.wasm");
    assert_eq!(bytes(&report, "code"), Some(20));
}

#[test]
fn source_files_are_counted_together() {
    let artifacts = [
        file("flick-main.js", ArtifactKind::Source, vec![0; 7]),
        file("App/Main.js", ArtifactKind::Source, vec![0; 30]),
        file("App/Main.js.map", ArtifactKind::SourceMap, vec![0; 5]),
    ];
    let report = Report::new(&input(&[], &artifacts));
    assert!(report.programs[0].artifact.is_none());
    assert_eq!(bytes(&report, "source"), Some(37));
    assert_eq!(bytes(&report, "source maps"), Some(5));
}

/// The memory of a small board, with firmware and the peaks of a run of
/// `artifact`.
fn profile(artifact: &[u8]) -> Profile {
    let mut sources = SourceMap::default();
    let text = r#"
schema-version = 1
[project]
kind = "app"
entry = "App.Main"
[target.wasm.memory]
version = 1
firmware = "firmware.json"
measured = "peaks.json"
[target.wasm.memory.regions.flash]
size = 128
access = "read-only"
[target.wasm.memory.regions.sram]
size = 1024
align = 16
[target.wasm.memory.uses]
image = "flash"
heap = "sram"
static = "sram"
[target.wasm.limits]
heap = 500
"#;
    let file = sources.add("flick.toml".to_owned(), text.to_owned());
    let config = config::parse(text, file).unwrap_or_else(|d| panic!("{}", d.message));
    let peaks = format!(
        r#"{{ "schema": 1, "target": "wasm", "artifact": "{}", "firmware": "7", "peaks": {{ "heap": 300 }} }}"#,
        sha256(artifact)
    );
    let host = Files(peaks);
    Profile::resolve(&host, &mut sources, Path::new(""), &config.memory["wasm"])
        .unwrap_or_else(|problems| panic!("{problems:?}"))
}

struct Files(String);

impl Host for Files {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        let firmware = r#"{ "schema": 1, "name": "app", "identity": "7", "sections": [
            { "name": ".text", "region": "flash", "bytes": 80 },
            { "name": ".data", "region": "sram", "bytes": 8, "load": "flash" }
        ] }"#;
        let text = if path == Path::new("peaks.json") {
            &self.0
        } else {
            firmware
        };
        Ok(text.as_bytes().to_vec())
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

#[test]
fn a_report_reads_the_same_as_text_and_as_json() {
    let entries = [("main".to_owned(), "App.Main".to_owned())];
    let artifacts = [file("main.wasm", ArtifactKind::Executable, module(20))];
    let profile = profile(&artifacts[0].contents);
    let report = Report::new(&Input {
        profile: Some(&profile),
        ..input(&entries, &artifacts)
    });
    let text = report.to_string();
    let regions = &text[text.find("  Region").expect("regions")..];
    assert_eq!(
        regions,
        "  Region `flash`, 128 bytes
    .text                                 80
    .data (initial values)                 8
    image                                 41
    missing                                1  does not fit
  Region `sram`, 1024 bytes
    .data                                  8
    heap                                 500
    padding                               12
    static                                 ?  no limit and no known size
    unassigned                             ?  a size above is unknown
"
    );
    assert!(
        text.contains("heap at most                         300  measured: `peaks.json`"),
        "{text}"
    );

    let told: Vec<_> = report.problems().into_iter().map(|it| it.message).collect();
    assert_eq!(
        told,
        [
            "`main.wasm` needs 129 bytes of `flash`, which has 128, 1 too few: .text 80, image 41, .data (initial values) 8"
        ]
    );

    let json: Value = serde_json::from_str(&report.to_json()).expect("JSON");
    let keys = |value: &Value| -> Vec<String> {
        value
            .as_object()
            .expect("an object")
            .keys()
            .cloned()
            .collect()
    };
    assert_eq!(
        keys(&json),
        [
            "build", "firmware", "profile", "programs", "schema", "target"
        ]
    );
    let program = &json["programs"][0];
    assert_eq!(
        keys(program),
        [
            "allocations",
            "artifact",
            "entry",
            "figures",
            "module",
            "overruns",
            "regions"
        ]
    );
    assert_eq!(program["artifact"]["stage"], "web-assembly");
    assert_eq!(
        program["figures"][0],
        json!({ "name": "code", "of": "file", "bytes": 20, "basis": "exact", "source": "sections of the module" })
    );
    assert_eq!(
        program["overruns"][0]["entries"][0],
        json!({ "name": ".text", "bytes": 80, "from": "firmware" })
    );
}

#[test]
fn a_peak_of_another_file_is_not_shown() {
    let entries = [("main".to_owned(), "App.Main".to_owned())];
    let artifacts = [file("main.wasm", ArtifactKind::Executable, module(20))];
    let profile = profile(b"another");
    let report = Report::new(&Input {
        profile: Some(&profile),
        ..input(&entries, &artifacts)
    });
    let figures = &report.programs[0].figures;
    assert!(figures.iter().all(|it| it.basis != Basis::Measured));
    let peaks = figures
        .iter()
        .find(|it| it.name == "peaks")
        .expect("a reason");
    assert_eq!(
        peaks.source,
        "`peaks.json` was measured with another artifact"
    );
}

/// An executable with the build information Go puts in one.
fn go_program(settings: &str) -> Vec<u8> {
    let module = format!("0123456789abcdefpath\tflick.app\n{settings}0123456789abcdef");
    let mut program = vec![0; 48];
    program.extend(b"\xff Go buildinf:\x08\x02");
    program.resize(80, 0);
    for text in ["go1.27.5", &module] {
        let length = text.len();
        assert!(length > 127 || text == "go1.27.5", "two bytes of length");
        if length > 127 {
            program.push(u8::try_from(length % 128).expect("seven bits") | 0x80);
            program.push(u8::try_from(length / 128).expect("a short text"));
        } else {
            program.push(u8::try_from(length).expect("a short text"));
        }
        program.extend(text.as_bytes());
    }
    program
}

const SETTINGS: &str = "build\t-trimpath=true\nbuild\tDefaultGODEBUG=containermaxprocs=0,cryptocustomrand=1\nbuild\tCGO_ENABLED=0\nbuild\tGOARCH=amd64\n";

fn go_report(measured: &str, artifacts: &[Artifact], areas: &StaticAreas) -> Report {
    let mut sources = SourceMap::default();
    let text = "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[target.go.memory]\nversion = 1\nmeasured = \"peaks.json\"\n[target.go.memory.regions.ram]\nsize = 100\n[target.go.memory.uses]\nstatic = \"ram\"\n";
    let file = sources.add("flick.toml".to_owned(), text.to_owned());
    let config = config::parse(text, file).unwrap_or_else(|d| panic!("{}", d.message));
    let host = Files(measured.to_owned());
    let profile = Profile::resolve(&host, &mut sources, Path::new(""), &config.memory["go"])
        .unwrap_or_else(|problems| panic!("{problems:?}"));
    let mut paths = artifacts.iter().map(|file| &file.path);
    let runner = paths.find(|path| path.starts_with("flick-main"));
    Report::new(&Input {
        target: "go",
        profile: Some(&profile),
        static_areas: areas,
        runners: &[("main".to_owned(), runner.expect("a runner").clone())],
        ..input(&[("main".to_owned(), "App.Main".to_owned())], artifacts)
    })
}

fn areas(sizes: &[(&str, Option<u64>)]) -> StaticAreas {
    let areas = sizes.iter().map(|&(name, bytes)| (name.to_owned(), bytes));
    StaticAreas::from([("main".to_owned(), areas.collect())])
}

#[test]
fn a_go_program_says_its_compiler_and_its_static_areas() {
    let artifacts = [file(
        "flick-main",
        ArtifactKind::Executable,
        go_program(SETTINGS),
    )];
    let entries = [("main".to_owned(), "App.Main".to_owned())];
    let areas = areas(&[("App.Main.first", Some(35)), ("App.Main.second", Some(96))]);
    let report = Report::new(&Input {
        static_areas: &areas,
        runners: &[("main".to_owned(), "flick-main".to_owned())],
        ..input(&entries, &artifacts)
    });
    let built = report.programs[0].artifact.as_ref().expect("a file");
    assert_eq!(
        built.toolchain.as_deref(),
        Some("go1.27.5 -trimpath=true CGO_ENABLED=0 GOARCH=amd64")
    );
    assert_eq!(bytes(&report, "static"), Some(131));
    let text = report.to_string();
    for line in [
        "  Built by go1.27.5 -trimpath=true CGO_ENABLED=0 GOARCH=amd64\n",
        "    static                               131  `App.Main.first` 35, `App.Main.second` 96\n",
        "    allocations                            ?  unknown: only a run shows how many there are\n",
    ] {
        assert!(text.contains(line), "{text}");
    }
    assert_eq!(report.programs[0].allocations.count, None);

    let mut damaged = go_program(SETTINGS);
    damaged.truncate(100);
    let artifacts = [file("flick-main", ArtifactKind::Executable, damaged)];
    let report = Report::new(&Input {
        runners: &[("main".to_owned(), "flick-main".to_owned())],
        ..input(&entries, &artifacts)
    });
    let built = report.programs[0].artifact.as_ref().expect("a file");
    assert_eq!(built.toolchain, None);
}

#[test]
fn static_areas_have_to_fit_the_region_of_a_linked_program() {
    let artifacts = [file(
        "flick-main",
        ArtifactKind::Executable,
        go_program(SETTINGS),
    )];
    let run = r#"{ "schema": 1, "target": "go", "artifact": "none", "peaks": {} }"#;
    let fits = |bytes| {
        let report = go_report(
            run,
            &artifacts,
            &areas(&[("A.a", Some(40)), ("A.b", bytes)]),
        );
        let region = &report.programs[0].regions[0];
        (region.unassigned, report.problems().len())
    };
    assert_eq!(fits(Some(60)), (Some(0), 0));
    assert_eq!(fits(Some(61)), (None, 1));
    assert_eq!(fits(None), (None, 0));
}

/// The numbers of a run say nothing about a file another compiler, or the same
/// one with another setting, made of the same source.
#[test]
fn what_a_run_counted_is_that_of_one_compiler_and_its_settings() {
    let built = go_program(SETTINGS);
    let run = format!(
        r#"{{ "schema": 1, "target": "go", "artifact": "{}", "peaks": {{ "buffers": 4096 }}, "allocations": 12, "retained": 700 }}"#,
        sha256(&built)
    );
    let report = |contents| {
        let artifacts = [file("flick-main", ArtifactKind::Executable, contents)];
        go_report(&run, &artifacts, &areas(&[]))
    };
    let same = report(built);
    assert_eq!(bytes(&same, "static"), Some(0));
    assert_eq!(bytes(&same, "buffers at most"), Some(4096));
    assert_eq!(bytes(&same, "heap after the run"), Some(700));
    assert_eq!(same.programs[0].allocations.count, Some(12));
    assert_eq!(same.programs[0].allocations.basis, Basis::Measured);
    for settings in [
        SETTINGS.replace("CGO_ENABLED=0", "CGO_ENABLED=1"),
        SETTINGS.replace("-trimpath=true", "-gcflags=-N"),
    ] {
        let other = report(go_program(&settings));
        assert_eq!(bytes(&other, "peaks"), None);
        assert_eq!(
            other.programs[0].allocations,
            Allocations::unknown("`peaks.json` was measured with another artifact".into())
        );
    }
}

/// An engine loads a program from several files, so a run belongs to all of
/// them and to the runtime the build pins.
#[test]
fn a_run_of_modules_is_that_of_all_of_them_and_their_runtime() {
    let files = |module: &str, pins: &str| {
        [
            ("App/Main.js", ArtifactKind::Source, module),
            ("App/Main.js.map", ArtifactKind::SourceMap, "{}"),
            ("App.mjs", ArtifactKind::Source, ""),
            ("flick-main.js", ArtifactKind::Source, "start"),
            (".flick-backend.cbor", ArtifactKind::Resource, pins),
        ]
        .map(|(path, kind, text)| file(path, kind, text.into()))
    };
    // the paths in the order of their bytes
    let hashed = [
        (".flick-backend.cbor", "pins"),
        ("App.mjs", ""),
        ("App/Main.js", "code"),
        ("flick-main.js", "start"),
    ]
    .map(|(path, text)| format!("{path}\0{}", sha256(text.as_bytes())));
    let program = sha256(hashed.concat().as_bytes());
    let run = format!(
        r#"{{ "schema": 1, "target": "go", "artifact": "{program}", "engine": "node 1", "peaks": {{ "static": 48, "buffers": 4096 }}, "used": 70, "made": {{ "leases": 9 }}, "retained": 700, "backing": 600 }}"#
    );
    let areas = areas(&[("App.Main.frame", Some(48)), ("App.Lib.spare", Some(33))]);
    let same = go_report(&run, &files("code", "pins"), &areas);
    let built = same.programs[0].artifact.as_ref().expect("a file");
    assert_eq!(built.sha256, sha256(b"start"));
    assert_eq!(built.program.as_ref(), Some(&program));
    for (name, amount) in [
        // of every module, whether the program loads it or not
        ("static", 81),
        ("static at most", 48),
        ("buffers at most", 4096),
        ("used of the buffers", 70),
        ("heap after the run", 700),
        ("backing after the run", 600),
    ] {
        assert_eq!(bytes(&same, name), Some(amount), "{name}");
    }
    let mut figures = same.programs[0].figures.iter();
    let of_static = figures.find(|it| it.name == "static").expect("a figure");
    assert_eq!(of_static.basis, Basis::Limit);
    let allocations = &same.programs[0].allocations;
    assert_eq!((allocations.count, allocations.made["leases"]), (None, 9));
    for other in [files("other code", "pins"), files("code", "other pins")] {
        let other = go_report(&run, &other, &areas);
        assert_eq!(bytes(&other, "peaks"), None);
        assert!(other.programs[0].allocations.made.is_empty());
    }
}
