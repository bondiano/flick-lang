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
    }
}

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
            "artifact", "entry", "figures", "module", "overruns", "regions"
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
