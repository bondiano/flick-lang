//! The driver of an emission in units: what an edit runs again, and what a
//! refusal or an unstable answer does to the build.

mod common;

use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU32, Ordering};

use flick_backend::units::{
    BackendUnits, EmissionPlan, EmittedUnit, ModuleSummary, PlannedUnit, Remainder,
    UNITS_CAPABILITY, UnitReport,
};
use flick_backend::{
    Artifact, ArtifactKind, Backend, BuildRequest, BuildResult, Descriptor, Diagnostic, Failure,
    Input, InputKind, Inputs, Limits, ModuleInput, ModuleRole, Policy, Profile, Source,
    TargetSupport, UnitCounts, UnitStore, emits_units, generate_units, sha256,
};
use flick_ir::{FileId, ItemKind, Program};

/// A mistake in a plan.
type Misplan = fn(&mut EmissionPlan);

/// Emits a module as its source after the names every module defines.
#[derive(Default)]
struct ByModule {
    refuses: Option<&'static str>,
    unstable: bool,
    /// Whether the last file is made from what the units reported.
    closes: bool,
    /// What is wrong with its plan.
    misplans: Option<Misplan>,
    calls: AtomicU32,
}

fn module(request: &BuildRequest) -> &str {
    request.module_root.as_deref().expect("one module")
}

/// The input of the whole program, which no module names.
const SHARED: &str = "shared";

/// A call for the whole program has what no module names, and no more.
fn only_shared(request: &BuildRequest, inputs: &mut dyn Inputs) {
    let ids: Vec<_> = request.inputs.iter().map(|i| i.id.as_str()).collect();
    assert_eq!(ids, [SHARED]);
    assert!(inputs.read(SHARED).is_ok());
}

impl Backend for ByModule {
    fn describe(&self) -> Descriptor {
        let mut descriptor = common::descriptor();
        descriptor.capabilities.push(flick_backend::Capability {
            name: format!("{UNITS_CAPABILITY}debug"),
            version: "0.1.0".into(),
        });
        descriptor
    }

    fn check_target(
        &self,
        _: &BuildRequest,
        _: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        unreachable!("units check their modules")
    }

    fn generate(
        &self,
        _: &BuildRequest,
        _: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        unreachable!("nothing asks for the whole program")
    }
}

impl BackendUnits for ByModule {
    fn summarize(
        &self,
        request: &BuildRequest,
        _: &mut dyn Inputs,
    ) -> Result<Vec<u8>, Vec<Diagnostic>> {
        let program = Program::from_cbor(&request.program).expect("IR");
        assert_eq!((program.modules.len(), request.sources.len()), (1, 1));
        let names = program.modules[0]
            .items
            .iter()
            .map(|item| match &item.kind {
                ItemKind::Value { name, .. } => name.as_str(),
                _ => "",
            });
        Ok(names.collect::<Vec<_>>().join(",").into_bytes())
    }

    fn plan(
        &self,
        request: &BuildRequest,
        summaries: &[ModuleSummary],
        inputs: &mut dyn Inputs,
    ) -> Result<EmissionPlan, Vec<Diagnostic>> {
        only_shared(request, inputs);
        let facts = summaries.iter().map(|s| s.summary.clone());
        let facts = facts.collect::<Vec<_>>().join(&b';');
        let units = summaries.iter().map(|s| PlannedUnit {
            module: s.module.clone(),
            facts: facts.clone(),
        });
        let mut plan = EmissionPlan {
            units: units.collect(),
            roots: vec!["App".into()],
            rest: if self.closes {
                Remainder::Closing(b"closed over".to_vec())
            } else {
                Remainder::Known(common::result())
            },
        };
        if let Some(misplan) = self.misplans {
            misplan(&mut plan);
        }
        Ok(plan)
    }

    fn emit(
        &self,
        request: &BuildRequest,
        facts: &[u8],
        inputs: &mut dyn Inputs,
    ) -> Result<EmittedUnit, Vec<Diagnostic>> {
        let name = module(request);
        if self.refuses == Some(name) {
            return Err(vec![common::diagnostic()]);
        }
        assert!(inputs.read(SHARED).is_ok());
        let mut bytes = [facts, b"\n"].concat();
        bytes.extend(inputs.read(&request.sources[0].input).expect("the source"));
        if self.unstable {
            bytes.extend(self.calls.fetch_add(1, Ordering::Relaxed).to_le_bytes());
        }
        Ok(EmittedUnit {
            artifacts: vec![Artifact {
                id: name.into(),
                path: request.modules[0].output.clone(),
                kind: ArtifactKind::Source,
                bytes,
            }],
            // the last module is planned, and nothing leads to it
            needs: if name == "App" {
                vec!["Other".into()]
            } else {
                vec![]
            },
            report: (inputs
                .read(&request.sources[0].input)
                .expect("the source")
                .len())
            .to_string()
            .into_bytes(),
        })
    }

    fn conclude(
        &self,
        request: &BuildRequest,
        facts: &[u8],
        reports: &[UnitReport],
        inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        only_shared(request, inputs);
        let mut result = common::result();
        let mut bytes = facts.to_vec();
        for given in reports {
            bytes.extend([b" ", given.module.as_bytes(), b":", &given.report].concat());
        }
        result.artifacts[0].bytes = bytes;
        Ok(result)
    }
}

#[derive(Default)]
struct Kept(Mutex<HashMap<String, Vec<u8>>>);

impl UnitStore for Kept {
    fn load(&self, _: &str, key: &str) -> Option<Vec<u8>> {
        self.0.lock().expect("the answers").get(key).cloned()
    }

    fn keep(&self, _: &str, key: &str, answer: Vec<u8>) {
        let mut kept = self.0.lock().expect("the answers");
        kept.insert(key.into(), answer);
    }
}

const NAMES: [&str; 3] = ["App", "Other", "Unused"];

/// A program of three modules with a source for each.
fn request(texts: [&str; 3]) -> BuildRequest {
    let mut request = common::request();
    let mut program = Program::from_cbor(&request.program).expect("IR");
    let module = program.modules.remove(0);
    request.modules.clear();
    request.sources.clear();
    request.inputs.clear();
    program.files.clear();
    for (at, (name, text)) in NAMES.into_iter().zip(texts).enumerate() {
        let mut module = module.clone();
        module.name = name.into();
        module.each_span_mut(&mut |span| span.file = FileId::new(at.try_into().expect("a file")));
        program.modules.push(module);
        program.files.push(format!("{name}.fl"));
        request.modules.push(ModuleInput {
            name: name.into(),
            role: ModuleRole::Own,
            package: Some("demo".into()),
            output: format!("{name}.js"),
            interface: None,
        });
        request.sources.push(Source {
            name: format!("{name}.fl"),
            input: format!("source/{at}"),
            line_starts: vec![0, text.len().try_into().expect("a short text")],
        });
        request.inputs.push(Input {
            id: format!("source/{at}"),
            kind: InputKind::Source,
            sha256: sha256(text.as_bytes()),
            size: text.len() as u64,
        });
    }
    request.inputs.push(Input {
        id: SHARED.into(),
        kind: InputKind::Resource,
        sha256: sha256(SHARED.as_bytes()),
        size: SHARED.len() as u64,
    });
    request.program = program.to_cbor();
    request
}

type Built = Result<Option<(BuildResult, UnitCounts)>, Failure>;

fn build(backend: &ByModule, texts: [&str; 3], kept: &Kept, edit: fn(&mut BuildRequest)) -> Built {
    let mut request = request(texts);
    edit(&mut request);
    let program = Program::from_cbor(&request.program).expect("IR");
    request.program.clear();
    let policy = Policy {
        toolchains: &request.toolchains,
        environment: &[],
        reserved_paths: &[],
        limits: Limits::default(),
        authorize_step: &common::authorize,
        authorize_launch: &common::authorize_launch,
    };
    let read = |id: &str| {
        if id == SHARED {
            return Some(SHARED.into());
        }
        let at: usize = id.strip_prefix("source/")?.parse().ok()?;
        Some(texts[at].as_bytes().to_vec())
    };
    let view = program.as_view();
    let built = generate_units(backend, &request, &view, &policy, read, kept, Some(backend))?;
    Ok(built.map(|(generated, counts)| (generated.result().clone(), counts)))
}

fn ran(built: Built) -> (usize, bool, usize) {
    let (_, counts) = built.expect("no failure").expect("units");
    (counts.summarized, counts.planned, counts.emitted)
}

const TEXTS: [&str; 3] = [common::TEXT, common::TEXT, common::TEXT];
const EDITED: &str = "let main () = {}\n";

#[test]
fn an_edit_runs_the_calls_of_its_module() {
    let (backend, kept) = (ByModule::default(), Kept::default());
    let (result, counts) =
        (build(&backend, TEXTS, &kept, |_| ()).expect("no failure")).expect("units");
    let paths: Vec<_> = result.artifacts.iter().map(|a| a.path.as_str()).collect();
    assert_eq!(paths, ["App.js", "Other.js", "obj/app.o"]);
    assert_eq!(
        result.artifacts[0].bytes,
        b"main;main;main\nlet main () = ()\n"
    );
    let all = (
        counts.summarized,
        counts.planned,
        counts.units,
        counts.emitted,
    );
    assert_eq!((counts.modules, all), (3, (3, true, 2, 2)));

    assert_eq!(ran(build(&backend, TEXTS, &kept, |_| ())), (0, false, 0));
    let edited = [TEXTS[0], EDITED, TEXTS[2]];
    let (warm, counts) =
        (build(&backend, edited, &kept, |_| ()).expect("no failure")).expect("units");
    assert_eq!(
        (counts.summarized, counts.planned, counts.emitted),
        (1, false, 1)
    );
    let clean = build(&backend, edited, &Kept::default(), |_| ()).expect("no failure");
    assert_eq!(warm, clean.expect("units").0);
    // nothing emits the last module
    let unused = [TEXTS[0], EDITED, EDITED];
    assert_eq!(ran(build(&backend, unused, &kept, |_| ())), (1, false, 0));
}

#[test]
fn the_closing_call_runs_again_when_a_report_changes() {
    let backend = ByModule {
        closes: true,
        ..ByModule::default()
    };
    let kept = Kept::default();
    let last = |built: Built| {
        let (result, counts) = built.expect("no failure").expect("units");
        let bytes = result.artifacts.last().expect("a file").bytes.clone();
        (String::from_utf8(bytes).expect("text"), counts.concluded)
    };
    let cold = last(build(&backend, TEXTS, &kept, |_| ()));
    assert_eq!(cold, ("closed over App:17 Other:17".into(), true));
    assert!(!last(build(&backend, TEXTS, &kept, |_| ())).1);
    // another body of the same length reports the same
    let same = [TEXTS[0], "let main () = []\n", TEXTS[2]];
    assert_eq!(last(build(&backend, same, &kept, |_| ())), (cold.0, false));
    let longer = [TEXTS[0], "let main () = [()]\n", TEXTS[2]];
    let longer = last(build(&backend, longer, &kept, |_| ()));
    assert_eq!(longer, ("closed over App:17 Other:19".into(), true));
}

#[test]
fn each_input_of_the_target_and_the_component_misses() {
    let (backend, kept) = (ByModule::default(), Kept::default());
    build(&backend, TEXTS, &kept, |_| ()).expect("no failure");
    let edits: [fn(&mut BuildRequest); 5] = [
        |r| r.inputs.last_mut().expect("the shared one").kind = InputKind::Lockfile,
        |r| r.backend.sha256 = sha256(b"another component"),
        |r| r.target.profile = Profile::Release,
        |r| r.target.runtime_abis[0].version = "0.5.1".into(),
        |r| r.target.language_version = "0.5.1".into(),
    ];
    for (at, edit) in edits.into_iter().enumerate() {
        let missed = ran(build(&backend, TEXTS, &kept, edit));
        assert_eq!(missed, (3, true, 2), "edit {at}");
    }
    assert_eq!(ran(build(&backend, TEXTS, &kept, |_| ())), (0, false, 0));
}

#[test]
fn a_refused_unit_leaves_the_build_to_the_whole_program() {
    let kept = Kept::default();
    let refusing = ByModule {
        refuses: Some("Other"),
        ..ByModule::default()
    };
    let refused = build(&refusing, TEXTS, &kept, |_| ()).expect("no failure");
    assert!(refused.is_none());
    // what the others answered is whole, and only the refused one is missing
    let backend = ByModule::default();
    assert_eq!(ran(build(&backend, TEXTS, &kept, |_| ())), (0, false, 1));
}

#[test]
fn a_plan_that_names_no_module_or_one_twice_fails_before_a_file_is_written() {
    let wrong: [(Misplan, &str); 3] = [
        (
            |p| p.units[1].module = "Missing".into(),
            "unknown or repeated",
        ),
        (|p| p.units[1].module = "App".into(), "unknown or repeated"),
        (|p| p.roots.push("Missing".into()), "root it did not plan"),
    ];
    for (misplan, why) in wrong {
        let backend = ByModule {
            misplans: Some(misplan),
            ..ByModule::default()
        };
        let kept = Kept::default();
        // the second build has the wrong plan from the first
        for _ in 0..2 {
            let built = build(&backend, TEXTS, &kept, |_| ());
            assert!(matches!(&built, Err(Failure::Protocol(told)) if told.contains(why)));
        }
    }
    // two units with one file
    let one_file = |r: &mut BuildRequest| r.modules[1].output = r.modules[0].output.clone();
    let built = build(&ByModule::default(), TEXTS, &Kept::default(), one_file);
    assert!(matches!(built, Err(Failure::Protocol(_))));
}

#[test]
fn a_unit_that_answers_twice_differently_fails_the_build() {
    let unstable = ByModule {
        unstable: true,
        ..ByModule::default()
    };
    let built = build(&unstable, TEXTS, &Kept::default(), |_| ());
    assert!(matches!(built, Err(Failure::Unstable)));
}

#[test]
fn a_profile_is_emitted_in_units_when_the_backend_names_it() {
    let mut descriptor = ByModule::default().describe();
    assert!(emits_units(&descriptor, Profile::Debug));
    assert!(!emits_units(&descriptor, Profile::Release));
    // a later version of the calls is another interface
    descriptor.capabilities[0].version = "0.2.0".into();
    assert!(!emits_units(&descriptor, Profile::Debug));
    assert!(!emits_units(&common::descriptor(), Profile::Debug));
}
