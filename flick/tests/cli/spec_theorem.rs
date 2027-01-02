//! The evidence for the function whose contract is proved down to the bytecode
//! of the VM (`docs/formal/contract-to-bytecode.md`): what it names, what makes
//! it worthless, and that `flick spec` never counts it as checked.

use std::collections::BTreeMap;
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use flick_core::diagnostics::Severity;
use flick_core::ir::identity::{PackageOrigins, close_modules, code_text, interfaces_hash};
use flick_core::ir::lang_types;
use flick_core::ir::memory::{DebugInfo, Program};
use flick_core::ir::region::Source;
use flick_core::project::{self, SidecarOptions};
use flick_core::source::SourceMap;
use flick_explore::{Artifact, Function, Report, Theorem, Tool, digest};
use flick_model::run::{self, Files};
use flick_model::syntax;
use flick_vm::engine::{prepare, translation_certificate};
use flick_vm::plugins::encode_bytecode;
use sha2::{Digest, Sha256};

use super::spec_policy::{described, spec};
use crate::common::{example, project as written};

const GATE: &str = include_str!("../../../flick-core/src/ir/lower/contracts/replay_tests/Gate.fl");
const CONTRACT: &str = include_str!("../../../formal/FormalCert/Gen/Contract.lean");
const PROOF: &str = include_str!("../../../formal/FormalCert/Gate.lean");
const LEAN: &str = include_str!("../../../formal/lean-toolchain");

fn sha(bytes: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

/// `Shop.Gate.admit` of `text`, and what the compiler and the VM make of it.
fn built(at: &str, text: &str, release: bool) -> (Function, Vec<Artifact>) {
    let dir = written(at, &[("src/Shop/Gate.fl", text)]);
    let dir = fs::canonicalize(dir).expect("the project");
    let mut sources = SourceMap::default();
    let roots = [project::normalize(&dir.join("src/Shop/Gate.fl"))];
    let (diagnostics, compilation) = project::compile(&Files, &mut sources, None, &roots);
    let errors = diagnostics.iter().filter(|d| d.severity == Severity::Error);
    assert_eq!(errors.count(), 0, "{diagnostics:?}");

    let origins = PackageOrigins::new("workspace:shop").expect("a package");
    let options = SidecarOptions::new().with_checkout_root(&dir);
    let (program, sidecar) = compilation
        .materialize_program_with_sidecar("flick", &sources, &origins.with_builtins(), &options)
        .expect("a sidecar");
    let source = Source {
        modules: &program.modules,
        provenance: &sidecar.provenance,
        closed: &close_modules(&program.modules, &sidecar.provenance),
        interfaces: interfaces_hash(&sidecar.contracts.modules).expect("a digest"),
        lang: &lang_types(),
    };
    let region = source.take("Shop.Gate", "admit", &[]).expect("a region");
    let shown = |wire: [u8; 36]| {
        wire.iter().fold(String::new(), |mut text, byte| {
            let _ = write!(text, "{byte:02x}");
            text
        })
    };
    let function = Function {
        module: "Shop.Gate".into(),
        name: "admit".into(),
        code: code_text(region.place().owner),
        body: shown(region.term().body.to_wire()),
        interfaces: shown(region.interfaces().to_wire()),
        profile: if release { "release" } else { "development" }.into(),
    };

    let admit = syntax::Path::new("Shop.Gate", "admit");
    let counted = run::counted_main(&compilation.modules, &admit, release).expect("lowered");
    // places and names of the source, which no instruction reads
    let program = Program {
        op_spans: BTreeMap::new(),
        debug: DebugInfo::default(),
        ..counted.program
    };
    let base = translation_certificate(&program, &counted.entry, None).expect("prepared");
    let passes = prepare(&program, &counted.entry).expect("prepared");
    let artifact = |name: &str, digest, covered| Artifact {
        name: name.into(),
        digest,
        covered,
    };
    let bytecode = |image| sha(encode_bytecode(image).expect("an image"));
    let (base, passes) = (bytecode(base.image()), bytecode(&passes));
    // the theorem is about these bytes, so it holds after passes that keep them
    let kept = base == passes;
    let artifacts = vec![
        artifact("contract", sha(CONTRACT), true),
        artifact("memory program", digest(&program), true),
        artifact("bytecode", base, true),
        artifact("bytecode after the passes", passes, kept),
    ];
    (function, artifacts)
}

fn theorem() -> Theorem {
    let (subject, artifacts) = built("gate-proved", GATE, true);
    let version = LEAN.trim().rsplit(":v").next().expect("a version");
    Theorem {
        name: "Flick.Bytecode.Gate.admit_runs".into(),
        prover: Tool {
            name: "Lean".into(),
            version: version.into(),
        },
        proof: sha(PROOF),
        subject,
        observes: "the result of each call, and that it asks nothing of the host".into(),
        artifacts,
        assumptions: [
            "the compiler reads the contract and the body from the source as they are",
            "the VM runs each instruction as `stepByte` says",
            "the two generated files have the program and the bytecode that were made",
            "the kernel of Lean, with propext, Classical.choice and Quot.sound",
        ]
        .map(Into::into)
        .into(),
        replay: ["just formal-proofs", "just lean"].map(Into::into).into(),
    }
}

/// `FLICK_GATE_EVIDENCE=FILE` keeps the file.
#[test]
fn the_evidence_of_a_theorem_names_what_it_is_about() {
    let theorem = theorem();
    let (again, artifacts) = built("gate-again", GATE, true);
    assert_eq!(theorem.stale(&again, &artifacts), None);
    assert!(theorem.artifacts.iter().all(|artifact| artifact.covered));

    let tool = Tool {
        name: "flick".into(),
        version: env!("CARGO_PKG_VERSION").into(),
    };
    let report = Report {
        theorems: vec![theorem],
        ..Report::new(tool, Vec::new())
    };
    let file = serde_json::to_string_pretty(&report).expect("JSON") + "\n";
    described(&file);
    assert_eq!(Report::read(&file), Ok(report));
    if let Some(path) = env::var_os("FLICK_GATE_EVIDENCE") {
        fs::write(path, file).expect("write the evidence");
    }
}

/// Each change is one that the program could have had, and each answer the
/// first part that is not as it was.
#[test]
fn a_change_of_the_function_leaves_the_theorem_about_nothing() {
    let theorem = theorem();
    let stale = |at: &str, from: &str, to: &str| {
        let text = GATE.replace(from, to);
        assert_ne!(text, GATE, "{at}");
        let (function, artifacts) = built(at, &text, true);
        theorem.stale(&function, &artifacts)
    };
    let part = |part: &str| Some(format!("the {part} of the function"));
    let helper = stale("gate-helper", "not shut", "shut");
    assert_eq!(helper, part("code it reaches"));
    let branch = stale("gate-branch", "else true", "else false");
    assert_eq!(branch, part("body"));
    let type_ = "\ntype Extra = | Extra\n\nopposite :";
    assert_eq!(
        stale("gate-types", "\nopposite :", type_),
        part("declarations")
    );
    // the same program, moved and with other names
    let moved = stale("gate-moved", "\nadmit :", "\n\n// who may come in\nadmit :");
    assert_eq!(moved, None);
    assert_eq!(stale("gate-names", "shut", "closed"), None);

    let (function, artifacts) = built("gate-development", GATE, false);
    assert_eq!(theorem.stale(&function, &artifacts), part("profile"));
    // the bytecode of the other profile under the name of this one
    let mut other = theorem.artifacts.clone();
    other[2].digest.clone_from(&artifacts[2].digest);
    let bytecode = Some("`bytecode`".to_owned());
    assert_eq!(theorem.stale(&theorem.subject, &other), bytecode);
    other[2].covered = false;
    assert_eq!(theorem.stale(&theorem.subject, &other), bytecode);
}

/// A reader refuses a theorem that says less than it has to, and Flick does
/// not take a theorem for something that it checked.
#[test]
fn a_theorem_is_no_check_of_flick() {
    let file = include_str!("evidence-v1-theorem.json");
    let refused = |change: &dyn Fn(&mut Theorem)| {
        let mut report = Report::read(file).expect("a file of this version");
        change(&mut report.theorems[0]);
        Report::read(&serde_json::to_string(&report).expect("JSON")).err()
    };
    let has = |what: &str| {
        let name = "Flick.Bytecode.Gate.admit_runs";
        Some(format!("the theorem `{name}` has {what}"))
    };
    assert_eq!(refused(&|_| {}), None);
    assert_eq!(
        refused(&|t| t.artifacts.clear()),
        has("nothing that it is about")
    );
    assert_eq!(
        refused(&|t| t.artifacts[1].covered = false),
        has("a gap between the things that it is about")
    );
    assert_eq!(refused(&|t| t.assumptions.clear()), has("no assumptions"));
    assert_eq!(
        refused(&|t| t.replay.clear()),
        has("no way to check it again")
    );
    let proved = file.replace("\"proof\":", "\"proved\": true,\n      \"proof\":");
    let why = Report::read(&proved).expect_err("a field for success");
    assert!(why.contains("unknown field `proved`"), "{why}");

    let dir = example("verified-upload", "examples/verified-upload-theorem");
    fs::write(Path::new(&dir).join("found.json"), file).expect("write");
    let [said, _] = spec(&dir, &["replay", "found.json"], 1);
    for part in [
        "none  Flick.Bytecode.Gate.admit_runs\n      Lean 4.35.0 checks it, and Flick does not. Run:\n        just formal-proofs\n        just lean\n",
        "0 the same, 0 not; 1 not enough to pass",
    ] {
        assert!(said.contains(part), "{part}: {said}");
    }
}
