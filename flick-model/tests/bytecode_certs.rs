//! Lean recomputation certificates for tier 1's base translation.
//!
//! For every memory IR corpus case and a batch of generated programs, Rust
//! prepares the counted program without fusion and writes the program and its
//! bytecode to `target/certs/Bytecode/`; Lean recomputes the translation and
//! must find the same bytecode. `target/certs/BytecodeBad/` holds one corpus
//! certificate with one emitted instruction changed, which Lean must reject.
//! `just model-certs` checks both directories.
//!
//! `formal/FormalCert/Gen/Gate.lean` keeps the program and the bytecode of one
//! function with a contract, for the theorem that joins the two
//! (`formal/FormalCert/Gate.lean`, which `just lean` checks).

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::{env, fs};

use flick_core::ir::Lit;
use flick_core::ir::memory::{
    Block, CField, CStructField, CStructForm, CStructLayout, Exit, Function, Global, Instruction,
    Name, Operation, Program, ValueRep,
};
use flick_core::opt::perceus;
use flick_model::{run, syntax};
use flick_vm::engine::{
    TranslationCertificate, execute_prepared_outcome, render_lean_certificates,
    translation_certificate,
};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome, Value};
use memory_cases::{MEMORY_SOURCE_CASES, generated_programs, sanitize_ident};

#[path = "support/memory_cases.rs"]
mod memory_cases;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn corpus_certificate(case: &str) -> TranslationCertificate {
    let modules = run::compile(&repo().join(format!("tests/run/{case}.fl")))
        .unwrap_or_else(|e| panic!("compile {case}: {e}"));
    let main = run::main_of(&modules).expect("main export");
    let counted =
        run::counted_main(&modules, &main, false).unwrap_or_else(|e| panic!("lower {case}: {e}"));
    translation_certificate(&counted.program, &counted.entry, counted.root.as_ref())
        .unwrap_or_else(|e| panic!("prepare {case}: {e}"))
}

fn write_batches(dir: &Path, prefix: &str, certificates: &[(String, TranslationCertificate)]) {
    for (index, chunk) in certificates.chunks(4).enumerate() {
        let refs: Vec<(&str, &TranslationCertificate)> =
            chunk.iter().map(|(name, c)| (name.as_str(), c)).collect();
        fs::write(
            dir.join(format!("{prefix}_{index:03}.lean")),
            render_lean_certificates(&refs),
        )
        .expect("write bytecode certificate");
    }
}

#[test]
fn the_corruption_hook_changes_one_instruction() {
    let mut certificate = corpus_certificate("bootstrap/hello");
    let good = certificate.render_lean("hello");
    assert!(certificate.corrupt_one_instruction());
    let bad = certificate.render_lean("hello");
    let differing: Vec<_> = good
        .lines()
        .zip(bad.lines())
        .filter(|(g, b)| g != b)
        .collect();
    assert_eq!(differing.len(), 1, "only the bytecode line changes");
    assert!(differing[0].0.starts_with("def image"));
}

/// Writes certificates for the corpus and generated programs, and one
/// corrupted certificate; `just model-certs` checks them with Lean.
#[test]
#[ignore = "writes Lean certificates; run `just model-certs`"]
fn base_translation_certificates_for_lean() {
    let out_dir = repo().join("target/certs/Bytecode");
    let bad_dir = repo().join("target/certs/BytecodeBad");
    for dir in [&out_dir, &bad_dir] {
        let _ = fs::remove_dir_all(dir);
        fs::create_dir_all(dir).expect("create certificate dir");
    }

    let corpus: Vec<(String, TranslationCertificate)> = MEMORY_SOURCE_CASES
        .iter()
        .map(|case| {
            (
                format!("corpus_{}", sanitize_ident(case)),
                corpus_certificate(case),
            )
        })
        .collect();
    write_batches(&out_dir, "corpus", &corpus);

    let generated: Vec<(String, TranslationCertificate)> = generated_programs(20)
        .into_iter()
        .map(|(i, counted)| {
            let certificate =
                translation_certificate(&counted.program, &counted.entry, counted.root.as_ref())
                    .unwrap_or_else(|e| panic!("prepare generated program {i}: {e}"));
            (format!("generated_{i:03}"), certificate)
        })
        .collect();
    assert!(
        generated.len() >= 10,
        "expected at least 10 generated programs, got {}",
        generated.len()
    );
    write_batches(&out_dir, "generated", &generated);
    let c_structs = [("c_structs".to_owned(), c_struct_certificate())];
    write_batches(&out_dir, "c_structs", &c_structs);

    let mut corrupted = corpus_certificate(MEMORY_SOURCE_CASES[0]);
    assert!(corrupted.corrupt_one_instruction());
    fs::write(
        bad_dir.join("corrupted_instruction.lean"),
        render_lean_certificates(&[("corrupted_instruction", &corrupted)]),
    )
    .expect("write corrupted certificate");

    let instructions: usize = corpus
        .iter()
        .chain(&generated)
        .chain(&c_structs)
        .map(|(_, c)| c.instructions())
        .sum();
    println!(
        "Emitted {} corpus and {} generated bytecode certificates ({instructions} instructions) and 1 corrupted certificate",
        corpus.len(),
        generated.len(),
    );
}

/// The source that the contract of `FormalCert/Gen/Contract.lean` is read from.
const GATE: &str = include_str!("../../flick-core/src/ir/lower/contracts/replay_tests/Gate.fl");

/// The counted program of `Shop.Gate.admit` and nothing else.
fn gate(text: &str, release: bool) -> (Program, Name) {
    let modules = run::compile_source(text).unwrap_or_else(|e| panic!("compile the gate: {e}"));
    let admit = syntax::Path::new("Shop.Gate", "admit");
    let counted = run::counted_main(&modules, &admit, release).expect("lower the gate");
    (counted.program, counted.entry)
}

/// The programs that `FormalCert/Gate.lean` compares with the contract: as
/// both profiles lower them, and with another helper.
#[test]
fn the_gate_is_kept_as_it_is_compiled() {
    let other = GATE.replace("not shut", "shut");
    assert_ne!(other, GATE, "the helper");
    let mut kept = String::from(
        "import Formal.Bytecode\n\n\
         /-! Generated by `just formal-proofs` from\n\
         `flick-core/src/ir/lower/contracts/replay_tests/Gate.fl`: DO NOT EDIT.\n\n\
         The memory program of `Shop.Gate.admit`, and the bytecode that the VM makes of it without\n\
         fusion: `release` and `development` are the two profiles, and in `other_way` the helper\n\
         `opposite` returns its argument. `admit` is function 1. -/\n\n\
         namespace Flick.Bytecode.Gate\n\n\
         open Flick.MemoryMachine\n",
    );
    for (name, text, release) in [
        ("release", GATE, true),
        ("development", GATE, false),
        ("other_way", other.as_str(), true),
    ] {
        let (program, entry) = gate(text, release);
        let certificate = translation_certificate(&program, &entry, None).expect("prepare");
        let _ = write!(kept, "\n{}", certificate.render_lean(name));
    }
    kept.push_str("\nend Flick.Bytecode.Gate\n");
    let path = repo().join("formal/FormalCert/Gen/Gate.lean");
    if env::var_os("FLICK_FORMAL_PROOFS").is_some() {
        fs::write(&path, &kept).expect("write the gate");
    } else {
        let old = fs::read_to_string(&path).unwrap_or_default();
        assert!(
            old == kept,
            "{} is stale: run `just formal-proofs`",
            path.display()
        );
    }
}

/// The VM itself, on the bytecode that the theorem is about. What is expected
/// is written by hand.
#[test]
fn the_vm_admits_when_the_gate_is_open() {
    for release in [true, false] {
        let (program, entry) = gate(GATE, release);
        let certificate = translation_certificate(&program, &entry, None).expect("prepare");
        for (closed, open) in [(false, true), (true, false)] {
            let mut heap = Heap::new();
            let arguments = vec![Value::Bool(closed)];
            let image = certificate.image();
            let report = execute_prepared_outcome(
                &mut heap,
                image,
                arguments,
                1000,
                HostMode::Deterministic,
            );
            println!("{closed} {open} {:?}", report.outcome);
            assert!(
                matches!(report.outcome, ProgramOutcome::Returned(Value::Bool(b)) if b == open)
            );
        }
    }
}

/// A program whose constructor and record carry `ValueRep::CStruct`, which
/// native VM lowering gives plain-data `@c` structs; corpus programs have none.
fn c_struct_certificate() -> TranslationCertificate {
    let field = |offset, ty| CStructField { offset, ty };
    let c_structs = vec![
        CStructLayout {
            form: CStructForm::Tagged {
                tag: "App.Vec2".into(),
            },
            size: 16,
            align: 8,
            fields: vec![field(0, CField::Float64), field(8, CField::Int32)],
        },
        CStructLayout {
            form: CStructForm::Record {
                name: "App.Flat".into(),
                labels: vec!["a".into(), "b".into()],
            },
            size: 8,
            align: 4,
            fields: vec![field(0, CField::Int32), field(4, CField::Int32)],
        },
    ];
    let let_op = |binding, value| Instruction::Let { binding, value };
    let main = Function {
        params: vec![],
        body: Block {
            instructions: vec![
                let_op(0, Operation::Literal(Lit::Float(1.5))),
                let_op(1, Operation::Literal(Lit::Int(2))),
                let_op(
                    2,
                    Operation::Construct {
                        tag: "App.Vec2".into(),
                        fields: vec![0, 1],
                        rep: ValueRep::CStruct(0),
                        layout: None,
                    },
                ),
                let_op(
                    3,
                    Operation::Project {
                        object: 2,
                        field: 1,
                        rep: ValueRep::CStruct(0),
                    },
                ),
                let_op(
                    4,
                    Operation::Record {
                        fields: vec![("a".into(), 3), ("b".into(), 3)],
                        rep: ValueRep::CStruct(1),
                    },
                ),
                let_op(
                    5,
                    Operation::Field {
                        object: 4,
                        field: "b".into(),
                    },
                ),
            ],
            exit: Exit::Return(5),
        },
    };
    let entry = Name::new("App", "main");
    let program = Program {
        functions: BTreeMap::from([(0, perceus::insert(&main).expect("valid main"))]),
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        c_structs,
        ..Program::default()
    };
    let certificate = translation_certificate(&program, &entry, None).expect("prepare");
    assert!(
        render_lean_certificates(&[("c_structs", &certificate)]).contains("(.cStruct 1)"),
        "the record keeps its C struct rep"
    );
    certificate
}
