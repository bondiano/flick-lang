//! Lean certificates of the programs of the generator
//! (`docs/formal/certificates.md`): the model checks a program, and
//! `flick_model::cert` writes its typing as a proof `lake build` checks.
//! `formal/FormalCert/GenSig.lean` and the golden certificates of
//! `formal/FormalCert/Gen/Golden.lean` are what the model writes (`just
//! formal-certs`); the forms the certificates do not write yet, over a fixed
//! run of programs, are `cert_gaps.txt`, and the list may only shrink.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::{env, fs};

use flick_model::cert::{certificate, sig::Sig};
use flick_model::check::Checker;
use flick_model::decls::Decls;
use flick_model::generate::{self, Program};
use flick_model::run;
use flick_model::syntax::{self, Con, Const, Lit, Name, Term};
use flick_model::types::{Row, Scheme, Stage, Type};

/// How many certificates `Golden.lean` has.
const GOLDEN: usize = 32;

/// Programs of the fixed run whose certificates were once wrong, which
/// `Kept.lean` keeps: 435 and 1929 put a closure over a region into the
/// opaque `Fixtures.Sealed`, data with hidden storage, 570 matches the `x`
/// of a `try` by an error its body does not raise, and 1090 calls a local
/// generalized over the capture row such data takes, at an instance.
const KEPT: [usize; 4] = [435, 570, 1090, 1929];

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn decls() -> Decls {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/generate/Gen.fl");
    let modules = run::compile(&file).expect("Gen.fl compiles");
    run::decls(&modules)
}

/// The programs of a fixed run: choices of a xorshift from one seed.
fn programs(n: usize) -> impl Iterator<Item = (usize, Program)> {
    let mut x: u64 = 0x2545_f491_4f6c_dd1d;
    let mut next = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        u32::try_from(x >> 32).expect("32 bits")
    };
    (0..n).map(move |i| {
        let len = next() % 80;
        let choices: Vec<u32> = (0..len).map(|_| next()).collect();
        (i, generate::program(&choices))
    })
}

/// The certificate of `p`, or why it has none.
fn certify(decls: &Decls, sig: &Sig, name: &str, p: &Program) -> Result<String, String> {
    let trace = Checker::new(decls)
        .check_top_traced(&p.term, &p.scheme)
        .map_err(|_| "the model rejects it".to_owned())?;
    certificate(name, p, &trace, sig)
}

/// `task { provide (Layer.succeed Box { take = fun u -> 1 }) { Box.take () } }`: a service
/// with a parameter, provided and asked at `Box Int`, so its certificate types the handler and
/// the operation at the instance (`Cert.typ_provide`, `Cert.typ_op` at `us`).
fn at_instance() -> Program {
    let boxed = syntax::Path::new("Fixtures", "Box");
    let record = Term::Record(Rc::from([(
        Name::from("take"),
        Term::lam("u", Term::Lit(Lit::Int(1))),
    )]));
    let layer = Term::app(Term::konst(Const::LayerSucceed(boxed.clone())), record);
    let ask = Term::app(Term::konst(Const::Ask(boxed)), Term::unit());
    let take = Term::app(Term::Field(Rc::new(ask), "take".into()), Term::unit());
    let int = Rc::new(Type::con("Prelude", "Int"));
    Program {
        scheme: Scheme::new(Vec::new(), Type::Eff(Row::none(), Row::none(), int)),
        term: Term::Task(Rc::new(Term::Provide(Rc::new(layer), Rc::new(take)))),
    }
}

/// A cell of a function and a cell of an option of one, written and read: bare code in a cell
/// admits the owner element whatever the capacity of the cell (`Bounded` in `elide.rs`).
fn cells_of_functions() -> Program {
    let int = Rc::new(Type::con("Prelude", "Int"));
    let code = Type::Fun(int.clone(), Stage::Pure, int);
    let some = Rc::new(Con {
        ty: syntax::Path::new("Prelude", "Option"),
        name: "Some".into(),
        arity: 1,
        dicts: 0,
    });
    let some = |e| Term::app(Term::konst_con(some.clone()), e);
    let returns = |n| Term::lam("x", Term::Lit(Lit::Int(n)));
    let cell = |x: &str, t: Type, e, then| {
        let t = Scheme::new(Vec::new(), Type::Ref(Rc::new(t)));
        let make = Term::app(Term::konst(Const::RefMake), e);
        Term::Let(x.into(), Some(Rc::new(t)), Rc::new(make), Rc::new(then))
    };
    let set = |x: &str, e, then| {
        let set = Term::apps(Term::konst(Const::RefSet), [Term::Var(x.into()), e]);
        Term::Let("_".into(), None, Rc::new(set), Rc::new(then))
    };
    let get = Term::app(Term::konst(Const::RefGet), Term::Var("one".into()));
    let read = Term::app(get, Term::Lit(Lit::Int(0)));
    let maybe = Type::app(Type::con("Prelude", "Option"), code.clone());
    let sets = set("one", returns(2), set("maybe", some(returns(3)), read));
    let body = cell(
        "one",
        code,
        returns(1),
        cell("maybe", maybe, some(returns(1)), sets),
    );
    let int = Rc::new(Type::con("Prelude", "Int"));
    Program {
        scheme: Scheme::new(Vec::new(), Type::Eff(Row::io(), Row::none(), int)),
        term: Term::Task(Rc::new(body)),
    }
}

/// The source of `p` as a comment above its certificate.
fn comment(p: &Program) -> String {
    let source = generate::source(p);
    let program = source.split("\nprogram :").nth(1).unwrap_or("");
    format!(
        "-- program :{}\n",
        program.trim_end().replace('\n', "\n-- ")
    )
}

fn file(header: &str, body: &str) -> String {
    format!(
        "-- Code generated by `just formal-certs`. DO NOT EDIT.\n\nimport FormalCert.Match\n\n{header}\
         namespace Flick.Cert.Golden\n\nopen Flick Flick.Cert\n\n{body}end Flick.Cert.Golden\n"
    )
}

/// `text` is the file at `path` of the repository; with
/// `FLICK_FORMAL_CERTS` set it becomes so.
fn fresh(path: &str, text: &str) {
    let path = repo().join(path);
    if env::var_os("FLICK_FORMAL_CERTS").is_some() {
        fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        fs::write(&path, text).expect("write");
    }
    let committed = fs::read_to_string(&path).unwrap_or_default();
    assert!(
        committed == text,
        "{} is stale: run `just formal-certs`",
        path.display()
    );
}

#[test]
fn the_certificates_are_fresh() {
    let decls = decls();
    let sig = Sig::of(&decls);
    fresh("formal/FormalCert/GenSig.lean", &sig.lean());
    let mut body = String::new();
    let mut count = 0;
    for (i, p) in programs(4000) {
        if count == GOLDEN {
            break;
        }
        if let Ok(cert) = certify(&decls, &sig, &format!("program{i}"), &p) {
            body.push_str(&comment(&p));
            body.push_str(&cert);
            body.push('\n');
            count += 1;
        }
    }
    assert_eq!(count, GOLDEN, "too few programs have a certificate");
    let header = "/-!\n# Golden certificates\n\nThe first programs of a fixed run of the model's generator that have a certificate\n\
                  (`flick-model/tests/certs.rs`), each above its typing in the core.\n-/\n\n";
    fresh("formal/FormalCert/Gen/Golden.lean", &file(header, &body));
    let mut kept = String::new();
    for (i, p) in programs(KEPT[KEPT.len() - 1] + 1).filter(|(i, _)| KEPT.contains(i)) {
        let cert = certify(&decls, &sig, &format!("program{i}"), &p).expect("a certificate");
        kept.push_str(&comment(&p));
        kept.push_str(&cert);
        kept.push('\n');
    }
    let header = "set_option maxHeartbeats 400000\n\n/-!\n# Kept certificates\n\nPrograms of the fixed run of \
                  the model's generator whose certificates were once wrong\n(`flick-model/tests/certs.rs`), \
                  each above its typing in the core.\n-/\n\n";
    fresh("formal/FormalCert/Gen/Kept.lean", &file(header, &kept));
    let instances = [("box_int", at_instance()), ("cells", cells_of_functions())]
        .map(|(name, p)| {
            let cert = certify(&decls, &sig, name, &p).expect("a certificate");
            format!("{}{cert}\n", comment(&p))
        })
        .concat();
    let header = "/-!\n# Programs at an instance\n\nA service with a parameter provided and asked at \
                  `Box Int`, and cells of functions\n(`flick-model/tests/certs.rs`).\n-/\n\n";
    fresh(
        "formal/FormalCert/Gen/Instances.lean",
        &file(header, &instances),
    );
}

/// `reason -> count` of `cert_gaps.txt`.
fn gaps() -> BTreeMap<String, usize> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cert_gaps.txt");
    fs::read_to_string(path)
        .unwrap_or_default()
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| {
            let (n, reason) = l.split_once(' ').expect("`<count> <reason>`");
            (reason.to_owned(), n.parse().expect("a count"))
        })
        .collect()
}

/// The forms a fixed run of programs needs and the certificates do not
/// write: exactly `cert_gaps.txt`, so a new gap fails and a closed one is
/// taken off the list. The certificates go to `target/certs/Batch/`, which
/// `just model-certs` checks with Lean.
#[test]
#[ignore = "certifies a run of generated programs; run `just model-certs`"]
fn certificates_of_generated_programs() {
    let n = env::var("CERT_PROGRAMS")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(500);
    let decls = decls();
    let sig = Sig::of(&decls);
    let mut certs = Vec::new();
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    for (i, p) in programs(n) {
        match certify(&decls, &sig, &format!("program{i}"), &p) {
            Ok(cert) => certs.push(cert + "\n"),
            Err(why) => *reasons.entry(why).or_default() += 1,
        }
    }
    // Lean keeps what it checked of a file to its end: 2000 certificates in
    // one file take more memory than a CI runner has
    let dir = repo().join("target/certs/Batch");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("target/certs/Batch");
    // a certificate's tactics share the budget of one declaration
    let header = "set_option maxHeartbeats 400000\n\n";
    for (i, part) in certs.chunks(50).enumerate() {
        fs::write(
            dir.join(format!("{i:03}.lean")),
            file(header, &part.concat()),
        )
        .expect("write");
    }
    println!("{} of {n} programs have a certificate", certs.len());
    if n == 500 {
        let listed = gaps();
        let mut lines: Vec<String> = reasons.iter().map(|(r, c)| format!("{c} {r}")).collect();
        lines.sort();
        assert_eq!(
            reasons,
            listed,
            "the gaps changed; `cert_gaps.txt` would be:\n{}",
            lines.join("\n")
        );
    }
}

#[test]
fn closed_record_spread_has_a_core_certificate() {
    use flick_model::types::Fields;
    let decls = decls();
    let sig = Sig::of(&decls);
    let result = Type::Record(Fields {
        fields: BTreeMap::from([
            (Name::from("keep"), Type::con("Prelude", "Int")),
            (Name::from("value"), Type::con("Prelude", "String")),
        ]),
        tail: None,
        excluded: BTreeSet::new(),
    });
    let base = Term::Record(Rc::from([
        (Name::from("value"), Term::Lit(Lit::Int(1))),
        (Name::from("keep"), Term::Lit(Lit::Int(2))),
    ]));
    let right = Term::Record(Rc::from([(
        Name::from("value"),
        Term::string("replacement"),
    )]));
    let program = Program {
        scheme: Scheme::new(Vec::new(), result),
        term: Term::Let(
            "base".into(),
            None,
            Rc::new(base),
            Rc::new(Term::Overlay(
                Rc::new(Term::Var("base".into())),
                Rc::new(right),
            )),
        ),
    };
    let proof = certify(&decls, &sig, "closed_record_spread", &program)
        .expect("closed record spread elaborates to certified lets and projections");
    assert!(proof.contains("(.let_"), "{proof}");
    assert!(proof.contains("(.proj"), "{proof}");
    assert!(
        !proof.contains("Overlay"),
        "the core uses the proved elaboration"
    );
    let target = repo().join("target/certs/RecordSpread.lean");
    fs::create_dir_all(target.parent().expect("certificate directory"))
        .expect("create certificate directory");
    fs::write(target, file("", &proof)).expect("write closed record spread certificate");
}

#[test]
fn record_spread_certificate_rechecks_unconstrained_field_types() {
    let decls = decls();
    let sig = Sig::of(&decls);
    let left = Term::Record(Rc::from([
        (Name::from("ignored"), Term::lam("x", Term::Var("x".into()))),
        (Name::from("kept"), Term::Lit(Lit::Int(1))),
    ]));
    let right = Term::Record(Rc::from([(Name::from("kept"), Term::Lit(Lit::Int(2)))]));
    let program = Program {
        scheme: Scheme::new(Vec::new(), Type::con("Prelude", "Int")),
        term: Term::Field(
            Rc::new(Term::Overlay(Rc::new(left), Rc::new(right))),
            "kept".into(),
        ),
    };
    let proof = certify(&decls, &sig, "unconstrained_spread", &program)
        .expect("unconstrained field types must belong to the reconstruction checker");
    assert!(proof.contains("(.lam"), "{proof}");
    let target = repo().join("target/certs/UnconstrainedSpread.lean");
    fs::create_dir_all(target.parent().expect("certificate directory"))
        .expect("create certificate directory");
    fs::write(target, file("", &proof)).expect("write unconstrained spread certificate");
}

#[test]
fn record_spread_certificate_preserves_local_polymorphism() {
    let decls = decls();
    let sig = Sig::of(&decls);
    let copied = Term::Overlay(
        Rc::new(Term::Record(Rc::from([]))),
        Rc::new(Term::Record(Rc::from([(
            Name::from("id"),
            Term::lam("x", Term::Var("x".into())),
        )]))),
    );
    let apply = |value| {
        Term::app(
            Term::Field(Rc::new(Term::Var("copied".into())), "id".into()),
            value,
        )
    };
    let program = Program {
        scheme: Scheme::new(
            Vec::new(),
            Type::Tuple(Rc::from([
                Type::con("Prelude", "Int"),
                Type::con("Prelude", "Bool"),
            ])),
        ),
        term: Term::Let(
            "copied".into(),
            None,
            Rc::new(copied),
            Rc::new(Term::Tuple(Rc::from([
                apply(Term::Lit(Lit::Int(1))),
                apply(Term::Lit(Lit::Bool(true))),
            ]))),
        ),
    };
    let proof = certify(&decls, &sig, "polymorphic_spread", &program)
        .expect("a local spread result stays polymorphic during reconstruction");
    let target = repo().join("target/certs/PolymorphicSpread.lean");
    fs::create_dir_all(target.parent().expect("certificate directory"))
        .expect("create certificate directory");
    fs::write(target, file("", &proof)).expect("write polymorphic spread certificate");
}
