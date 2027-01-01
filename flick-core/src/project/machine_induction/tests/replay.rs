//! Proofs of machines as a Lean replay (`just formal-proofs`). The compiler
//! reads a machine with its spec as it does those of a user. Lean makes the two
//! questions from the machine and the conditions, so another way to ask them
//! here fails there, and checks the certificates again.

use std::fmt::Write as _;
use std::path::Path;
use std::rc::Rc;
use std::{env, fs};

use super::super::{ACCEPTED, BUDGETS, Goal, Nothing, REJECTED, Shape, lang_types, on_deep_stack};
use super::read;
use crate::ir::replay::{Names, lines};
use crate::logic::contract::lean::{int, list};
use crate::logic::contract::{
    ContractCert, ContractFailure, ContractSpec, PathCert, Value, VerifiedContracts,
    check_contract_cert_with_budgets, prove_contract_with_budgets,
};
use crate::logic::{DOMAIN_V2, Data, Ty};

const MACHINE: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Upload {
  data { used : Int; left : Int }
  initial Open { used = 0; left = 1000 }

  event Append { size : Int } | Finish

  command Store Int

  state Open | Done

  on Open + Append { size } when size > 0 && size <= data.left
    -> stay { used = data.used + size; left = data.left - size } emit Store size
  on Open + Finish -> Done
  otherwise reject
}
";

const SPEC: &str = "module App.Rules exposing (..)

import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec Rules for Upload {
  invariant \"within the budget\" on state = state.used <= 1000

  invariant \"all is counted\" on state = state.used + state.left == 1000

  invariant \"nothing below zero\" on state = state.used >= 0 && state.left >= 0

  invariant \"done is the end\" on before, event, after =
    before.phase != Upload.Done || after.phase == Upload.Done

  invariant \"stores what it counts\" on before, event, after, commands =
    match commands with
    | [Upload.Store size] -> after.used == before.used + size
    | _ -> after.used == before.used
}
";

/// A change of the machine or the spec that leaves no proof.
struct Edit {
    name: &'static str,
    why: &'static str,
    from: &'static str,
    to: &'static str,
}

const EDITS: [Edit; 4] = [
    Edit {
        name: "other_start",
        why: "The machine starts with one byte less than it counts",
        from: "left = 1000 }",
        to: "left = 999 }",
    },
    Edit {
        name: "no_guard",
        why: "It takes more than is left",
        from: "size > 0 && size <= data.left",
        to: "size > 0",
    },
    Edit {
        name: "opened_again",
        why: "An upload that is done goes on",
        from: "  otherwise reject",
        to: "  on Done + Finish -> Open\n  otherwise reject",
    },
    Edit {
        name: "no_lemma",
        why: "The machine is right, and nothing says that all bytes are counted",
        from: "  invariant \"all is counted\" on state = state.used + state.left == 1000\n\n",
        to: "",
    },
];

/// What is asked of a function, with its body.
struct Asked {
    name: &'static str,
    spec: ContractSpec,
    body: Goal,
}

/// A machine with its conditions, and the two questions about them.
struct Found {
    /// The types of the state, the input, the commands and the decision.
    types: [Ty; 4],
    free: Vec<(Rc<str>, Ty)>,
    /// Each condition, and whether it is of a state.
    conditions: Vec<(Goal, bool)>,
    asked: [Asked; 2],
    data: Data,
}

type Checked<T> = Result<T, ContractFailure>;

impl Found {
    fn new(machine: &str, spec: &str) -> Self {
        read([machine, spec], |_, proof, clauses| {
            let all: Vec<_> = clauses.iter().collect();
            let terms = &proof.terms;
            let of = [&terms.state, &terms.input, &terms.commands, &proof.decision];
            let first = (proof.first_asked(&all), &proof.first);
            let step = (proof.step_asked(&clauses, &all), &proof.body);
            Self {
                types: of.map(Shape::ty),
                free: first.0.params.clone(),
                conditions: (clauses.iter())
                    .map(|clause| (clause.holds.clone(), clause.of_state))
                    .collect(),
                data: proof.data(),
                asked: [("first", first), ("step", step)].map(|(name, (spec, body))| Asked {
                    name,
                    spec,
                    body: body.clone(),
                }),
            }
        })
    }

    fn prove(&self, asked: &Asked) -> Checked<PathCert> {
        let (known, lang) = (VerifiedContracts::new(), lang_types());
        let Asked { spec, body, .. } = asked;
        prove_contract_with_budgets(spec, body, &self.data, &Nothing, &known, &lang, BUDGETS)
            .map(|cert| cert.root)
    }

    fn check(&self, asked: &Asked, root: &PathCert) -> Checked<()> {
        let (known, lang) = (VerifiedContracts::new(), lang_types());
        let cert = ContractCert {
            domain: DOMAIN_V2,
            root: root.clone(),
        };
        let Asked { spec, body, .. } = asked;
        check_contract_cert_with_budgets(
            spec, body, &cert, &self.data, &Nothing, &known, &lang, BUDGETS,
        )
    }

    /// Arguments at which the contract is false.
    fn breaking(&self, asked: &Asked) -> Option<Vec<Value>> {
        let found = match self.prove(asked).err()? {
            ContractFailure::Postcondition { counterexample, .. }
            | ContractFailure::Overflow { counterexample, .. } => counterexample,
            other => panic!("{other:?}"),
        };
        let found = found.map_or_default(|found| found.bindings);
        let value = |(name, ty): &(Rc<str>, Ty)| {
            let given = found.iter().find(|(of, _)| **of == **name);
            let given = given.map_or(&Value::Any, |(_, value)| value);
            let whole = given.complete(ty, &self.data, &lang_types());
            whole.expect("a value of the type")
        };
        Some(asked.spec.params.iter().map(value).collect())
    }
}

fn value(names: &Names, value: &Value) -> String {
    match value {
        Value::Int(n) => format!("(.int {})", int(*n)),
        Value::Bool(b) => format!("(.bool {b})"),
        Value::Unit | Value::Any => ".unit".to_owned(),
        Value::Con(ctor, fields) => {
            let fields = list(fields, |field| self::value(names, field));
            format!("(.con {} {fields})", names.ctor(ctor))
        }
    }
}

/// `first` and `step` as the prover was asked of them, those alone that `old`
/// has in another way.
fn functions(names: &Names, found: &Found, space: &str, old: Option<&Found>) -> String {
    let mut out = String::new();
    for (at, asked) in found.asked.iter().enumerate() {
        let shown = names.function(&asked.spec, &asked.body);
        let before = old.map(|old| &old.asked[at]);
        if before.is_none_or(|old| names.function(&old.spec, &old.body) != shown) {
            let _ = write!(out, "\ndef {space}{} : Fn where\n{shown}", asked.name);
        }
    }
    out
}

/// The machine, its conditions, and that Lean asks the same of them.
fn machine(names: &Names, found: &Found) -> String {
    let [state, input, commands, decision] = &found.types;
    let Ty::Data { module, name, .. } = decision else {
        panic!("a decision is data");
    };
    let id = |name: &str| names.id(name);
    let conditions = lines(&found.conditions, |(holds, of_state)| {
        let of = if *of_state { "state" } else { "step" };
        format!(".{of} {}", names.term(holds))
    });
    format!(
        "\ndef upload : Machine where\n  \
         names := {{ state := {}, before := {}, input := {}, after := {}, commands := {}, decision := {} }}\n  \
         state := {}\n  input := {}\n  commands := {}\n  \
         decision := {}\n  accepted := {}\n  rejected := {}\n  free := {}\n  \
         first := first.body\n  step := step.body\n\n\
         def conditions : List Condition := {conditions}\n\n\
         /-- These are the questions that Lean makes of the machine. -/\n\
         theorem asked : upload.firstFn conditions = first ∧ upload.stepFn conditions = step :=\n  \
         ⟨rfl, rfl⟩\n\n\
         theorem fits : upload.fits conditions = true := by decide +kernel\n",
        id("state"),
        id("before"),
        id("input"),
        id("after"),
        id("commands"),
        id("decision"),
        names.ty(state),
        names.ty(input),
        names.ty(commands),
        names.global(module, name),
        id(ACCEPTED),
        id(REJECTED),
        list(&found.free, |(x, ty)| format!(
            "({}, {})",
            id(x),
            names.ty(ty)
        )),
    )
}

/// What the kernel says of both certificates.
fn answers(names: &Names, found: &Found, certs: &[PathCert]) -> String {
    let each = found.asked.iter().zip(certs).map(|(asked, cert)| {
        let answer = names.answer(&|_| unreachable!("no calls"), found.check(asked, cert));
        format!("({}, {answer})", names.function_id(&asked.spec))
    });
    format!("[{}]", each.collect::<Vec<_>>().join(",\n      "))
}

fn replay(found: &Found, changed: &[(&Edit, Found)]) -> String {
    let names = Names::default();
    let [first, step] = (found.asked.each_ref()).map(|asked| names.function_id(&asked.spec));
    let mut out = "\n/-! ## An upload with a budget -/\n".to_owned();
    out.push_str(&functions(&names, found, "", None));
    out.push_str(&machine(&names, found));
    let certs = (found.asked.each_ref()).map(|asked| found.prove(asked).expect("a proof"));
    let _ = write!(
        out,
        "\ndef program : Program where\n  data := {}\n  fns := [({first}, first), ({step}, step)]\n",
        names.data(&found.data)
    );
    for (asked, cert) in found.asked.iter().zip(&certs) {
        let shown = names.cert(&|_| unreachable!("no calls"), cert);
        let _ = write!(out, "\ndef {}_cert : Cert :=\n  {shown}\n", asked.name);
    }
    let pairs = format!("[({first}, first_cert), ({step}, step_cert)]");
    let _ = write!(
        out,
        "\ntheorem accepted :\n    session program maxIndex fuel [] {pairs} =\n      {} := by\n  \
         decide +kernel\n\n\
         theorem first_meets : Meets program (upload.firstFn conditions) :=\n  \
         asked.1 ▸ session_meets (f := {first}) (c := .reached) accepted (by decide) rfl\n\n\
         theorem step_meets : Meets program (upload.stepFn conditions) :=\n  \
         asked.2 ▸ session_meets (f := {step}) (c := .reached) accepted (by decide) rfl\n\n\
         /-! ## Changes that leave no proof\n\n\
         Each is checked with the certificates above. Then come arguments that the contract allows\n\
         and at which a condition is false, so no other certificate helps. -/\n",
        answers(&names, found, &certs)
    );
    for (edit, other) in changed {
        let name = edit.name;
        let shown = functions(&names, other, &format!("{name}."), Some(found));
        let fns: Vec<String> = (other.asked.iter())
            .filter(|asked| shown.contains(&format!("def {name}.{} ", asked.name)))
            .map(|asked| {
                let id = names.function_id(&asked.spec);
                format!("({id}, {name}.{})", asked.name)
            })
            .collect();
        let _ = write!(
            out,
            "{shown}\n/-- {}. -/\ndef {name} : Program :=\n  \
             {{ program with fns := [{}] ++ program.fns }}\n\n\
             theorem {name}_old_certificates :\n    session {name} maxIndex fuel [] {pairs} =\n      \
             {} := by\n  decide +kernel\n",
            edit.why,
            fns.join(", "),
            answers(&names, other, &certs)
        );
        let broken = (other.asked.iter()).find_map(|asked| Some((asked, other.breaking(asked)?)));
        let (asked, args) = broken.expect("a contract that is false");
        let _ = write!(
            out,
            "\ntheorem {name}_false : ¬ Meets {name} {name}.{} :=\n  \
             breaks_sound (fuel := fuel) (vals := {}) rfl\n\n\
             theorem {name}_never (certs : List (Name × Cert)) (c : Coverage) :\n    \
             ({}, .ok c) ∉ session {name} maxIndex fuel [] certs :=\n  \
             session_never {name}_false rfl\n",
            asked.name,
            list(&args, |arg| value(&names, arg)),
            names.function_id(&asked.spec)
        );
    }
    format!("{}{out}\nend Flick.Contract.Gen.Machine\n", header(&names))
}

fn header(names: &Names) -> String {
    format!(
        "import Formal.Contract.Compute\nimport Formal.Contract.Machine\n\n\
         /-! Generated by `just formal-proofs` from the sources in\n\
         `flick-core/src/project/machine_induction/tests/replay.rs`: DO NOT EDIT.\n\n\
         A machine and the conditions of its spec as the compiler reads them, with the certificates\n\
         its prover finds for the first state and for a step. Each answer is the one the kernel of the\n\
         compiler gave.\n\n\
         A name is a number here, its place in `names`. -/\n\n\
         namespace Flick.Contract.Gen.Machine\n\n\
         open Flick.Omega Flick.Contract.Machine\n\n\
         deriving instance DecidableEq for Except\n\n\
         /-- The largest `usize` of the host that wrote this file. -/\n\
         def maxIndex : Nat := {}\n\n\
         /-- More than any certificate here takes. -/\n\
         def fuel : Nat := 400\n\n\
         /-- What each number stands for. -/\n\
         def names : List String := {}\n\n\
         theorem names_distinct : names.Nodup := by decide +kernel\n",
        usize::MAX,
        names.list(),
    )
}

/// The replay is what the sources and the prover give: `just formal-proofs`
/// writes it, and a change of any of them fails this until it is written again.
#[test]
fn the_proofs_of_machines_replay_in_lean() {
    let replay = on_deep_stack(|| {
        let found = Found::new(MACHINE, SPEC);
        let changed = EDITS.each_ref().map(|edit| {
            let (machine, spec) = [MACHINE, SPEC]
                .map(|text| text.replace(edit.from, edit.to))
                .into();
            assert!((&*machine, &*spec) != (MACHINE, SPEC), "{}", edit.name);
            (edit, Found::new(&machine, &spec))
        });
        replay(&found, &changed)
    });
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let path = root.join("formal/FormalCert/Gen/Machine.lean");
    if env::var_os("FLICK_FORMAL_PROOFS").is_some() {
        fs::write(&path, &replay).expect("write the replay");
    } else {
        let kept = fs::read_to_string(&path).unwrap_or_default();
        assert!(
            kept == replay,
            "{} is stale: run `just formal-proofs`",
            path.display()
        );
    }
}
