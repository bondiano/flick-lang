//! The contracts of a small project as a Lean replay (`just formal-proofs`).
//! Its sources are checked and lowered as a user's are, and so are the
//! changed ones. The prover makes each certificate; the altered ones are made
//! from those. Every answer the replay states is the one the kernel gave. The
//! arguments that break a contract are written here by hand.

mod file;
mod forgeries;
pub(crate) mod lean;

use std::collections::HashSet;
use std::path::Path;
use std::{env, fs};

use super::super::lower as lower_module;
use super::super::proofs::Modules;
use super::{
    ContractInfo, LoweredContract, Program, build_spec, extract, lang_types, lower_contracts,
    peel_body_params, prim_hint_of_ty,
};
use crate::ir::{ItemKind, Module};
use crate::logic::contract::{
    Budgets, ContractCert, ContractFailure, ContractSpec, ContractSummary, PathCert, Term,
    VerifiedContracts, admit_v2, check_contract_cert, prove_contract,
};
use crate::logic::{DOMAIN_V2, Data, Def};
use crate::project::builtins::builtin_modules_of;
use crate::types;

const STOCK: &str = include_str!("replay_tests/Stock.fl");
const ORDERS: &str = include_str!("replay_tests/Orders.fl");
const GATE: &str = include_str!("replay_tests/Gate.fl");
const CLAUSES: &str = include_str!("replay_tests/Clauses.fl");
const CIRCLE: &str = include_str!("replay_tests/Circle.fl");
const WEIGHTS: &str = include_str!("replay_tests/Weights.fl");

/// A change of one source, and what it does.
struct Edit {
    name: &'static str,
    /// What the change does, for a reader of the replay.
    why: &'static str,
    file: &'static str,
    from: &'static str,
    to: &'static str,
}

const EDITS: [Edit; 7] = [
    Edit {
        name: "returns_all",
        why: "`consume` returns `available`",
        file: "Stock",
        from: "  available - used\n",
        to: "  available\n",
    },
    Edit {
        name: "other_helper",
        why: "the helper `non_negative` admits `-1`, so the clause that names it says less",
        file: "Stock",
        from: "let non_negative n = n >= 0\n",
        to: "let non_negative n = n >= -1\n",
    },
    Edit {
        name: "less_promised",
        why: "`consume` promises only that the result is at most `available`",
        file: "Stock",
        from: "non_negative remaining && remaining + used == available",
        to: "remaining <= available",
    },
    Edit {
        name: "unguarded",
        why: "`next` has no `require`",
        file: "Stock",
        from: "  require (x < 2147483647)\n",
        to: "",
    },
    Edit {
        name: "looser_guard",
        why: "`take` passes `wanted` on without comparing it with `left`",
        file: "Orders",
        from: "wanted >= 0 && wanted <= left",
        to: "wanted >= 0",
    },
    Edit {
        name: "reopened",
        why: "`step` opens a closed order again",
        file: "Orders",
        from: "  | _ -> order\n",
        to: "  | (Closed, Take _) -> Open 0\n  | _ -> order\n",
    },
    Edit {
        name: "other_way",
        why: "the helper `opposite` returns its argument",
        file: "Gate",
        from: "not shut",
        to: "shut",
    },
];

/// The modules of a project: `Shop` as it is for 0, and with that edit of
/// [`EDITS`] made from 1 on.
fn sources(edit: usize) -> Vec<(String, String)> {
    let mut files = vec![("Stock", STOCK.to_owned()), ("Orders", ORDERS.to_owned())];
    if let Some(i) = edit.checked_sub(1) {
        let Edit { file, from, to, .. } = &EDITS[i];
        if *file == "Gate" {
            files = vec![("Gate", GATE.to_owned())];
        }
        let (_, text) = (files.iter_mut().find(|(f, _)| f == file)).expect("a file");
        assert_eq!(text.matches(from).count(), 1, "`{from}` in {file}");
        *text = text.replace(from, to);
    } else {
        files.push(("Clauses", CLAUSES.to_owned()));
        files.push(("Circle", CIRCLE.to_owned()));
        files.push(("Weights", WEIGHTS.to_owned()));
        files.push(("Gate", GATE.to_owned()));
    }
    let project = project_name(edit);
    (files.into_iter())
        .map(|(file, text)| {
            (
                format!("{project}.{file}"),
                text.replace("Shop.", &format!("{project}.")),
            )
        })
        .collect()
}

/// The unchanged project is `Shop`, the changed ones are `Shop1`, `Shop2`, …
fn project_name(edit: usize) -> String {
    if edit == 0 {
        "Shop".to_owned()
    } else {
        format!("Shop{edit}")
    }
}

/// A checked module of a project.
struct Checked {
    contracts: Vec<(LoweredContract, ContractInfo)>,
    ir: Module,
}

/// Each project with its modules in the order of the imports.
fn check_projects() -> Vec<Checked> {
    let texts: Vec<(String, String)> = (0..=EDITS.len()).flat_map(sources).collect();
    let mut all = types::builtin_sources().to_vec();
    all.extend(
        texts
            .iter()
            .map(|(name, text)| (name.as_str(), text.as_str())),
    );
    let mut out = Vec::new();
    types::check_each(&all, false, |module, typing| {
        if !texts.iter().any(|(name, _)| name == module.name) {
            return;
        }
        let lowered = lower_contracts(module, typing);
        let contracts = (typing.contracts.iter())
            .map(|info| {
                let contract = lowered.iter().find(|c| c.at == info.at).expect("lowered");
                (contract.clone(), info.clone())
            })
            .collect();
        let ir = lower_module(module, typing).expect("the module lowers");
        out.push(Checked { contracts, ir });
    });
    out
}

/// A function with a contract, and what the prover says of it.
struct Function {
    spec: ContractSpec,
    body: Term,
    data: Data,
    proof: Result<ContractCert, ContractFailure>,
    /// The contracts proved before.
    verified: VerifiedContracts,
}

/// The functions of one project, in the order they are checked, with the
/// definitions they unfold.
struct Project<'a> {
    program: Modules<'a, 'a>,
    functions: Vec<Function>,
    defs: Vec<(Def, Term)>,
}

fn project<'a>(
    prefix: &str,
    checked: &'a [Checked],
    find: &'a dyn Fn(&str) -> Option<&'a Module>,
) -> Project<'a> {
    let lang = lang_types();
    let program = Modules {
        reads: None,
        own: None,
        project: find,
        builtins: builtin_modules_of(false),
    };
    let modules =
        || (checked.iter()).filter(|m| m.ir.name.split_once('.').expect("a file").0 == prefix);
    let mut verified = VerifiedContracts::new();
    for m in modules() {
        for (_, info) in &m.contracts {
            verified.mark_unverified(m.ir.name.clone(), info.name.clone());
        }
    }
    let contracted = verified.all_contracted_keys();
    let mut functions = Vec::new();
    let mut defs: Vec<(Def, Term)> = Vec::new();
    for m in modules() {
        for (contract, info) in &m.contracts {
            let spec = build_spec(&m.ir.name, contract, info, &program, &lang).expect("a contract");
            let item = program.item(&m.ir.name, &info.name).expect("a body");
            let ItemKind::Value { body, .. } = &item.kind else {
                panic!("`{}` is no function", info.name);
            };
            let env: Vec<_> = (spec.params.iter())
                .map(|(name, ty)| (name.clone(), prim_hint_of_ty(ty, &lang)))
                .collect();
            let body = peel_body_params(body, &contract.params, contract.decl_span)
                .and_then(|b| extract(b, &env, &program, &lang).map_err(ContractFailure::Refused))
                .expect("a body of the domain");
            let mut roots = vec![&body];
            roots.extend(spec.requires.iter().chain(&spec.ensures).map(|(t, _)| t));
            let unfolded = admit_v2(&roots, &program, &contracted, &lang, spec.decl_span)
                .expect("definitions of the domain");
            for (def, term) in unfolded.defs() {
                if !defs.iter().any(|(d, _)| d == def.as_ref()) {
                    defs.push((def.as_ref().clone(), term.clone()));
                }
            }
            let before = verified.clone();
            let proof = verified.prove_and_record(&spec, &body, &info.data, &program, &lang);
            functions.push(Function {
                spec,
                body,
                data: info.data.clone(),
                proof,
                verified: before,
            });
        }
    }
    Project {
        program,
        functions,
        defs,
    }
}

impl Project<'_> {
    fn function(&self, name: &str) -> &Function {
        (self.functions.iter().find(|f| f.spec.name == name))
            .unwrap_or_else(|| panic!("no function `{name}`"))
    }

    fn cert(&self, name: &str) -> PathCert {
        match &self.function(name).proof {
            Ok(cert) => cert.root.clone(),
            Err(failure) => panic!("`{name}` is not proved: {failure:?}"),
        }
    }

    /// What the kernel says of a certificate of the function.
    fn check(&self, name: &str, root: PathCert, verified: &VerifiedContracts) -> Answer {
        let f = self.function(name);
        let cert = ContractCert {
            domain: DOMAIN_V2,
            root,
        };
        let lang = lang_types();
        check_contract_cert(
            &f.spec,
            &f.body,
            &cert,
            &f.data,
            &self.program,
            verified,
            &lang,
        )
    }

    /// Whether the proof reaches the body: it does not where no arguments
    /// satisfy the contract.
    fn vacuous(&self, name: &str) -> bool {
        let f = self.function(name);
        let mut verified = f.verified.clone();
        let (_, coverage) = verified
            .prove_and_record_with_coverage(
                &f.spec,
                &f.body,
                &f.data,
                &self.program,
                &lang_types(),
                Budgets::default(),
            )
            .expect("proved before");
        coverage.warning(&f.spec).is_some()
    }

    /// The certificate of `name` if the contract of `of` could be assumed.
    fn cert_assuming(&self, name: &str, of: &str) -> PathCert {
        let (f, other) = (self.function(name), self.function(of));
        let mut verified = f.verified.clone();
        verified.insert_verified(ContractSummary::from_spec(&other.spec, &other.data));
        prove_contract(
            &f.spec,
            &f.body,
            &f.data,
            &self.program,
            &verified,
            &lang_types(),
        )
        .expect("a proof from the other contract")
        .root
    }
}

pub(crate) type Answer = Result<(), ContractFailure>;

/// A value written by hand.
enum Value {
    Bool(bool),
    Int(i32),
    Con(&'static str, Vec<Value>),
}

/// Arguments that break the contract of a function, of project `edit`.
struct Broken {
    edit: usize,
    function: &'static str,
    args: Vec<Value>,
}

fn broken() -> Vec<Broken> {
    let int = Value::Int;
    let con = |name, args| Value::Con(name, args);
    let case = |edit, function, args| Broken {
        edit,
        function,
        args,
    };
    vec![
        case(1, "consume", vec![int(10), int(3)]),
        case(4, "next", vec![int(i32::MAX)]),
        case(5, "take", vec![int(0), int(1)]),
        case(
            6,
            "step",
            vec![con("Closed", vec![]), con("Take", vec![int(1)])],
        ),
        case(7, "admit", vec![Value::Bool(true)]),
        case(0, "wrong", vec![int(i32::MAX)]),
        case(0, "absurd", vec![int(i32::MAX)]),
        case(0, "of_method", vec![int(i32::MAX)]),
    ]
}

/// The replay is what the sources, the prover and the kernel give:
/// `just formal-proofs` writes it, and a change of any of them fails this
/// until it is written again.
#[test]
fn the_contracts_replay_in_lean() {
    let checked = check_projects();
    let find = |name: &str| checked.iter().map(|m| &m.ir).find(|m| m.name == name);
    let projects: Vec<Project> = (0..=EDITS.len())
        .map(|edit| project(&project_name(edit), &checked, &find))
        .collect();
    let replay = file::replay(&projects, &forgeries::forgeries(&projects[0]), &broken());
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let path = root.join("formal/FormalCert/Gen/Contract.lean");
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

/// What the unchanged project proves, and what a change of it takes away.
#[test]
fn a_change_of_the_sources_needs_a_new_proof() {
    let checked = check_projects();
    let find = |name: &str| checked.iter().map(|m| &m.ir).find(|m| m.name == name);
    let of = |edit| project(&project_name(edit), &checked, &find);
    let proved = |p: &Project| -> HashSet<String> {
        (p.functions.iter())
            .filter(|f| f.proof.is_ok())
            .map(|f| f.spec.name.clone())
            .collect()
    };
    let names = |names: &[&str]| names.iter().map(|&n| n.to_owned()).collect::<HashSet<_>>();
    let shop = of(0);
    assert_eq!(
        proved(&shop),
        names(&[
            "consume", "next", "nobody", "take", "step", "bounded", "within", "own_sum",
            "lightest", "admit"
        ])
    );
    let after = [
        names(&["next", "nobody"]),
        names(&["consume", "next", "nobody", "take", "step"]),
        names(&["consume", "next", "nobody"]),
        names(&["consume", "nobody", "take", "step"]),
        names(&["consume", "next", "nobody"]),
        names(&["consume", "next", "nobody", "take"]),
        names(&[]),
    ];
    for (i, expected) in after.iter().enumerate() {
        assert_eq!(&proved(&of(i + 1)), expected, "{}", EDITS[i].name);
    }
}
