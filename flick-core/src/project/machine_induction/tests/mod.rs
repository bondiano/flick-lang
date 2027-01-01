//! The step that a proof is about against the machine itself, and the proofs
//! in Lean.

mod replay;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{env, fs, io};

use flick_plugin_machine::MachinePlugin;
use flick_spec::{Channel, Decision, Machine, Term};

use super::shape::Shape;
use super::terms::{of_key, tuple};
use super::{Clause, KnownSpec, Proof, lang_types, on_deep_stack};
use crate::logic::contract::{AdmittedV2, Closed, ContractFailure, Value};
use crate::logic::{Data, TUPLES, Ty};
use crate::plugin::{Expander, Native};
use crate::project::{self, Descriptions, Host};
use crate::source::SourceMap;

struct Files(BTreeMap<PathBuf, String>);

impl Host for Files {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        let text = self.0.get(path).map(|text| text.clone().into_bytes());
        text.map_or_else(|| fs::read(path), Ok)
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    fn plugin(&self, _: &str, _: Option<&Path>) -> Result<Arc<dyn Expander>, String> {
        Ok(Arc::new(Native::new("machine", MachinePlugin)))
    }

    fn std_override(&self) -> Option<PathBuf> {
        Some(Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std"))
    }
}

/// What the prover knows of a machine and its spec.
fn read<T>(
    [machine, spec]: [&str; 2],
    then: impl FnOnce(&Machine, &Proof<'_, '_>, Vec<Clause>) -> T,
) -> T {
    let root = Path::new("/project");
    let version = env!("CARGO_PKG_VERSION");
    let manifest = format!(
        "schema-version = 1\n[project]\nkind = \"lib\"\n\
         [dependencies]\nstd = \"{version}\"\nmachine = \"{version}\"\n"
    );
    let roots = ["Upload", "Rules"].map(|name| root.join(format!("src/App/{name}.fl")));
    let texts = [machine.to_owned(), spec.to_owned()];
    let mut host = Files(roots.iter().cloned().zip(texts).collect());
    host.0.insert(root.join("flick.toml"), manifest);
    let mut sources = SourceMap::default();
    let project = project::discover(&host, &mut sources, root, None);
    let project = project.expect("a valid manifest").expect("a project");
    let (found, compilation) = project::compile(&host, &mut sources, Some(&project), &roots);
    assert!(found.is_empty(), "{found:?}");

    let code = Descriptions::new(&compilation.modules);
    let (machines, specs) = (code.machines(), code.specs());
    let mut reader = code.reader();
    let known = KnownSpec::new(&machines, &mut reader, &specs[0]).expect("a spec");
    let asked = known.asked(&mut reader, |proof, clauses, _| {
        then(known.machine, proof, clauses)
    });
    asked.unwrap_or_else(|why| panic!("{}", why.what))
}

/// A machine with results of commands, phases and events that hold values, a
/// type of its own and a tuple in the state, and conditions of many kinds.
const MIXED: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

type Mode = Quick | Careful { tries : Int; strict : Bool }

machine Upload {
  data { used : Int; mode : Mode; last : (Int, Bool) }
  initial Idle { used = 0; mode = Quick; last = (0, false) }

  event Add { size : Int } | Use Mode | Close { force : Bool }

  command Store Int | Note

  completion Store = Stored | Failed Int

  state
    | Idle
    | Busy Int
    | Ended { left : Int }

  on Idle + Add { size } when size > 0 || data.used == 2
    -> Busy (data.used - size) { last = (size, size < data.used) } emit Note emit Store size
  on Idle + Use mode when mode != data.mode -> stay { mode }
  on Busy n + Stored -> Idle { used = if n < 0 then 0 - n else n + data.used }
  on Busy n + Failed code when code == n || data.last == (code, true)
    -> Ended { left = code } emit Store (n - code)
  on Busy _ + Close { force } when force -> Ended { left = -1 }
  on Ended { left } + Close { force } when not force && left >= 0 -> Idle emit Note
  otherwise reject
}
";

/// Every value of a type with these numbers in it.
fn values(ty: &Ty, data: &Data, numbers: &[i128]) -> Vec<Value> {
    match ty {
        Ty::Int => numbers.iter().map(|n| Value::Int(*n)).collect(),
        Ty::Bool => vec![Value::Bool(false), Value::Bool(true)],
        Ty::Data { module, name, args } => {
            let made = if module == TUPLES {
                vec![(tuple(args.len()), args.clone())]
            } else {
                let decl = data.get(&(module.clone(), name.clone())).expect("declared");
                let made = decl.constructors.iter().map(|(of, fields)| {
                    let key = (module.clone(), name.clone());
                    (of_key(&key, of.clone(), fields.len()), fields.clone())
                });
                made.collect()
            };
            let all = made.into_iter().flat_map(|(ctor, fields)| {
                let fields = fields.iter().map(|ty| values(ty, data, numbers));
                let ways = fields.fold(vec![Vec::new()], |ways, of| {
                    let with = |way: &Vec<Value>| {
                        let way = way.clone();
                        of.clone()
                            .into_iter()
                            .map(move |one| [&way[..], &[one]].concat())
                    };
                    ways.iter().flat_map(with).collect()
                });
                ways.into_iter()
                    .map(move |way| Value::Con(ctor.clone(), way))
            });
            all.collect()
        }
        other => panic!("{other:?}"),
    }
}

/// The step that the prover reads does what the machine does.
#[test]
fn a_step_of_a_proof_is_a_step_of_the_machine() {
    let spec = "module App.Rules exposing (..)

import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec Rules for Upload {
  invariant \"any\" on before, event, after, commands = true
}
";
    let (accepted, rejected, wrapped) = on_deep_stack(|| {
        read([MIXED, spec], |machine, proof, clauses| {
            let (terms, data) = (&proof.terms, proof.data());
            let asked = proof.step_asked(&clauses.iter().collect::<Vec<_>>(), &[]);
            let defs = AdmittedV2::default();
            let lang = lang_types();
            let step = Closed::new(&asked, &proof.body, &defs, &data, "", &lang).expect("a step");
            let of = |shape: &Shape, numbers: &[i128]| values(&shape.ty(), &data, numbers);
            let states = of(&terms.state, &[-1, 2, i32::MAX.into()]);
            let inputs = of(&terms.input, &[-1, 0, 2, i32::MIN.into()]);
            let mut seen = (0, 0, 0);
            for (state, input) in states
                .iter()
                .flat_map(|one| inputs.iter().map(move |i| (one, i)))
            {
                let before = proof.shown(state, &terms.state);
                let Term::Con(con, of) = proof.shown(input, &terms.input) else {
                    panic!("an input is made by a constructor");
                };
                let channel = match &*con.name {
                    "Completion" => Channel::Completion,
                    _ => Channel::Event,
                };
                let expected = machine
                    .decide(channel, &before, &of[0])
                    .expect("a decision");
                let found = match step.at(&[state.clone(), input.clone()], &lang) {
                    Ok(Value::Con(_, parts)) => parts,
                    // the program goes on with the sum that wrapped around
                    Err(ContractFailure::Overflow { .. }) => {
                        seen.2 += 1;
                        continue;
                    }
                    other => panic!("{other:?}"),
                };
                let said = format!("{before} + {}", of[0]);
                match (expected, &found[..]) {
                    (Decision::Rejected(_), []) => seen.1 += 1,
                    (Decision::Accepted { state, commands }, [after, emitted]) => {
                        assert_eq!(proof.shown(after, &terms.state), state, "{said}");
                        let Term::Con(_, emitted) = proof.shown(emitted, &terms.commands) else {
                            panic!("commands are made by a constructor");
                        };
                        assert_eq!(emitted, commands, "{said}");
                        seen.0 += 1;
                    }
                    (expected, _) => panic!("{said}: {expected:?}, and not {found:?}"),
                }
            }
            seen
        })
    });
    assert!(
        accepted > 100 && rejected > 100 && wrapped > 10,
        "{accepted} {rejected} {wrapped}"
    );
}
