//! Integration tests verifying constant evaluation, callback order, distinct
//! closures, private dependencies, traps, dictionaries, lazy sharing, and
//! effect boundaries under `@inline`, `@inline always`, and `@inline never` (#2093).

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use flick_backend_support::EffectBridge;
use flick_backend_support::opt::eval::{
    EvalConfig, EvalDecisionOutcome, InlineDecisionOutcome, InlinePolicy, ReviewedPrimitives,
    StopReason,
};
use flick_backend_support::opt::{NoInlineCost, OptimizeTelemetryReport};
use flick_ir::{ExprKind, Module};

use super::{build_project, find_artifact, item_shape, project_of, run_emitted_go};
use crate::build::builtin_modules;
use crate::codegen::Known;
use crate::diagnostics::Severity;
use crate::implicit_packages::IMPLICIT_PACKAGES;
use crate::ir::lang_items;
use crate::opt;
use crate::project::{self, Host};
use crate::source::SourceMap;
use crate::types;

struct MemHost(BTreeMap<PathBuf, Vec<u8>>);

impl Host for MemHost {
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.0
            .get(path)
            .cloned()
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, path.display().to_string()))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

fn optimize_app_with_lib(lib_src: &str, app_src: &str) -> (Module, OptimizeTelemetryReport) {
    let mut files = BTreeMap::new();
    files.insert(PathBuf::from("src/Lib.fl"), lib_src.as_bytes().to_vec());
    files.insert(PathBuf::from("src/Main.fl"), app_src.as_bytes().to_vec());
    let host = MemHost(files);
    let mut sources = SourceMap::default();
    let project = project_of(&mut sources);
    let roots = [PathBuf::from("src/Main.fl")];
    let (diags, compiled) = project::compile(&host, &mut sources, Some(&project), &roots);
    let errs: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errs.is_empty(), "compile errors: {errs:#?}");

    let lib = compiled
        .modules
        .iter()
        .find(|m| m.name == "Lib")
        .expect("Lib");
    let app = compiled
        .modules
        .iter()
        .find(|m| m.name == "Main")
        .expect("Main");
    let mut app_ir: Module = (*app.ir).clone();
    let table = lang_items();
    let lang = Known::of(&table);
    let builtins: Vec<Module> = builtin_modules().to_vec();
    let mut all_mods: Vec<Module> = compiled.modules.iter().map(|m| (*m.ir).clone()).collect();
    all_mods.extend(builtins.iter().cloned());
    let is_builtin = |owner: &str| owner != "Main" && owner != "Lib";
    let primitives = ReviewedPrimitives::for_js(
        &all_mods,
        &is_builtin,
        &lang,
        true,
        EffectBridge::Absent,
        &|_, _| None,
    );
    let generics = |owner: &str, name: &str| {
        if owner == "Lib" {
            return opt::names_only(&lib.ir, name, &|n| lib.interface.exports_value(n));
        }
        let ir = builtins.iter().find(|m| m.name == owner)?;
        let iface = types::builtins().iter().find(|i| i.module == owner)?;
        opt::names_only(ir, name, &|n| iface.exports_value(n))
    };
    let definitions = |owner: &str, name: &str| {
        if owner == "Lib" {
            return opt::names_only(&lib.ir, name, &|_| true);
        }
        let ir = builtins.iter().find(|m| m.name == owner)?;
        opt::names_only(ir, name, &|_| true)
    };
    let arity = |owner: &str, name: &str| {
        let ir = if owner == "Lib" {
            &lib.ir
        } else {
            builtins.iter().find(|m| m.name == owner)?
        };
        (ir.items.iter().filter_map(opt::arity)).find_map(|(n, a)| (n == name).then_some(a))
    };
    let exported = |name: &str| app.interface.exports_value(name);
    let cfg = EvalConfig::default();
    let rep = opt::optimize_with_telemetry(
        &mut app_ir,
        &["Lib"],
        &exported,
        &generics,
        &definitions,
        &arity,
        &cfg,
        &primitives,
        &NoInlineCost,
    );
    (app_ir, rep)
}

const MODES_LIB: &str = "\
module Lib exposing (inc_plain, inc_prefer, inc_always, inc_never, mid_always, shifted_inline, shifted_never, priv_trap, rec_always)

delta : Int
let delta = 10

priv_pow : BigInt -> BigInt
let priv_pow = (2n **)

inc_plain : Int -> Int
let inc_plain x = x + 1

@inline
inc_prefer : Int -> Int
let inc_prefer x = x + 1

@inline always
inc_always : Int -> Int
let inc_always x = x + 1

@inline never
inc_never : Int -> Int
let inc_never x = x + 1

@inline always
mid_always : Int -> Int
let mid_always x =
  let a = x * 3 + 1
  let b = a * 2 - 5
  a + b + x

@inline
shifted_inline : Int -> Int
let shifted_inline x = x + delta

@inline never
shifted_never : Int -> Int
let shifted_never x = x + delta

@inline
priv_trap : BigInt -> BigInt
let priv_trap n = priv_pow n + 1n

@inline always
rec_always : Int -> Int
let rec rec_always n = if n <= 0 then 0 else n + rec_always (n - 1)
";

const MODES_APP: &str = "\
module Main exposing (closed_plain, dyn_plain, closed_prefer, dyn_prefer, closed_always, dyn_always, closed_never, dyn_never, closed_priv_inline, dyn_priv_inline, closed_priv_never, dyn_priv_trap, closed_priv_trap, dyn_rec)

import Lib

closed_plain : Int
let closed_plain = Lib.inc_plain 41

dyn_plain : Int -> Int
let dyn_plain x = Lib.inc_plain x

closed_prefer : Int
let closed_prefer = Lib.inc_prefer 41

dyn_prefer : Int -> Int
let dyn_prefer x = Lib.inc_prefer x

closed_always : Int
let closed_always = Lib.mid_always 4

dyn_always : Int -> Int
let dyn_always x = Lib.mid_always x

closed_never : Int
let closed_never = Lib.inc_never 41

dyn_never : Int -> Int
let dyn_never x = Lib.inc_never x

closed_priv_inline : Int
let closed_priv_inline = Lib.shifted_inline 41

dyn_priv_inline : Int -> Int
let dyn_priv_inline x = Lib.shifted_inline x

closed_priv_never : Int
let closed_priv_never = Lib.shifted_never 41

dyn_priv_trap : BigInt -> BigInt
let dyn_priv_trap n = Lib.priv_trap n

closed_priv_trap : BigInt
let closed_priv_trap = Lib.priv_trap (-1n)

dyn_rec : Int -> Int
let dyn_rec n = Lib.rec_always n
";

#[test]
fn closed_eval_and_dynamic_inlining_decisions_stay_independent_across_all_hint_modes() {
    let (ir, rep) = optimize_app_with_lib(MODES_LIB, MODES_APP);

    // Closed calls fold via constant evaluation across ALL modes, including `@inline never`
    // and helpers calling private definitions (`delta`).
    for item in [
        "closed_plain",
        "closed_prefer",
        "closed_always",
        "closed_never",
        "closed_priv_inline",
        "closed_priv_never",
    ] {
        let shape = item_shape(&ir, item);
        assert_eq!(
            shape.pure_calls, 0,
            "{item} must fold completely via const-eval: {shape:?}"
        );
    }

    // Dynamic calls obey inline hints even after evaluation stops on dynamic operands.
    assert_eq!(item_shape(&ir, "dyn_plain").pure_calls, 1);
    assert_eq!(item_shape(&ir, "dyn_prefer").pure_calls, 0);
    assert_eq!(item_shape(&ir, "dyn_always").pure_calls, 0);
    assert_eq!(item_shape(&ir, "dyn_never").pure_calls, 1);
    assert_eq!(item_shape(&ir, "dyn_priv_inline").pure_calls, 1);
    assert_eq!(item_shape(&ir, "dyn_rec").pure_calls, 1);

    // A trapping closed call through a private helper declines const-eval (`PossibleTrap`)
    // and retains its runtime call.
    assert_eq!(item_shape(&ir, "closed_priv_trap").pure_calls, 1);
    assert!(
        rep.telemetry.eval.decisions.iter().any(|d| {
            d.callee.as_deref() == Some("Lib.priv_trap")
                && d.outcome == EvalDecisionOutcome::Declined(StopReason::PossibleTrap)
        }),
        "expected PossibleTrap for Lib.priv_trap (-1n): {:#?}",
        rep.telemetry.eval.decisions
    );
    assert!(
        rep.telemetry.eval.decisions.iter().any(|d| {
            d.callee.as_deref() == Some("Lib.inc_never")
                && d.outcome == EvalDecisionOutcome::Accepted
        }),
        "expected const-eval Accepted for Lib.inc_never 41: {:#?}",
        rep.telemetry.eval.decisions
    );

    // Inline telemetry records accepted `Small` / `HintAlways` and declined `HintNever` / `Recursive`.
    assert!(rep.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "Lib.inc_prefer"
            && d.policy == InlinePolicy::Small
            && d.outcome == InlineDecisionOutcome::Accepted
    }));
    assert!(rep.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "Lib.mid_always"
            && d.policy == InlinePolicy::HintAlways
            && d.outcome == InlineDecisionOutcome::Accepted
    }));
    assert!(rep.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "Lib.inc_never" && d.outcome == InlineDecisionOutcome::DeclinedHintNever
    }));
    assert!(rep.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "Lib.rec_always" && d.outcome == InlineDecisionOutcome::DeclinedRecursive
    }));

    // No private symbol (`delta`, `priv_pow`) may ever appear in the caller module IR.
    let leaked_private = ir.items.iter().any(|item| match &item.kind {
        flick_ir::ItemKind::Value { body, .. } => body.any_node(&mut |e| {
            matches!(
                &e.kind,
                ExprKind::Global { module, name, .. }
                    if module == "Lib" && (name == "delta" || name == "priv_pow")
            )
        }),
        _ => false,
    });
    assert!(!leaked_private, "private Lib symbol leaked into Main IR");
}

const SEMANTICS_LIB: &str = "\
module Lib exposing (Maybe(..), Tag(..), make_adder, apply_two, keep_first, map_maybe, with_default, format_tag, force_twice, run_effect)

type Maybe a = Nothing | Just a

class Tag a =
  tag : a -> String

instance Tag Int =
  let tag n = \"int:\" ++ show n

instance Tag String =
  let tag s = \"str:\" ++ s

@inline
make_adder : Int -> Int -> Int
let make_adder k = fun x -> x * 2 + k

@inline
apply_two : (Int -> Int) -> (Int -> Int) -> Int -> (Int, Int)
let apply_two f g x = (f x, g x)

@inline
keep_first : Int -> BigInt -> Int
let keep_first a _b = a

@inline
map_maybe : (a -> b) -> Maybe a -> Maybe b
let map_maybe f m =
  match m with
  | Nothing -> Nothing
  | Just x -> Just (f x)

@inline
with_default : a -> Maybe a -> a
let with_default fallback m =
  match m with
  | Nothing -> fallback
  | Just x -> x

@inline always
format_tag : Tag a => a -> String
let format_tag x = \"[\" ++ tag x ++ \"]\"

@inline always
force_twice : Lazy {State} none Int ->{State} (Int, Int)
let force_twice z = (await z, await z)

@inline always
run_effect : (Unit ->{State} Int) ->{State} Int
let run_effect f = f () + 1
";

const SEMANTICS_APP: &str = "\
module Main exposing (main)

import Host
import Lib exposing (Maybe(..))
import List
import Platform
import Ref

type error Boom = Boom

main : Unit ->{State, Host.Arguments, Host.Console} Unit
let main () =
  let n = List.length (Platform.args ())
  let f1 = Lib.make_adder 10
  let f2 = Lib.make_adder 100
  let env_pair = Lib.apply_two f1 f2 n
  let dyn_maybe = if n == 0 then Nothing else Just (n * 7)
  let cb = if n % 2 == 0 then (fun x -> x * 3) else (fun x -> x + 5)
  let known_res = dyn_maybe |> Lib.map_maybe (fun x -> x * 2) |> Lib.with_default 0
  let unknown_res = dyn_maybe |> Lib.map_maybe cb |> Lib.with_default (-1)
  let empty_res = ([] : List Int) |> List.map (Lib.make_adder 1) |> List.length
  let tags = (Lib.format_tag n, Lib.format_tag \"ok\")
  let forced = Ref.make 0
  let shared = lazy {
    Ref.set forced (Ref.get forced + 1)
    40 + n
  }
  let (a, b) = Lib.force_twice shared
  let log = Ref.make \"\"
  let emit s =
    Ref.set log (Ref.get log ++ s)
    s
  let _ =
    try
      scope {
        defer { Ref.set log (Ref.get log ++ \"D>\") }
        let _ = emit \"L>\" |> (fun _ -> emit \"R>\")
        let _ = Lib.run_effect (fun () ->
          Ref.set log (Ref.get log ++ \"E>\")
          1)
        Fail.fail Boom
      }
    with
    | Boom -> Ref.set log (Ref.get log ++ \"H\")
  let ok_unused = Lib.keep_first 7 (2n ** 3n)
  Platform.stdout_line (show (env_pair, known_res, unknown_res, empty_res, ok_unused))
  Platform.stdout_line (show (tags, a, b, Ref.get forced))
  Platform.stdout_line (Ref.get log)
";

#[test]
fn inline_hints_preserve_closures_dicts_lazy_sharing_and_effect_traces_in_js_and_go() {
    let files = [
        ("src/Lib.fl", SEMANTICS_LIB),
        ("src/Main.fl", SEMANTICS_APP),
    ];
    let (_, go_dbg) = build_project("Main", "src/Main.fl", &files, false);
    let (js_rel, go_rel) = build_project("Main", "src/Main.fl", &files, true);

    let zero_expected = "\
((10, 100), 0, -1, 0, 7)
((\"[int:0]\", \"[str:ok]\"), 40, 40, 1)
L>R>E>D>H
";
    let two_expected = "\
((14, 104), 28, 42, 0, 7)
((\"[int:2]\", \"[str:ok]\"), 42, 42, 1)
L>R>E>D>H
";
    assert_eq!(run_emitted_go(&go_dbg, &[]), zero_expected);
    assert_eq!(run_emitted_go(&go_rel, &[]), zero_expected);
    assert_eq!(run_emitted_go(&go_dbg, &["a", "b"]), two_expected);
    assert_eq!(run_emitted_go(&go_rel, &["a", "b"]), two_expected);

    // Effectful `@inline always` functions (`force_twice`, `run_effect`) must not
    // execute at build time; `Ref` effects stay in generated JS release code.
    let js_app = find_artifact(&js_rel, "Main.js");
    assert!(js_app.contains("Lib.run_effect"), "{js_app}");
    assert!(js_app.contains("Lib.force_twice"), "{js_app}");
}
