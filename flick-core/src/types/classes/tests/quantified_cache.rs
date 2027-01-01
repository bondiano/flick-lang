//! Differential (cache-on vs cache-off) checker tests for the bounded,
//! context-sensitive quantified solver cache (#1979).

#[path = "quantified_cache_bounds.rs"]
mod bounds;
#[path = "quantified_cache_captures.rs"]
mod captures;
#[path = "quantified_cache_unit.rs"]
mod unit;

use std::collections::HashMap;
use std::fmt::Write as _;
use std::iter;

use super::Dict;
use crate::diagnostics::{Code, Diagnostic, Severity, codes};
use crate::iface::{self, Interface};
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::syntax;
use crate::types::classes::CacheMode;
use crate::types::{
    ForeignBackendSpec, Limits, Options, SolverTelemetry, Thresholds, Watched, builtins,
    check_with_cache_mode,
};

struct CheckRun {
    diagnostics: Vec<Diagnostic>,
    dicts: Vec<Dict>,
    interface: Interface,
    telemetry: SolverTelemetry,
}

fn check_all_mode(modules: &[(&str, &str)], mode: CacheMode) -> CheckRun {
    let mut done: HashMap<String, Interface> = HashMap::new();
    let mut last = None;
    for (index, (name, text)) in modules.iter().enumerate() {
        let mut sources = SourceMap::default();
        let file = sources.add(format!("{name}.fl"), *text);
        let parse = syntax::parse(text, file);
        let syntax = resolve::module_syntax(&parse.tree, text, file);
        let module = Module {
            name,
            file,
            text,
            tree: &parse.tree,
            syntax: &syntax,
            generated: resolve::NO_GENERATED,
        };
        let imported = |m: &str| {
            done.get(m)
                .cloned()
                .or_else(|| builtins().iter().find(|i| i.module == m).cloned())
        };
        let (mut interface, mut diagnostics) = resolve::resolve(&module, &imported);
        diagnostics.extend(parse.diagnostics);
        let local = |_: &str| true;
        let options = Options {
            local: &local,
            limits: Limits::default(),
            no_let_assert: false,
            thresholds: Thresholds::default(),
            watched: Watched::none(),
            stages_by_class: false,
            foreign_backend: ForeignBackendSpec::default_js(),
            validate_foreign_metadata: true,
            native_overrides: None,
            plugin_attributes: &[],
        };
        let (module_diags, evidence, telemetry) = check_with_cache_mode(
            &module,
            &imported,
            builtins(),
            options,
            &mut interface,
            mode,
        );
        diagnostics.extend(module_diags);
        diagnostics.retain(|d| !d.unnecessary());
        if index + 1 < modules.len() {
            assert!(diagnostics.is_empty(), "{name}: {diagnostics:?}");
            let encoded = iface::write(&interface).expect("publishable interface");
            let decoded = iface::read(encoded.as_bytes(), name).expect("interface round trip");
            assert_eq!(decoded, interface);
            done.insert((*name).to_owned(), decoded);
        }
        last = Some(CheckRun {
            diagnostics,
            dicts: evidence.into_iter().map(|(_, d)| d).collect(),
            interface,
            telemetry,
        });
    }
    last.expect("at least one module")
}

/// Checks `modules` with cache enabled and disabled, asserting bit-for-bit
/// identical diagnostics, exported interfaces (inferred types), and evidence
/// dictionaries. Returns `(on_run, off_run)`.
fn assert_differential_equiv(label: &str, modules: &[(&str, &str)]) -> (CheckRun, CheckRun) {
    let on = check_all_mode(modules, CacheMode::Enabled);
    let off = check_all_mode(modules, CacheMode::Disabled);
    assert_eq!(
        on.diagnostics, off.diagnostics,
        "{label}: cache-on vs cache-off diagnostics diverged"
    );
    assert_eq!(
        on.interface, off.interface,
        "{label}: cache-on vs cache-off inferred interface diverged"
    );
    assert_eq!(
        on.dicts, off.dicts,
        "{label}: cache-on vs cache-off evidence dictionaries diverged"
    );
    (on, off)
}

fn error_codes(diags: &[Diagnostic]) -> Vec<Code> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect()
}

fn dict_mentions_given(dict: &Dict, target: &str) -> bool {
    match dict {
        Dict::Given(name) => name == target,
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => {
            dict_mentions_given(dict, target)
        }
        Dict::Apply { func, args } => {
            dict_mentions_given(func, target) || args.iter().any(|a| dict_mentions_given(a, target))
        }
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            args.iter().any(|a| dict_mentions_given(a, target))
        }
        _ => false,
    }
}

#[test]
fn scope_a_b_c_binding_identity_alpha_renaming_and_overlap() {
    let src = r"
module Cache.Scopes exposing (scope_a, scope_a_alpha, scope_b)

class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift_m : forall m a. Monad m => m a -> t m a

class (forall m. Monad m => Monad (t m)) => AltTrans (t : (Type -> Type) -> Type -> Type) =
  lift_alt : forall m a. Monad m => m a -> t m a

// Scope A: MonadTrans t, Monad m -> Monad (t m)
scope_a : (MonadTrans t, Monad m) => m Int -> t m Int
let scope_a ma = do {
  x <- lift_m ma
  pure (x + 1)
}

// Alpha-renamed Scope A': MonadTrans s, Monad n -> warm hit, rebound hygienically to s/n
scope_a_alpha : (MonadTrans s, Monad n) => n Int -> s n Int
let scope_a_alpha na = do {
  x <- lift_m na
  pure (x + 1)
}

// Scope B: AltTrans t, Monad m -> same canonical goal Monad (t m), distinct evidence binding
scope_b : (AltTrans t, Monad m) => m Int -> t m Int
let scope_b ma = do {
  x <- lift_alt ma
  pure (x + 1)
}
";
    let (on, off) = assert_differential_equiv("scope A/A'/B", &[("Cache.Scopes", src)]);
    assert!(
        error_codes(&on.diagnostics).is_empty(),
        "unexpected errors: {:?}",
        on.diagnostics
    );
    // Warm scoped hit occurred across alpha-renamed scopes without leaking A's dict names into A' or B.
    assert!(
        on.telemetry.cache.scoped_hits > 0,
        "expected warm scoped cache hits across alpha-renamed scope: {:?}",
        on.telemetry
    );
    assert!(
        on.telemetry.steps < off.telemetry.steps,
        "expected fewer solver steps with cache on ({}) vs off ({})",
        on.telemetry.steps,
        off.telemetry.steps
    );
    assert!(
        on.dicts
            .iter()
            .any(|d| dict_mentions_given(d, "MonadTrans s") && dict_mentions_given(d, "Monad n")),
        "alpha-renamed scope must rebind evidence to `MonadTrans s` / `Monad n`: {:?}",
        on.dicts
    );
    assert!(
        on.dicts.iter().any(
            |d| dict_mentions_given(d, "AltTrans t") && !dict_mentions_given(d, "MonadTrans t")
        ),
        "scope B must use `AltTrans t`, never stale `MonadTrans t`: {:?}",
        on.dicts
    );

    // Scope C: two non-alpha-equivalent quantified rules in scope after Scope A/B must still trigger FLICK-C003.
    let overlap_src = r"
module Cache.ScopeC exposing (scope_a, scope_b, scope_c)

class (forall m. Monad m => Monad (t m)) => TransA (t : (Type -> Type) -> Type -> Type) =
  lift_a : forall m a. Monad m => m a -> t m a

class (forall m. Applicative m => Monad (t m)) => TransB (t : (Type -> Type) -> Type -> Type) =
  lift_b : forall m a. Applicative m => m a -> t m a

scope_a : (TransA t, Monad m) => m Int -> t m Int
let scope_a ma = do {
  x <- lift_a ma
  pure x
}

scope_b : (TransB t, Monad m) => m Int -> t m Int
let scope_b ma = do {
  x <- lift_b ma
  pure x
}

scope_c : (TransA t, TransB t, Monad m) => m Int -> t m Int
let scope_c ma = do {
  x <- lift_a ma
  pure x
}
";
    let (on_c, _) = assert_differential_equiv("scope C overlap", &[("Cache.ScopeC", overlap_src)]);
    assert!(
        error_codes(&on_c.diagnostics).contains(&codes::C003),
        "Scope C with both TransA and TransB must emit FLICK-C003: {:?}",
        on_c.diagnostics
    );
}

fn generate_deep_quant_module(depth: usize, repeats: usize) -> String {
    let t_vars: Vec<String> = (0..depth).map(|i| format!("t{i}")).collect();
    let nest_type = |layers: &[String], base: &str| {
        let mut acc = base.to_owned();
        for layer in layers.iter().rev() {
            if acc.contains(' ') {
                acc = format!("{layer} ({acc})");
            } else {
                acc = format!("{layer} {acc}");
            }
        }
        acc
    };
    let mut lifted = "action".to_owned();
    for _ in 0..depth {
        lifted = if lifted.contains(' ') {
            format!("quant_lift ({lifted})")
        } else {
            format!("quant_lift {lifted}")
        };
    }
    let stack = nest_type(&t_vars, "m");
    let ctx: String = t_vars
        .iter()
        .map(|t| format!("QuantTrans {t}"))
        .chain(iter::once("Monad m".to_owned()))
        .collect::<Vec<_>>()
        .join(", ");
    let mut fns = String::new();
    let mut exports = Vec::new();
    for r in 0..repeats {
        let name = format!("solve_{r}");
        exports.push(name.clone());
        let _ = write!(
            fns,
            "{name} : ({ctx}) => Int -> (m Int)^c -> ({stack} Int)^c\n\
             let {name} fee action = do {{\n  \
               subtotal <- {lifted}\n  \
               pure (subtotal + fee)\n\
             }}\n\n"
        );
    }
    format!(
        "module Cache.Deep exposing ({})\n\n\
         class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =\n  \
           quant_lift : forall c m a. Monad m => (m a)^c -> (t m a)^c\n\n\
         {fns}",
        exports.join(", ")
    )
}

#[test]
fn deep_transformer_stacks_and_repeated_goals_reduce_steps_with_exact_equivalence() {
    for &(depth, repeats) in &[(4, 1), (8, 1), (16, 1), (4, 6)] {
        let src = generate_deep_quant_module(depth, repeats);
        let label = format!("depth={depth} repeats={repeats}");
        let (on, off) = assert_differential_equiv(&label, &[("Cache.Deep", &src)]);
        assert!(
            error_codes(&on.diagnostics).is_empty(),
            "{label}: unexpected errors: {:?}",
            on.diagnostics
        );
        assert!(
            on.telemetry.steps < off.telemetry.steps,
            "{label}: expected fewer solver steps with cache ON ({}) vs OFF ({})",
            on.telemetry.steps,
            off.telemetry.steps
        );
        assert!(
            on.telemetry.quant_applications < off.telemetry.quant_applications,
            "{label}: expected fewer quant_applications with cache ON ({}) vs OFF ({})",
            on.telemetry.quant_applications,
            off.telemetry.quant_applications
        );
        assert!(
            on.telemetry.closure_calls < off.telemetry.closure_calls,
            "{label}: expected fewer closure_calls with cache ON ({}) vs OFF ({})",
            on.telemetry.closure_calls,
            off.telemetry.closure_calls
        );
        assert!(
            on.telemetry.quant_closures < off.telemetry.quant_closures,
            "{label}: expected fewer quant_closures with cache ON ({}) vs OFF ({})",
            on.telemetry.quant_closures,
            off.telemetry.quant_closures
        );
        assert_eq!(
            on.telemetry.cache_bypassed_quant, 0,
            "{label}: expected zero quant ground bypasses: {:?}",
            on.telemetry
        );
    }
}

#[test]
fn differential_equivalence_rose_tree_variance_and_incremental_edits() {
    let tree_def = r"
module Cache.TreeDef exposing (Tree(..), same_nested)

type Tree (f : Type -> Type) a =
  Node a (f (Tree f a))

instance (Eq a, forall b. Eq b => Eq (f b)) => Eq (Tree f a) =
  let eq (Node x xs) (Node y ys) = eq x y && eq xs ys

same_nested : (forall a. Eq a => Eq (f a)) => f (Option Int) -> f (Option Int) -> Bool
let same_nested xs ys = xs == ys
";
    let tree_use = r"
module Cache.TreeUse exposing (check_trees)

import Cache.TreeDef exposing (Tree(..), same_nested)

check_trees : Bool
let check_trees =
  let t1 : Tree List Int = Node 1 [Node 2 [], Node 3 []]
  let t2 : Tree List Int = Node 1 [Node 2 [], Node 4 []]
  t1 == t1 && t1 != t2 && same_nested [Some 1] [Some 1] && same_nested [Some 2] [Some 2]
";
    let (on, _) = assert_differential_equiv(
        "rose tree cross-module",
        &[("Cache.TreeDef", tree_def), ("Cache.TreeUse", tree_use)],
    );
    assert!(error_codes(&on.diagnostics).is_empty());

    let variance_src = r"
module Cache.Variance exposing (use_both)

class Sink a =
  sink : a -> Int

use_both : forall s1 s2. (Sink ((Int -> Unit)^{s1}), Sink ((Int -> Unit)^{s2})) => (Int -> Unit)^{s1} -> (Int -> Unit)^{s2} -> Int
let use_both f g = sink f + sink g
";
    let (on_v, _) =
        assert_differential_equiv("variance regions", &[("Cache.Variance", variance_src)]);
    assert!(error_codes(&on_v.diagnostics).is_empty());
}

#[test]
fn differential_equivalence_incremental_edit_invalidates_upstream_instance() {
    let classes_mod = (
        "Cache.IncClasses",
        r"
module Cache.IncClasses exposing (QuantTrans(..))

class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =
  quant_lift : forall m a. Monad m => m a -> t m a
",
    );
    let box_clean = (
        "Cache.IncBox",
        r"
module Cache.IncBox exposing (BoxT(..))

type BoxT (m : Type -> Type) a = BoxT (m a)
",
    );
    let box_conflict = (
        "Cache.IncBox",
        r"
module Cache.IncBox exposing (BoxT(..))

type BoxT (m : Type -> Type) a = BoxT (m a)

instance Functor m => Functor (BoxT m) =
  let map f (BoxT ma) = BoxT (map f ma)

instance Applicative m => Applicative (BoxT m) =
  let pure x = BoxT (pure x)
  let map2 f (BoxT a) (BoxT b) = BoxT (map2 f a b)

instance Monad m => Monad (BoxT m) =
  let flat_map f (BoxT ma) = BoxT (flat_map (fun a -> match f a with | BoxT mb -> mb) ma)
",
    );
    let consumer = (
        "Cache.IncUse",
        r"
module Cache.IncUse exposing (run_box)

import Cache.IncClasses exposing (QuantTrans(..))
import Cache.IncBox exposing (BoxT(..))

run_box : (QuantTrans BoxT, Monad m) => m Int -> BoxT m Int
let run_box ma = do {
  x <- quant_lift ma
  pure (x + 1)
}
",
    );
    let (clean_on, _) =
        assert_differential_equiv("incremental clean", &[classes_mod, box_clean, consumer]);
    assert!(error_codes(&clean_on.diagnostics).is_empty());

    let (edit_on, _) = assert_differential_equiv(
        "incremental conflict",
        &[classes_mod, box_conflict, consumer],
    );
    assert!(
        error_codes(&edit_on.diagnostics).contains(&codes::C003),
        "adding global instance in upstream edit must produce C003: {:?}",
        edit_on.diagnostics
    );
}

#[test]
fn differential_equivalence_quantified_fd_and_missing_base() {
    let fd_unique = r"
module Cache.FdUnique exposing (use_one, use_two)

type T x = T x
type User = User

class P x =
  p_tag : x -> Int

class Collection c a | c -> a =
  element : c -> a

class (forall x. P x => Collection (T x) Int) => HasP m =
  has_p : m -> Int

instance P User =
  let p_tag _ = 1

use_one : HasP Unit => T User -> Int
let use_one c = element c

use_two : HasP Unit => T User -> Int
let use_two c = element c + element c
";
    let (fd_on, _) =
        assert_differential_equiv("quantified FD unique", &[("Cache.FdUnique", fd_unique)]);
    assert!(error_codes(&fd_on.diagnostics).is_empty());

    let fd_conflict = r#"
module Cache.FdConflict exposing (use_bad)

type T x = T x
type User = User

class P x =
  p_tag : x -> Int

class Q x =
  q_tag : x -> String

class Collection c a | c -> a =
  element : c -> a

class (forall x. P x => Collection (T x) Int) => HasP m =
  has_p : m -> Int

class (forall x. Q x => Collection (T x) String) => HasQ m =
  has_q : m -> String

instance P User =
  let p_tag _ = 1

instance Q User =
  let q_tag _ = "q"

use_bad : (HasP Unit, HasQ Unit) => T User -> Unit
let use_bad c = ignore (element c)
"#;
    let (fd_conflict_on, _) = assert_differential_equiv(
        "quantified FD conflict",
        &[("Cache.FdConflict", fd_conflict)],
    );
    assert!(error_codes(&fd_conflict_on.diagnostics).contains(&codes::C003));

    let missing_base = r"
module Cache.MissingBase exposing (bad)

class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =
  quant_lift : forall m a. Monad m => m a -> t m a

bad : QuantTrans t => m Int -> t m Int
let bad ma = do {
  x <- quant_lift ma
  pure x
}
";
    let (miss_on, _) = assert_differential_equiv(
        "quantified missing base",
        &[("Cache.MissingBase", missing_base)],
    );
    assert!(error_codes(&miss_on.diagnostics).contains(&codes::C001));
}
