use std::collections::HashMap;

use super::{Dict, check_all};
use crate::diagnostics::{Code, Severity};
use crate::iface::Interface;
use crate::ir::tests::lower_text;
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::syntax;
use crate::types::classes::CacheMode;
use crate::types::{
    ForeignBackendSpec, Limits, Options, Thresholds, Watched, builtins, check_with_cache_mode,
    codes,
};

fn error_codes(modules: &[(&str, &str)]) -> Vec<(Code, String)> {
    let (diags, _) = check_all(modules);
    diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message))
        .collect()
}

fn find_applies<'a>(dict: &'a Dict, out: &mut Vec<&'a [Dict]>) {
    match dict {
        Dict::Apply { func, args } => {
            out.push(args.as_slice());
            find_applies(func, out);
            for arg in args {
                find_applies(arg, out);
            }
        }
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => find_applies(dict, out),
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            for arg in args {
                find_applies(arg, out);
            }
        }
        _ => {}
    }
}

const PQ_BASE: &str = r"
class P a =
  p_num : a -> Int

class Q a =
  q_tag : a -> String

class R (f : Type -> Type) =
  r_run : forall a. f a -> String

class (forall a. (P a, Q a) => R (t a)) => LeftPQ (t : Type -> Type -> Type) =
  left_wrap : forall a. a -> t a a

class (forall b. (Q b, P b) => R (t b)) => RightQP (t : Type -> Type -> Type) =
  right_wrap : forall b. b -> t b b

class (LeftPQ t, RightQP t) => BothPQ (t : Type -> Type -> Type) =
  both_pq_tag : String

class (RightQP t, LeftPQ t) => BothQP (t : Type -> Type -> Type) =
  both_qp_tag : String
";

const EXP_CLASSES: &str = r"
module Canon.ExpClasses exposing (LeftTrans(..), RightTrans(..), BothTrans(..), BoxT(..))

class (forall m. Monad m => Monad (t m)) => LeftTrans t =
  left_lift : forall m a. Monad m => m a -> t m a

class (forall n. Monad n => Monad (t n)) => RightTrans t =
  right_lift : forall n a. Monad n => n a -> t n a

class (LeftTrans t, RightTrans t) => BothTrans t =
  both_tag : String

type BoxT (m : Type -> Type) a = BoxT (m a)
";

#[test]
fn premise_permuted_coherent_diamond_collapses_in_both_orders_and_preserves_abi() {
    let src = format!(
        r"
module Canon.PremPerm exposing (use_both_pq, use_both_qp, use_pair_lr, use_pair_rl, use_right_abi)
{PQ_BASE}

use_both_pq : (BothPQ t, P a, Q a) => t a a -> String
let use_both_pq x = r_run x

use_both_qp : (BothQP t, P a, Q a) => t a a -> String
let use_both_qp x = r_run x

use_pair_lr : (LeftPQ t, RightQP t, P a, Q a) => t a a -> String
let use_pair_lr x = r_run x

use_pair_rl : (RightQP t, LeftPQ t, P a, Q a) => t a a -> String
let use_pair_rl x = r_run x

// RightQP expects runtime arguments in (Q, P) order even when the caller writes (P, Q).
use_right_abi : (RightQP t, P a, Q a) => t a a -> String
let use_right_abi x = r_run x
"
    );
    let (diags, dicts) = check_all(&[("Canon.PremPerm", &src)]);
    let errors: Vec<_> = diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        errors.is_empty(),
        "premise-permuted coherent diamonds must collapse cleanly: {errors:?}"
    );
    let mut applies = Vec::new();
    for d in &dicts {
        find_applies(d, &mut applies);
    }
    let has_qp_order = applies.iter().any(|args| {
        args.len() == 2
            && matches!(&args[0], Dict::Given(g) if g.contains("Q "))
            && matches!(&args[1], Dict::Given(g) if g.contains("P "))
    });
    assert!(
        has_qp_order,
        "RightQP application must pass (Q, P) in original callee slot ABI order; got {applies:?}"
    );
}

#[test]
fn unsupported_duplicate_premise_arity_mismatch_rejects_in_both_orders() {
    let src_lr = r"
module Canon.DupMismatchLR exposing (bad)

class P a =
  p_num : a -> Int

class R (f : Type -> Type) =
  r_run : forall a. f a -> Int

class (forall a. (P a, P a) => R (t a)) => DupPrem (t : Type -> Type -> Type) =
  dup_tag : String

class (forall b. P b => R (t b)) => SinglePrem (t : Type -> Type -> Type) =
  single_tag : String

bad : (DupPrem t, SinglePrem t, P a) => t a a -> Int
let bad x = r_run x
";
    let src_rl = src_lr.replace(
        "(DupPrem t, SinglePrem t, P a)",
        "(SinglePrem t, DupPrem t, P a)",
    );
    for (name, src) in [("LR", src_lr), ("RL", &src_rl)] {
        let errs = error_codes(&[("Canon.DupMismatch", src)]);
        assert!(
            errs.iter().any(|(c, _)| *c == codes::C003),
            "{name}: duplicate premise arity mismatch must reject with C003: {errs:?}"
        );
    }
}

#[test]
fn explicit_dictionary_dual_and_unpacked_diamonds_reject_conflict() {
    let dual_lr = r"
module Canon.ExpDualLR exposing (bad)

import Canon.ExpClasses exposing (LeftTrans(..), RightTrans(..))

type module DualSig =
  type T (m : Type -> Type) a
  class LeftTrans = Canon.ExpClasses.LeftTrans
  class RightTrans = Canon.ExpClasses.RightTrans
  left : LeftTrans.Dict T
  right : RightTrans.Dict T
  instance LeftTrans T from left
  instance RightTrans T from right

bad : Monad m => Module DualSig -> m Int -> Int
let bad mod_val ma =
  unpack mod_val as K in
    let lifted : K.T m Int = left_lift ma
    let _ : K.T m Int = do {
      x <- lifted
      pure (x + 1)
    }
    0
";
    let dual_rl = dual_lr
        .replace(
            "  instance LeftTrans T from left\n  instance RightTrans T from right",
            "  instance RightTrans T from right\n  instance LeftTrans T from left",
        )
        .replace("Canon.ExpDualLR", "Canon.ExpDualRL");
    for (label, mod_name, src) in [
        ("DualLR", "Canon.ExpDualLR", dual_lr),
        ("DualRL", "Canon.ExpDualRL", &dual_rl),
    ] {
        let errs = error_codes(&[("Canon.ExpClasses", EXP_CLASSES), (mod_name, src)]);
        assert!(
            errs.iter().any(|(c, _)| *c == codes::C003),
            "{label}: two separate explicit dictionaries must emit C003: {errs:?}"
        );
    }

    let two_mods_lr = r"
module Canon.ExpTwoLR exposing (bad)

import Canon.ExpClasses exposing (LeftTrans(..), RightTrans(..), BoxT(..))

type module LeftBox =
  class LeftTrans = Canon.ExpClasses.LeftTrans
  left : LeftTrans.Dict BoxT
  instance LeftTrans BoxT from left

type module RightBox =
  class RightTrans = Canon.ExpClasses.RightTrans
  right : RightTrans.Dict BoxT
  instance RightTrans BoxT from right

bad : Monad m => Module LeftBox -> Module RightBox -> m Int -> BoxT m Int
let bad ml mr ma =
  unpack ml as K1 in
    unpack mr as K2 in
      do {
        x <- left_lift ma
        pure (x + 1)
      }
";
    let two_mods_rl = two_mods_lr
        .replace(
            "  unpack ml as K1 in\n    unpack mr as K2 in",
            "  unpack mr as K2 in\n    unpack ml as K1 in",
        )
        .replace("Canon.ExpTwoLR", "Canon.ExpTwoRL");
    for (label, mod_name, src) in [
        ("TwoLR", "Canon.ExpTwoLR", two_mods_lr),
        ("TwoRL", "Canon.ExpTwoRL", &two_mods_rl),
    ] {
        let errs = error_codes(&[("Canon.ExpClasses", EXP_CLASSES), (mod_name, src)]);
        assert!(
            errs.iter().any(|(c, _)| *c == codes::C003),
            "{label}: two separately unpacked explicit dicts must emit C003: {errs:?}"
        );
    }
}

#[test]
fn explicit_both_and_mixed_diamonds_reject_conflict_while_single_succeeds() {
    let single_explicit_both = r"
module Canon.ExpBoth exposing (bad_monad, bad_functor)

import Canon.ExpClasses exposing (LeftTrans(..), BothTrans(..))

type module BothSig =
  type T (m : Type -> Type) a
  class BothTrans = Canon.ExpClasses.BothTrans
  both : BothTrans.Dict T
  instance BothTrans T from both

bad_monad : Monad m => Module BothSig -> m Int -> Int
let bad_monad mod_val ma =
  unpack mod_val as K in
    let lifted : K.T m Int = left_lift ma
    let _ : K.T m Int = do {
      x <- lifted
      pure (x + 1)
    }
    0

bad_functor : Monad m => Module BothSig -> m Int -> Int
let bad_functor mod_val ma =
  unpack mod_val as K in
    let lifted : K.T m Int = left_lift ma
    let _ : K.T m Int = map (+ 1) lifted
    0
";
    let errs = error_codes(&[
        ("Canon.ExpClasses", EXP_CLASSES),
        ("Canon.ExpBoth", single_explicit_both),
    ]);
    let c003_count = errs.iter().filter(|(c, _)| *c == codes::C003).count();
    assert!(
        c003_count >= 2,
        "explicit BothTrans.Dict must reject both direct Monad and transitive Functor with C003: {errs:?}"
    );

    let mixed = r"
module Canon.ExpMixed exposing (bad)

import Canon.ExpClasses exposing (LeftTrans(..), RightTrans(..), BoxT(..))

type module LeftBox =
  class LeftTrans = Canon.ExpClasses.LeftTrans
  left : LeftTrans.Dict BoxT
  instance LeftTrans BoxT from left

bad : (RightTrans BoxT, Monad m) => Module LeftBox -> m Int -> BoxT m Int
let bad ml ma =
  unpack ml as K in
    do {
      x <- right_lift ma
      pure (x + 1)
    }
";
    let errs = error_codes(&[("Canon.ExpClasses", EXP_CLASSES), ("Canon.ExpMixed", mixed)]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C003),
        "explicit dict alongside coherent given must emit C003: {errs:?}"
    );

    let single_ok = r"
module Canon.ExpSingleOk exposing (good)

import Canon.ExpClasses exposing (LeftTrans(..))

type module LeftSig =
  type T (m : Type -> Type) a
  class LeftTrans = Canon.ExpClasses.LeftTrans
  left : LeftTrans.Dict T
  instance LeftTrans T from left

good : Monad m => Module LeftSig -> m Int -> Int
let good mod_val ma =
  unpack mod_val as K in
    let lifted : K.T m Int = left_lift ma
    let _ : K.T m Int = map (+ 1) lifted
    0
";
    let errs = error_codes(&[
        ("Canon.ExpClasses", EXP_CLASSES),
        ("Canon.ExpSingleOk", single_ok),
    ]);
    assert!(
        errs.is_empty(),
        "single explicit LeftTrans.Dict without diamond must check cleanly: {errs:?}"
    );
}

#[test]
fn nested_quantified_superclasses_reused_binders_and_free_vars_preserve_hygiene() {
    let src = r"
module Canon.NestedHygiene exposing (use_nested)
{PQ_BASE}

// Deliberately reuses binder `a` across outer and inner quantified superclasses,
// and carries a free variable `a1` that naive freshening (`a` -> `a1`) would capture!
class (forall a. (Q a, P a) => LeftPQ (g a)) => OuterLeft (g : Type -> Type -> Type -> Type) (a1 : Type) =
  outer_left_tag : a1 -> String

class (forall b. (P b, Q b) => RightQP (g b)) => OuterRight (g : Type -> Type -> Type -> Type) (a1 : Type) =
  outer_right_tag : a1 -> String

class (OuterLeft g a1, OuterRight g a1) => OuterBoth (g : Type -> Type -> Type -> Type) (a1 : Type) =
  outer_both_tag : a1 -> String

use_nested : (OuterBoth g a1, P x, Q x, P y, Q y) => g x y y -> String
let use_nested v = r_run v
"
    .replace("{PQ_BASE}", PQ_BASE);
    let errs = error_codes(&[("Canon.NestedHygiene", &src)]);
    assert!(
        errs.is_empty(),
        "nested quantified diamond with reused binders and free `a1` must collapse cleanly: {errs:?}"
    );
}

#[test]
fn wanted_vs_given_permuted_quantified_superclass_synthesizes_swapping_lambda() {
    let src = format!(
        r#"
module Canon.SwapLambda exposing (NeedsPQ(..), NeedsQP(..))
{PQ_BASE}

class (forall a. (P a, Q a) => R (t a)) => NeedsPQ (t : Type -> Type -> Type) =
  needs_pq_tag : String

class (forall b. (Q b, P b) => R (t b)) => NeedsQP (t : Type -> Type -> Type) =
  needs_qp_tag : String

// Cross-ABI: given RightQP expects (Q, P), wanted NeedsPQ expects (P, Q) -> must wrap swapping lambda.
type WrapR (t : Type -> Type -> Type) a b = WrapR (t a b)

instance R (t a) => R (WrapR t a) =
  let r_run (WrapR x) = r_run x

instance RightQP t => NeedsPQ (WrapR t) =
  let needs_pq_tag = "cross"

// Same-ABI: given RightQP expects (Q, P), wanted NeedsQP expects (Q, P).
instance RightQP t => NeedsQP (WrapR t) =
  let needs_qp_tag = "same"
"#
    );
    let lowered = lower_text("Canon.SwapLambda", &src)
        .expect("cross-ABI quantified superclass module must lower cleanly");
    let mut found_swap = false;
    let mut found_same = false;
    for item in &lowered.items {
        if let flick_ir::ItemKind::Instance { info, .. } = &item.kind {
            if info.name.contains("NeedsPQ") {
                found_swap = info.supers.iter().any(|(_, dict)| {
                    matches!(
                        dict,
                        Dict::Lambda { params, body }
                            if params.len() == 2
                                && matches!(
                                    body.as_ref(),
                                    Dict::Instance { args, .. }
                                        if matches!(
                                            args.first(),
                                            Some(Dict::Apply { args: inner, .. })
                                                if inner.len() == 2
                                                    && matches!(&inner[0], Dict::Given(g) if g == &params[1])
                                                    && matches!(&inner[1], Dict::Given(g) if g == &params[0])
                                        )
                                )
                    )
                });
            }
            if info.name.contains("NeedsQP") {
                found_same = info.supers.iter().any(|(_, dict)| {
                    matches!(
                        dict,
                        Dict::Lambda { params, body }
                            if params.len() == 2
                                && matches!(
                                    body.as_ref(),
                                    Dict::Instance { args, .. }
                                        if matches!(
                                            args.first(),
                                            Some(Dict::Apply { args: inner, .. })
                                                if inner.len() == 2
                                                    && matches!(&inner[0], Dict::Given(g) if g == &params[0])
                                                    && matches!(&inner[1], Dict::Given(g) if g == &params[1])
                                        )
                                )
                    )
                });
            }
        }
    }
    assert!(
        found_swap,
        "NeedsPQ (WrapR t) from RightQP t must synthesize swapping Dict::Lambda (`($q0, $q1) -> ...($q1, $q0)`)"
    );
    assert!(
        found_same,
        "NeedsQP (WrapR t) from RightQP t must preserve identity parameter order (`($q0, $q1) -> ...($q0, $q1)`)"
    );
}

fn check_modules_mode(modules: &[(&str, &str)], cache_mode: CacheMode) -> (Vec<Code>, Vec<Dict>) {
    let mut done: HashMap<String, Interface> = HashMap::new();
    let mut last = (Vec::new(), Vec::new());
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
        let (mut interface, mut diags) = resolve::resolve(&module, &imported);
        diags.extend(parse.diagnostics);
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
        let (checked, evidence, _) = check_with_cache_mode(
            &module,
            &imported,
            builtins(),
            options,
            &mut interface,
            cache_mode,
        );
        diags.extend(checked);
        diags.retain(|d| !d.unnecessary());
        if index + 1 < modules.len() {
            assert!(diags.is_empty(), "{name}: {diags:?}");
            done.insert((*name).to_owned(), interface);
        }
        let codes = diags
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code)
            .collect();
        let dicts = evidence.into_iter().map(|(_, d)| d).collect();
        last = (codes, dicts);
    }
    last
}

#[test]
fn scoped_cache_on_and_off_agree_across_permuted_and_explicit_scopes() {
    let base = format!(
        r"
module Canon.CacheBase exposing (P(..), Q(..), R(..), LeftPQ(..), RightQP(..), BothPQ(..), BothQP(..))
{PQ_BASE}
"
    );
    let src = r"
module Canon.CacheParity exposing (coherent_pq, coherent_qp, explicit_single, explicit_conflict)

import Canon.CacheBase exposing (P(..), Q(..), R(..), LeftPQ(..), RightQP(..), BothPQ(..), BothQP(..))

type module LeftSig =
  type T a b
  class LeftPQ = Canon.CacheBase.LeftPQ
  left : LeftPQ.Dict T
  instance LeftPQ T from left

type module DualSig =
  type T a b
  class LeftPQ = Canon.CacheBase.LeftPQ
  class RightQP = Canon.CacheBase.RightQP
  left : LeftPQ.Dict T
  right : RightQP.Dict T
  instance LeftPQ T from left
  instance RightQP T from right

coherent_pq : (BothPQ t, P a, Q a) => t a a -> String
let coherent_pq x = r_run x ++ r_run x

coherent_qp : (BothQP t, P a, Q a) => t a a -> String
let coherent_qp x = r_run x ++ r_run x

explicit_single : (P a, Q a) => Module LeftSig -> a -> String
let explicit_single m x =
  unpack m as K in
    let w : K.T a a = left_wrap x
    r_run w ++ r_run w

explicit_conflict : (P a, Q a) => Module DualSig -> a -> String
let explicit_conflict m x =
  unpack m as K in
    let w : K.T a a = left_wrap x
    r_run w
";
    let modules = [
        ("Canon.CacheBase", base.as_str()),
        ("Canon.CacheParity", src),
    ];
    let (codes_on, dicts_on) = check_modules_mode(&modules, CacheMode::Enabled);
    let (codes_off, dicts_off) = check_modules_mode(&modules, CacheMode::Disabled);
    assert_eq!(
        codes_on, codes_off,
        "cache-on and cache-off errors must match"
    );
    assert_eq!(
        dicts_on, dicts_off,
        "cache-on and cache-off dicts must match"
    );
    assert_eq!(
        codes_on,
        vec![codes::C003],
        "only explicit_conflict should emit C003"
    );
}
