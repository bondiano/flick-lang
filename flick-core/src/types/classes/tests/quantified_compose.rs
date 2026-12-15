//! Conformance, negative coherence, and bounded-depth stress tests for
//! higher-order transformer composition (`ComposeT`) and deep quantified
//! evidence stacks (#1981).

mod conformance;
mod negative;
mod stress;

use std::collections::HashMap;
use std::mem;

use super::{Dict, check_all};
use crate::diagnostics::{Code, Diagnostic, Severity};
use crate::iface::{self, Interface};
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::syntax;
use crate::types::env::Builtins;
use crate::types::{
    ForeignBackendSpec, InstanceInfo, Limits, Options, StaticContext, Thresholds, Watched,
    builtins, check_with_evidence, checker_in,
};

const CLASSES_MOD: &str = r"
module Trans.Classes exposing (MonadTrans(..))

class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
";

const COMPOSE_MOD: &str = r"
module Trans.ComposeT exposing (ComposeT(..), run)

import Trans.Classes exposing (MonadTrans(..))

type ComposeT
  (t : (Type -> Type) -> Type -> Type)
  (u : (Type -> Type) -> Type -> Type)
  (m : Type -> Type)
  a = ComposeT (t (u m) a)

run : (ComposeT t u m a)^c -> (t (u m) a)^c
let run (ComposeT action) = action

instance (MonadTrans t, MonadTrans u, Monad m) => Functor (ComposeT t u m) =
  let map f (ComposeT action) = ComposeT (map f action)

instance (MonadTrans t, MonadTrans u, Monad m) => Applicative (ComposeT t u m) =
  let pure value = ComposeT (pure value)
  let map2 f (ComposeT left) (ComposeT right) = ComposeT (map2 f left right)

instance (MonadTrans t, MonadTrans u, Monad m) => Monad (ComposeT t u m) =
  let flat_map f (ComposeT action) = ComposeT (flat_map (fun value -> run (f value)) action)

instance (MonadTrans t, MonadTrans u) => MonadTrans (ComposeT t u) =
  let lift action = ComposeT (lift (lift action))
";

const TRANSFORMERS_MOD: &str = r"
module Trans.Stack exposing (
  Identity(..),
  run_id,
  ReaderT(..),
  run_reader,
  ExceptT(..),
  run_except,
  throw_e,
  WriterT(..),
  run_writer,
  tell_w,
  StateT(..),
  run_state,
  modify_s,
)

import Result
import Std.Base exposing (Semigroup(..), Monoid(..))
import Trans.Classes exposing (MonadTrans(..))

type Identity a = Identity a

run_id : (Identity a)^c -> a^c
let run_id (Identity x) = x

instance Functor Identity =
  let map f (Identity x) = Identity (f x)

instance Applicative Identity =
  let pure x = Identity x
  let map2 f (Identity a) (Identity b) = Identity (f a b)

instance Monad Identity =
  let flat_map f (Identity x) = f x

type ReaderT r (m : Type -> Type) a = ReaderT (r -> m a)

run_reader : (ReaderT r m a)^c -> r^d -> (m a)^(c + d)
let run_reader (ReaderT f) r = f r

instance Functor m => Functor (ReaderT r m) =
  let map f (ReaderT g) = ReaderT (fun r -> map f (g r))

instance Applicative m => Applicative (ReaderT r m) =
  let pure x = ReaderT (fun _ -> pure x)
  let map2 f left right = ReaderT (fun r -> map2 f (run_reader left r) (run_reader right r))

instance Monad m => Monad (ReaderT r m) =
  let flat_map f action =
    ReaderT (fun r -> do {
      x <- run_reader action r
      run_reader (f x) r
    })

instance MonadTrans (ReaderT r) =
  let lift ma = ReaderT (fun _ -> ma)

type ExceptT e (m : Type -> Type) a = ExceptT (m (Result e a))

run_except : (ExceptT e m a)^c -> (m (Result e a))^c
let run_except (ExceptT ma) = ma

throw_e : Applicative m => e^c -> (ExceptT e m a)^c
let throw_e err = ExceptT (pure (Err err))

instance Functor m => Functor (ExceptT e m) =
  let map f (ExceptT ma) = ExceptT (map (Result.map f) ma)

instance Monad m => Applicative (ExceptT e m) =
  let pure x = ExceptT (pure (Ok x))
  let map2 f left right =
    ExceptT
      (do {
        first <- run_except left
        match first with
        | Err e -> pure (Err e)
        | Ok a -> do {
          second <- run_except right
          pure (map (f a) second)
        }
      })

instance Monad m => Monad (ExceptT e m) =
  let flat_map f action =
    ExceptT
      (do {
        res <- run_except action
        match res with
        | Err e -> pure (Err e)
        | Ok x -> run_except (f x)
      })

instance MonadTrans (ExceptT e) =
  let lift ma = ExceptT (map Ok ma)

type WriterT w (m : Type -> Type) a = WriterT (m (a, w))

run_writer : (WriterT w m a)^c -> (m (a, w))^c
let run_writer (WriterT ma) = ma

tell_w : Applicative m => w^c -> (WriterT w m Unit)^c
let tell_w w = WriterT (pure ((), w))

instance Functor m => Functor (WriterT w m) =
  let map f (WriterT ma) = WriterT (map (fun (a, w) -> (f a, w)) ma)

instance (Monoid w, Applicative m) => Applicative (WriterT w m) =
  let pure x = WriterT (pure (x, empty))
  let map2 f (WriterT l) (WriterT r) =
    WriterT (map2 (fun (a, w1) (b, w2) -> (f a b, combine w1 w2)) l r)

instance (Monoid w, Monad m) => Monad (WriterT w m) =
  let flat_map f (WriterT ma) =
    WriterT
      (do {
        (a, w1) <- ma
        (b, w2) <- run_writer (f a)
        pure (b, combine w1 w2)
      })

instance Monoid w => MonadTrans (WriterT w) =
  let lift ma = WriterT (map (_, empty) ma)

type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))

run_state : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
let run_state (StateT step) s = step s

modify_s : Applicative m => (s -> s)^c -> (StateT s m Unit)^c
let modify_s f = StateT (fun s -> pure ((), f s))

instance Functor m => Functor (StateT s m) =
  let map f (StateT step) = StateT (fun s -> map (fun (a, next) -> (f a, next)) (step s))

instance Monad m => Applicative (StateT s m) =
  let pure x = StateT (fun s -> pure (x, s))
  let map2 f left right =
    StateT (fun s -> do {
      (a, s1) <- run_state left s
      (b, s2) <- run_state right s1
      pure (f a b, s2)
    })

instance Monad m => Monad (StateT s m) =
  let flat_map f action =
    StateT (fun s -> do {
      (a, s1) <- run_state action s
      run_state (f a) s1
    })

instance MonadTrans (StateT s) =
  let lift ma =
    StateT (fun s -> do {
      a <- ma
      pure (a, s)
    })
";

#[derive(Debug, Default, Clone, Copy)]
struct DictMetrics {
    dict_count: usize,
    total_nodes: usize,
    max_depth: usize,
    lambdas: usize,
    applies: usize,
    supers: usize,
    instances: usize,
}

fn measure_dict(d: &Dict, metrics: &mut DictMetrics) -> usize {
    metrics.total_nodes += 1;
    let depth = match d {
        Dict::Super { dict, .. } => {
            metrics.supers += 1;
            1 + measure_dict(dict, metrics)
        }
        Dict::Lambda { body, .. } => {
            metrics.lambdas += 1;
            1 + measure_dict(body, metrics)
        }
        Dict::Apply { func, args } => {
            metrics.applies += 1;
            let f_depth = measure_dict(func, metrics);
            let a_depth = args
                .iter()
                .map(|a| measure_dict(a, metrics))
                .max()
                .unwrap_or(0);
            1 + f_depth.max(a_depth)
        }
        Dict::Instance { args, .. } => {
            metrics.instances += 1;
            1 + args
                .iter()
                .map(|a| measure_dict(a, metrics))
                .max()
                .unwrap_or(0)
        }
        Dict::Structural { fields, .. } => {
            1 + fields
                .iter()
                .map(|a| measure_dict(a, metrics))
                .max()
                .unwrap_or(0)
        }
        Dict::Given(_)
        | Dict::Value { .. }
        | Dict::Opened { .. }
        | Dict::Field(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Error => 1,
    };
    metrics.max_depth = metrics.max_depth.max(depth);
    depth
}

fn measure_dicts(dicts: &[Dict]) -> DictMetrics {
    let mut m = DictMetrics {
        dict_count: dicts.len(),
        ..DictMetrics::default()
    };
    for d in dicts {
        measure_dict(d, &mut m);
    }
    m
}

#[derive(Debug, Default, Clone, Copy)]
struct CheckReport {
    steps: u64,
    max_depth: u64,
    entail_calls: u64,
    quant_applications: u64,
    instance_resolutions: u64,
    dicts: DictMetrics,
}

struct LastCheck {
    diagnostics: Vec<Diagnostic>,
    dicts: Vec<Dict>,
    instances: Vec<InstanceInfo>,
    report: CheckReport,
}

fn check_all_with_limits(modules: &[(&str, &str)], limits: Limits) -> LastCheck {
    let mut done: HashMap<String, Interface> = HashMap::new();
    let mut last = LastCheck {
        diagnostics: Vec::new(),
        dicts: Vec::new(),
        instances: Vec::new(),
        report: CheckReport::default(),
    };

    for (index, (name, text)) in modules.iter().enumerate() {
        let mut sources = SourceMap::default();
        let file = sources.add(format!("{name}.fl"), *text);
        let parse = syntax::parse(text, file);
        let syntax_info = resolve::module_syntax(&parse.tree, text, file);
        let module = Module {
            name,
            file,
            text,
            tree: &parse.tree,
            syntax: &syntax_info,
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
            limits,
            no_let_assert: false,
            thresholds: Thresholds::default(),
            watched: Watched::none(),
            stages_by_class: false,
            foreign_backend: ForeignBackendSpec::default_js(),
            validate_foreign_metadata: true,
            native_overrides: None,
            plugin_attributes: &[],
        };
        let is_last = index + 1 == modules.len();
        if is_last {
            let known = Builtins::new(builtins());
            let mut checker = checker_in(
                &module,
                &imported,
                &known,
                options,
                StaticContext::default(),
            );
            #[cfg(not(target_arch = "wasm32"))]
            {
                checker.classes.stats.enabled = true;
            }
            checker.module(module.tree);
            checker.check_pending_indices();
            let evidence = mem::take(&mut checker.classes.evidence);
            let dicts: Vec<Dict> = evidence.into_iter().map(|(_, d)| d).collect();
            let instances = mem::take(&mut checker.typing.instances);
            diagnostics.extend(checker.diagnostics);
            diagnostics.retain(|d| !d.unnecessary());
            #[cfg(not(target_arch = "wasm32"))]
            let report = CheckReport {
                steps: checker.classes.stats.steps,
                max_depth: checker.classes.stats.max_depth,
                entail_calls: checker.classes.stats.entail_calls,
                quant_applications: checker.classes.stats.quant_applications,
                instance_resolutions: checker.classes.stats.instance_resolutions,
                dicts: measure_dicts(&dicts),
            };
            #[cfg(target_arch = "wasm32")]
            let report = CheckReport {
                dicts: measure_dicts(&dicts),
                ..CheckReport::default()
            };
            last = LastCheck {
                diagnostics,
                dicts,
                instances,
                report,
            };
        } else {
            let (more, _) =
                check_with_evidence(&module, &imported, builtins(), options, &mut interface);
            diagnostics.extend(more);
            diagnostics.retain(|d| !d.unnecessary());
            assert!(diagnostics.is_empty(), "{name}: {diagnostics:?}");
            let encoded = iface::write(&interface).expect("publishable interface");
            let decoded = iface::read(encoded.as_bytes(), name).expect("interface round trip");
            assert_eq!(decoded, interface);
            done.insert((*name).to_owned(), decoded);
        }
    }
    last
}

fn error_codes(modules: &[(&str, &str)]) -> Vec<(Code, String)> {
    let (diags, _) = check_all(modules);
    diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message))
        .collect()
}

fn errors_only(diags: Vec<Diagnostic>) -> Vec<Diagnostic> {
    diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}
