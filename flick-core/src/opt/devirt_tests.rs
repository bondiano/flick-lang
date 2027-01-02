use super::optimize;
use super::tests::{builtin_arity, builtin_generic, release};
use crate::ir::tests::check_text;

/// `Default` of `derive_default.fl`, with `GDefault` over `Generic` and the
/// instance of `Float`, and `Point` after it.
const DEFAULT: &str = "module App exposing (..)\n\nimport Generic exposing (Generic(..), Sum(..), Con(..), Field(..))\n\n/// A value of each type: the first constructor, each field its default.\nclass Default a =\n  default : a\n  default : (Generic a rep, GDefault rep) => a\n  let default = from_rep gdefault\n\nclass GDefault rep =\n  gdefault : rep\n\ninstance GDefault Unit =\n  let gdefault = ()\n\ninstance (Default a, GDefault rest) => GDefault (Field l a, rest) =\n  let gdefault = (Field default, gdefault)\n\ninstance GDefault fields => GDefault (Con n fields) =\n  let gdefault = Con gdefault\n\ninstance GDefault a => GDefault (Sum a b) =\n  let gdefault = Inl gdefault\n\ninstance Default Float =\n  let default = 0\n\ntype Point = Point Float Float\n";

/// The declaration of `name`, including an initializer the printer wraps.
fn line<'a>(js: &'a str, name: &str) -> &'a str {
    let start = format!("export const {name} = ");
    let at = js
        .find(&start)
        .unwrap_or_else(|| panic!("no {name} in\n{js}"));
    let rest = &js[at..];
    let end = rest
        .find(";\n")
        .unwrap_or_else(|| panic!("no end of {name} in\n{js}"));
    &rest[..=end]
}

#[test]
fn a_default_through_generic_is_the_method_written_by_hand() {
    let derived = release(&format!("{DEFAULT}  deriving Default\n"));
    let hand = release(&format!(
        "{DEFAULT}\ninstance Default Point =\n  let default = Point 0 0\n"
    ));
    let method = "$i_Default_Point$default";
    assert_eq!(line(&derived, method), line(&hand, method));
    assert!(!derived.contains("get default()"), "{derived}");
}

#[test]
fn a_match_of_a_known_constructor_is_the_arm_it_takes() {
    let js = release(
        "module App exposing (pick, pair)\n\n\
         pick : Float\nlet pick =\n  match Some 2.0 with\n  | None -> 0\n  | Some x -> x\n\n\
         pair : Float\nlet pair =\n  match (1.0, Some 3.0) with\n  | (a, Some b) -> a + b\n  | _ -> 0\n",
    );
    assert_eq!(line(&js, "pick"), "export const pick = 2;");
    assert_eq!(line(&js, "pair"), "export const pair = 4;");
}

#[test]
fn a_known_default_is_taken_apart_where_it_is_and_named_elsewhere() {
    let js = release(&format!(
        "{DEFAULT}  deriving Default\n\n\
         type Shape = Rect Point Point | Circle Float\n  deriving Default\n\n\
         sum : Float\nlet sum =\n  let Point x y = (default : Point)\n  x + y\n\n\
         whole : Point\nlet whole = default\n\n\
         kind : String\nlet kind =\n  match (default : Shape) with\n  | Circle _ -> \"circle\"\n  | Rect _ _ -> \"rect\"\n"
    ));
    assert_eq!(line(&js, "sum"), "export const sum = 0;");
    // the shared value, not a copy of it
    assert_eq!(
        line(&js, "whole"),
        "export const whole = $i_Default_Point$default;"
    );
    assert_eq!(line(&js, "kind"), "export const kind = \"rect\";");
    // a default that uses another default is a value too
    assert!(
        line(&js, "$i_Default_Shape$default").contains("Rect#"),
        "{js}"
    );
}

#[test]
fn settling_data_does_not_expand_a_recursive_method_function() {
    use std::cell::Cell;

    use crate::ir::tests::check_text;
    use crate::ir::{self, Expr, ExprKind, ItemKind};
    use flick_backend_support::opt::devirt::{Lookup, methods};
    use flick_ir::Dict;

    let (mut module, _) = check_text(
        "Recursive",
        "module Recursive exposing (..)\ntype Tree = Leaf | Node Tree Tree\n  deriving Eq\n",
    )
    .expect("a recursive derived instance");
    let (name, method, at) = module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Instance { info, methods } => methods
                .iter()
                .find(|(name, _)| name == "eq")
                .map(|(_, body)| (info.name.clone(), body.clone(), item.span)),
            _ => None,
        })
        .expect("Eq Tree method");
    let dict = Dict::Instance {
        module: module.name.clone(),
        name: name.clone(),
        args: Vec::new(),
    };
    let mut value = Expr::new(
        ExprKind::Method {
            dict,
            name: "eq".to_owned(),
            type_args: Vec::new(),
        },
        at,
    );
    let original = value.clone();
    // Model a known method imported from a different module. Looking up its
    // function is enough to know it cannot fold to a data value; following
    // recursive calls inside it would branch once per recursive field.
    module.name = "Client".to_owned();
    module.items.clear();
    let lookups = Cell::new(0);
    let generic = |owner: &str, member: &str| {
        assert_eq!(owner, "Recursive");
        assert_eq!(member, format!("{name}#eq"));
        lookups.set(lookups.get() + 1);
        assert_eq!(
            lookups.get(),
            1,
            "data settling must not follow a method function's body"
        );
        Some(super::Generic {
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            body: method.clone(),
            projection: None,
            cases: Vec::new(),
            inline: None,
            optimize: None,
            no_alloc: None,
        })
    };
    let table = ir::lang_items();
    let known = crate::codegen::Known::of(&table);
    let lookup = Lookup::new(&module, &generic, &known);
    assert!(!methods(&mut value, &lookup, &mut 0, 0));
    assert_eq!(value, original);
    assert_eq!(lookups.get(), 1);
}

/// A default of a class of another module, which an instance here takes,
/// is taken apart here with the spans of this module's file: Go's line
/// directives and the IR's files read every span of a module as its own.
#[test]
fn a_default_of_another_module_takes_the_spans_of_this_one() {
    let (mut ir, interface) = check_text(
        "App",
        "module App exposing (..)\n\nimport Resource exposing (Close(..))\nimport Host\n\n\
         type Plain = Plain String\n\n\
         instance Close Plain =\n  let close _ (Plain name) = Host.raw_stdout_line name\n",
    )
    .expect("lowers");
    let own = ir.items[0].span.file;
    optimize(
        &mut ir,
        &|name: &str| interface.exports_value(name),
        &builtin_generic,
        &builtin_arity,
    );
    let mut files = Vec::new();
    ir.each_span_mut(&mut |span| files.push(span.file));
    assert!(
        files.iter().all(|f| *f == own),
        "spans of {files:?}, all of {own:?} expected"
    );
}

const QUANTIFIED_STACK_JS_SRC: &str = r"module App exposing (run_static, run_dyn_primary, run_dyn_bias)

class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =
  quant_lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

type Identity a = Identity a
run_id : Identity a -> a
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

instance QuantTrans (ReaderT r) =
  let quant_lift ma = ReaderT (fun _ -> ma)

type Outcome e a = Failure e | Success a

type ExceptT e (m : Type -> Type) a = ExceptT (m (Outcome e a))
run_except : (ExceptT e m a)^c -> (m (Outcome e a))^c
let run_except (ExceptT ma) = ma

instance Functor m => Functor (ExceptT e m) =
  let map f (ExceptT ma) =
    ExceptT (map (match _ with | Failure e -> Failure e | Success x -> Success (f x)) ma)

instance Monad m => Applicative (ExceptT e m) =
  let pure x = ExceptT (pure (Success x))
  let map2 f left right =
    ExceptT
      (do {
        first <- run_except left
        match first with
        | Failure e -> pure (Failure e)
        | Success a -> do {
          second <- run_except right
          pure (match second with | Failure e -> Failure e | Success b -> Success (f a b))
        }
      })

instance Monad m => Monad (ExceptT e m) =
  let flat_map f action =
    ExceptT
      (do {
        res <- run_except action
        match res with
        | Failure e -> pure (Failure e)
        | Success x -> run_except (f x)
      })

instance QuantTrans (ExceptT e) =
  let quant_lift ma = ExceptT (map Success ma)

type TallyT (m : Type -> Type) a = TallyT (m (a, Int))
run_tally : (TallyT m a)^c -> (m (a, Int))^c
let run_tally (TallyT ma) = ma

instance Functor m => Functor (TallyT m) =
  let map f (TallyT ma) = TallyT (map (fun (a, n) -> (f a, n)) ma)

instance Applicative m => Applicative (TallyT m) =
  let pure x = TallyT (pure (x, 0))
  let map2 f (TallyT l) (TallyT r) =
    TallyT (map2 (fun (a, n1) (b, n2) -> (f a b, n1 + n2)) l r)

instance Monad m => Monad (TallyT m) =
  let flat_map f (TallyT ma) =
    TallyT
      (do {
        (a, n1) <- ma
        (b, n2) <- run_tally (f a)
        pure (b, n1 + n2)
      })

instance QuantTrans TallyT =
  let quant_lift ma = TallyT (map (_, 1) ma)

type DynStack =
  | (QuantTrans t0, QuantTrans t1) => DynStack (t0 (t1 Identity) Int -> Int) : DynStack

add_shipping : (QuantTrans t0, QuantTrans t1, Monad m) => Int -> (m Int)^c -> (t0 (t1 m) Int)^c
let add_shipping fee action = do {
  subtotal <- quant_lift (quant_lift action)
  pure (subtotal + fee)
}

unwrap_primary : ReaderT Int (ExceptT String Identity) Int -> Int
let unwrap_primary action =
  match run_id (run_except (run_reader action 1)) with
  | Failure _ -> 0
  | Success ok0 -> ok0

unwrap_bias : ReaderT Int (TallyT Identity) Int -> Int
let unwrap_bias action =
  let (inner, cnt) = run_id (run_tally (run_reader action 1))
  inner + cnt

run_static : Int -> Int -> Int
let run_static base fee =
  unwrap_primary (add_shipping fee (pure base))

run_dyn : DynStack -> Int -> Int -> Int
let run_dyn stack base fee =
  match stack with
  | DynStack unwrap -> unwrap (add_shipping fee (pure base))

run_dyn_primary : Int -> Int -> Int
let run_dyn_primary base fee = run_dyn (DynStack unwrap_primary) base fee

run_dyn_bias : Int -> Int -> Int
let run_dyn_bias base fee = run_dyn (DynStack unwrap_bias) base fee
";

#[test]
fn quantified_transformer_stack_specializes_in_js_while_dynamic_gadt_stays_distinct() {
    use std::env;
    use std::process::Command;

    let js = release(QUANTIFIED_STACK_JS_SRC);
    // Static call site must specialize `add_shipping$q_*` with zero `.$Monad` projections inside it.
    let spec_start = js
        .find("const add_shipping$q_")
        .unwrap_or_else(|| panic!("expected specialized add_shipping$q_* in release JS:\n{js}"));
    let spec_line = js[spec_start..]
        .lines()
        .next()
        .expect("specialized function line");
    assert!(
        !spec_line.contains(".$Monad") && !spec_line.contains(".$Applicative"),
        "specialized add_shipping$q_* must eliminate quantified .$Monad / .$Applicative calls:\n{spec_line}"
    );
    // Dynamic GADT consumer keeps polymorphic add_shipping$5 with dynamic .$Monad dispatch.
    let dyn_start = js
        .find("const add_shipping$5")
        .unwrap_or_else(|| panic!("expected dynamic add_shipping$5 for DynStack in:\n{js}"));
    let dyn_line = js[dyn_start..]
        .lines()
        .next()
        .expect("dynamic function line");
    assert!(
        dyn_line.contains(".$Monad("),
        "dynamic add_shipping$5 must preserve runtime .$Monad dispatch:\n{dyn_line}"
    );

    // Execute in Node as an independent runtime oracle (stubbing the single runtime import
    // so this crate unit test never depends on workspace `node_modules`).
    let runnable = js.replace(
        "import * as $rt from \"@flick-lang/effect-ts\";",
        "const $rt = { gadt: (v) => v, match_fail: () => { throw new Error(\"match_fail\"); } };",
    );
    assert!(
        !runnable.contains("import "),
        "oracle script must be self-contained without package imports:\n{runnable}"
    );
    let probe = format!(
        "{runnable}\n\
         const s = run_static(2500)(200);\n\
         const p = run_dyn_primary(2500)(200);\n\
         const b = run_dyn_bias(2500)(200);\n\
         if (s !== 2700 || p !== 2700 || b !== 2701) {{\n\
           throw new Error(`oracle mismatch: static=${{s}} primary=${{p}} bias=${{b}}`);\n\
         }}\n"
    );
    let out = Command::new("node")
        .current_dir(env::temp_dir())
        .args(["--input-type=module", "-e", &probe])
        .output()
        .expect("run node");
    assert!(
        out.status.success(),
        "node oracle failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}
