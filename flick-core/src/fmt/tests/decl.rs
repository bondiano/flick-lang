//! Layout of declarations and types.

use super::fmt;
use crate::diagnostics::Severity;
use crate::source::SourceMap;

#[test]
fn preserves_a_private_module_header() {
    let src = "private module App.Hidden exposing (answer)\nanswer : Int\nlet answer = 42\n";
    let out = fmt(src);
    assert!(
        out.starts_with("private module App.Hidden exposing (answer)"),
        "{out}"
    );
}

#[test]
fn formats_module_contract_without_changing_manifest_equality() {
    let src = "type module HashKey =\n  type Key\n  equality:Eq.Dict Key\n  instance Eq Key from equality\n  type Value=String\n";
    assert_eq!(
        fmt(src),
        "type module HashKey =\n  type Key\n  equality : Eq.Dict Key\n  instance Eq Key from equality\n  type Value = String\n"
    );
}

#[test]
fn formats_parameterized_module_headers_and_named_applications() {
    let src = "module HashSet.Make(K:HashKey) exposing (Set,empty)\nmodule Names=HashSet.Make(CaseInsensitive)\n";
    assert_eq!(
        fmt(src),
        "module HashSet.Make(K : HashKey) exposing (Set, empty)\nmodule Names = HashSet.Make(CaseInsensitive)\n"
    );
}

#[test]
fn formats_anonymous_parameterized_declarations_and_preserves_comments() {
    let src = "module App.Return(F:Factory):Factory=module (K:Input) ->\n  // Keep the application inside the closure.\n  module Built=F(K)\n\n  answer:Int\n  let answer=Built.answer\n";
    assert_eq!(
        fmt(src),
        "module App.Return(F : Factory) : Factory = module (K : Input) ->\n  // Keep the application inside the closure.\n  module Built = F(K)\n\n  answer : Int\n  let answer = Built.answer\n"
    );
}

#[test]
fn formats_inline_module_members_and_keeps_their_scope() {
    let src = "module App.Main exposing (answer)\nlet seed=41\nmodule Child exposing (value)=\n  type Key=Key Int\n  value:Key\n  let value=Key(seed+1)\nlet answer=Child.value\n";
    let out = fmt(src);
    assert!(out.contains("module Child exposing (value) =\n  type Key = Key Int\n  value : Key\n  let value = Key (seed + 1)\n"), "{out}");
    assert!(out.ends_with("let answer = Child.value\n"), "{out}");
}

#[test]
fn formats_nominal_requirements_and_existential_module_values() {
    let src = "type module Runtime =\n  type Key\n  class Eq=Core.Eq\n  service Clock=Time.Clock\n\nresult:exists K:Runtime. K.Key\nlet result=unpack packed as K in K.value\nlet packed=pack Concrete as Runtime\n";
    let out = fmt(src);
    assert!(out.contains("class Eq = Core.Eq\n"), "{out}");
    assert!(out.contains("service Clock = Time.Clock\n"), "{out}");
    assert!(
        out.contains("result : exists K : Runtime. K.Key\n"),
        "{out}"
    );
    assert!(
        out.contains("let result =\n  unpack packed as K in K.value\n"),
        "{out}"
    );
    assert!(
        out.contains("let packed = pack Concrete as Runtime\n"),
        "{out}"
    );
}

#[test]
fn omits_redundant_outer_forall_on_nonrecursive_functions() {
    let src = "module App.Main exposing (eval)\n\ntype Expr a = IntLit Int : Expr Int | BoolLit Bool : Expr Bool\n\neval : forall a. Expr a -> a\nlet eval e =\n  match e with\n  | IntLit n -> n\n  | BoolLit b -> b\n";
    let out = fmt(src);
    assert!(out.contains("eval : Expr a -> a\n"), "{out}");
    for text in [src, out.as_str()] {
        let mut sources = SourceMap::default();
        let file = sources.add("App/Main.fl", text);
        let errors: Vec<_> = crate::check(&sources, file)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert!(errors.is_empty(), "{errors:?}");
    }
}

#[test]
fn omits_redundant_outer_forall_on_instance_methods() {
    let src = "instance Monad m => Applicative (ExceptT e m) =\n  pure : forall c a. a^c -> (ExceptT e m a)^c\n  let pure value = ExceptT (pure (Ok value))\n  state : forall c a. (forall v. e^v -> a)^c -> (ExceptT e m a)^c\n  let state step = step\n";
    let out = fmt(src);
    assert!(out.contains("pure : a^c -> (ExceptT e m a)^c\n"), "{out}");
    assert!(
        out.contains("state : (forall v. e^v -> a)^c -> (ExceptT e m a)^c\n"),
        "{out}"
    );
}

#[test]
fn keeps_instance_forall_that_shadows_a_head_variable() {
    let src = "instance Monad m => Applicative (ExceptT e m) =\n  pure : forall m a. a -> ExceptT e m a\n  let pure value = ExceptT (pure (Ok value))\n";
    let out = fmt(src);
    assert!(
        out.contains("pure : forall m a. a -> ExceptT e m a\n"),
        "{out}"
    );
}

#[test]
fn omits_redundant_outer_forall_on_foreign_declarations() {
    let src = "first : forall a. List a -> a\nforeign pure first from \"./x.js\" \"first\"\n\nrank : (forall a. a -> a) -> Int\nforeign pure rank from \"./x.js\" \"rank\"\n\nphantom : forall a. Int\nforeign pure phantom from \"./x.js\" \"phantom\"\n";
    let out = fmt(src);
    assert!(out.contains("first : List a -> a\n"), "{out}");
    assert!(out.contains("rank : (forall a. a -> a) -> Int\n"), "{out}");
    assert!(out.contains("phantom : forall a. Int\n"), "{out}");
}

#[test]
fn local_forall_respects_enclosing_type_variables() {
    let safe = "outer : Float -> (Float, String)\nlet outer x =\n  inner : forall a. a -> a\n  let inner = identity\n  (inner x, inner \"ok\")\n";
    let safe_out = fmt(safe);
    assert!(safe_out.contains("inner : a -> a\n"));

    let shadowed = "outer : forall a. a -> a\nlet outer x =\n  inner : forall a. a -> a\n  let inner = identity\n  inner x\n";
    let out = fmt(shadowed);
    assert!(out.contains("outer : a -> a\n"), "{out}");
    assert!(out.contains("inner : forall a. a -> a\n"), "{out}");
    for text in [safe, shadowed, safe_out.as_str(), out.as_str()] {
        let mut sources = SourceMap::default();
        let file = sources.add("App/Main.fl", text);
        let errors: Vec<_> = crate::check(&sources, file)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert!(errors.is_empty(), "{errors:?}");
    }
}

#[test]
fn keeps_forall_when_its_binding_may_matter() {
    let src = "depth : forall a. Nested a -> Float\nlet rec depth x = depth x\n\nrec {\n  mutual : forall a. a -> a\n  let mutual x = x\n}\n\napply : (forall a. a -> a) -> Float\nlet apply f = f 1\n\nunused : forall a. Int -> Int\nlet unused x = x\n\ncommented : forall a. /* keep */ a -> a\nlet commented x = x\n";
    let out = fmt(src);
    for snippet in [
        "depth : forall a. Nested a -> Float",
        "mutual : forall a. a -> a",
        "apply : (forall a. a -> a) -> Float",
        "unused : forall a. Int -> Int",
        "commented : forall a. /* keep */ a -> a",
    ] {
        assert!(out.contains(snippet), "missing {snippet}: {out}");
    }
}

/// Variants share a line when they fit; `deriving` takes its own unless a
/// broken record ends before it.
#[test]
fn lays_out_variants_and_deriving() {
    let src = "type Option a = None | Some a\ntype Shape = Circle Point Float | Rect { origin : Point; size : Point } | Empty | Polygon (List Point) deriving Eq, Show\ntype alias Wrapped (f : Type -> Type) a = {\n  value : f a;\n} deriving Schema\ntype alias Point = { x : Float; y : Float } deriving Eq\nrefined type Port = Float where fun n -> n > 0 && n < 65536\n  deriving Eq, Hash\nkind Nullability = NonNull | Nullable\n";
    insta::assert_snapshot!(fmt(src), @r#"
    type Option a = None | Some a
    type Shape =
      | Circle Point Float
      | Rect { origin : Point; size : Point }
      | Empty
      | Polygon (List Point)
      deriving Eq, Show
    type alias Wrapped (f : Type -> Type) a = {
      value : f a
    } deriving Schema
    type alias Point = { x : Float; y : Float }
      deriving Eq
    refined type Port = Float where fun n -> n > 0 && n < 65536
      deriving Eq, Hash
    kind Nullability = NonNull | Nullable
    "#);
}

/// The constructors of a GADT take a line each, however short.
#[test]
fn lays_out_a_gadt_one_constructor_per_line() {
    let src = "type Expr a = IntLit Int : Expr Int | Apply (Expr (b -> a)) (Expr b)  :  Expr a | Lit a\ntype S = Show b=>S b:S | ( Eq a,Show a ) => P a : S\n";
    insta::assert_snapshot!(fmt(src), @r#"
    type Expr a =
      | IntLit Int : Expr Int
      | Apply (Expr (b -> a)) (Expr b) : Expr a
      | Lit a
    type S =
      | Show b => S b : S
      | (Eq a, Show a) => P a : S
    "#);
}

/// A signature that does not fit puts its type on the next lines, a parameter per line.
#[test]
fn breaks_signatures_after_their_colon() {
    let src = "load_everything : UserId -> SessionToken -> RequestContext ->{Users, Sessions, Log; NotFound, Expired} Profile\nwith_path : forall l p q h b r e s p2. PureCodec Json p2 -> Endpoint l (Request p q h b ->{r; e} s) -> Endpoint l (Request p2 q h b ->{r; e} s)\nshort : forall a. Eq a => a -> a -> Bool\n";
    insta::assert_snapshot!(fmt(src), @r#"
    load_everything :
      UserId -> SessionToken -> RequestContext ->{Users, Sessions, Log; NotFound, Expired} Profile
    with_path :
      forall l p q h b r e s p2.
      PureCodec Json p2 ->
      Endpoint l (Request p q h b ->{r; e} s) ->
      Endpoint l (Request p2 q h b ->{r; e} s)
    short : forall a. Eq a => a -> a -> Bool
    "#);
}

#[test]
fn a_named_effect_set_stays_on_its_arrow() {
    assert_eq!(
        fmt("f: (A ->Sets.Held   B) -> List A ->Held   List B\n"),
        "f : (A ->Sets.Held B) -> List A ->Held List B\n"
    );
}

/// Empty rows of an arrow are dropped; elsewhere `none` stays.
#[test]
fn drops_empty_arrow_rows() {
    let src = "f : A ->{none; E} B\ng : A ->{none /* why */; E} B\nh : A ->{Log; none} B\ni : Eff none none A\nj : A ->{none; none} B\nk : A ->{; none} B\n";
    insta::assert_snapshot!(fmt(src), @r#"
    f : A ->{; E} B
    g : A ->{/* why */; E} B
    h : A ->{Log} B
    i : Eff none none A
    j : A ->{} B
    k : A ->{} B
    "#);
}

/// An arrow needs no `;` before an empty error slot. In an alias body it
/// still separates services from errors.
#[test]
fn drops_the_semicolon_a_set_does_not_need() {
    let src = "f : A ->{...Env;} B\ng : A ->{...Env, -Log ; } B\nh : A ->{...Env; Boom} B\ni : A ->{...Env; none} B\nj : A ->{...Env; /* why */} B\nk : A ->{Log;} B\ntype alias Errs = {...UserErrors;}\n";
    insta::assert_snapshot!(fmt(src), @r#"
    f : A ->{...Env} B
    g : A ->{...Env, -Log} B
    h : A ->{...Env; Boom} B
    i : A ->{...Env} B
    j : A ->{...Env /* why */} B
    k : A ->{Log} B
    type alias Errs = {...UserErrors;}
    "#);
}

#[test]
fn drops_empty_error_rows_in_nested_arrows_without_losing_comments() {
    let src = "main : Unit ->{Async; none} Unit\ncallback : (Unit ->{Async; none} Unit) ->{Log | r; none} Unit\ncommented : Unit ->{Async; none /* cannot fail */} Unit\nleading : Unit ->{Async; /* no errors */ none} Unit\nfallible : Unit ->{Async; Error} Unit\nopen : Unit ->{Async; e} Unit\n";
    insta::assert_snapshot!(fmt(src), @r#"
    main : Unit ->{Async} Unit
    callback : (Unit ->{Async} Unit) ->{Log | r} Unit
    commented : Unit ->{Async /* cannot fail */} Unit
    leading : Unit ->{Async /* no errors */} Unit
    fallible : Unit ->{Async; Error} Unit
    open : Unit ->{Async; e} Unit
    "#);
}

/// A block comment in a row is spaced as a word, braces stay tight.
#[test]
fn spaces_comments_in_rows_as_words() {
    let src = "f : A ->{Log /* a */, Db; E} B\ng : A ->{Log; E /* b */} B\ntype alias S = {Log /* c */}\nh : A ->{/* d */ Log; E} B\n";
    insta::assert_snapshot!(fmt(src), @r#"
    f : A ->{Log /* a */, Db; E} B
    g : A ->{Log; E /* b */} B
    type alias S = {Log /* c */}
    h : A ->{/* d */ Log; E} B
    "#);
}

/// Members, foreign metadata and `rec` groups go one per line.
#[test]
fn puts_members_and_metadata_on_their_own_lines() {
    let src = "module App.Shapes exposing (Shape(..), area, Nullability, aaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbb, cccccccccccc)\nimport App.Domain exposing (User, Role(..))\ninstance Show a => Show (List a) = show : List a -> String\nclass Show a =\n  show : a -> String\n\n  debug : a -> String\nread_text : Path ->{Async; FsError} String\nforeign read_text from \"./fs.js\" \"readText\"\n    arity 1\n    catch FsError.from_js\nrec {\n  is_even : Float -> Bool\n  let is_even n = if n == 0 then true else is_odd (n - 1)\n}\nsql table Users \"users\" {\n  id : bigint primary key generated always as UserId via user_id_codec\n}\n";
    insta::assert_snapshot!(fmt(src), @r#"
    module App.Shapes exposing (
      Shape(..),
      area,
      Nullability,
      aaaaaaaaaaaaaaaaaa,
      bbbbbbbbbbbbbbbbbb,
      cccccccccccc,
    )
    import App.Domain exposing (User, Role(..))
    instance Show a => Show (List a) =
      show : List a -> String
    class Show a =
      show : a -> String

      debug : a -> String
    read_text : Path ->{Async; FsError} String
    foreign read_text from "./fs.js" "readText"
      arity 1
      catch FsError.from_js
    rec {
      is_even : Float -> Bool
      let is_even n = if n == 0 then true else is_odd (n - 1)
    }
    sql table Users "users" {
      id : bigint primary key generated always as UserId via user_id_codec
    }
    "#);
}

/// An attribute keeps its own line and stays tight after `@`.
#[test]
fn keeps_attributes() {
    let src = "@ lang  int\ntype Int\nclass Monad m =\n  @lang pure\n  pure : a -> m a\ntype Option a = @lang none None | @lang some Some a\n";
    insta::assert_snapshot!(fmt(src), @r"
    @lang int
    type Int
    class Monad m =
      @lang pure
      pure : a -> m a
    type Option a = @lang none None | @lang some Some a
    ");
}

/// The arguments of a derive are its plugin's words, kept as written; the
/// rest of the declaration is laid out.
#[test]
fn keeps_the_arguments_of_a_derive() {
    let src = "untagged type Level = Low = \"low\" | High = \"high\" deriving   Eq,Schema {wire = \"tag\"}\n";
    insta::assert_snapshot!(fmt(src), @r#"
    untagged type Level = Low = "low" | High = "high"
      deriving Eq, Schema {wire = "tag"}
    "#);
}

/// An effect keeps the class of each operation before its name.
#[test]
fn keeps_the_classes_of_an_effects_operations() {
    let src = "effect Emit a =\n  control   emit : a ->{} Unit\n  abort stop :   forall b. Unit ->{} b\n  tail : Unit ->{} a\n";
    insta::assert_snapshot!(fmt(src), @r"
    effect Emit a =
      control emit : a ->{} Unit
      abort stop : forall b. Unit ->{} b
      tail : Unit ->{} a
    ");
}

/// A handler keeps `return` before the pattern of its arm.
#[test]
fn keeps_the_return_arm_of_a_handler() {
    let src = "let collect body =\n  try body () with\n  | Emit.emit x ->   [x] ++ resume ()\n  | return   () -> []\n";
    insta::assert_snapshot!(fmt(src), @r"
    let collect body =
      try body () with
      | Emit.emit x -> [x] ++ resume ()
      | return () -> []
    ");
}

/// A proof that does not fit its line puts `where` and its goal on the next
/// line, at the declaration's column, and lays its proof out as a `let`
/// body; a short one stays on one line.
#[test]
fn breaks_a_proof_before_its_goal() {
    let src = "proof right_identity (v : Option a) where equal (flat_map pure v) v =\n  match v with\n  | None -> refl\n  | Some x -> refl\nproof same\nwhere same_type a a =\n  refl\nproof step (x : Bool) (h:equal x true)\nwhere holds x = h\n";
    insta::assert_snapshot!(fmt(src), @r"
    proof right_identity (v : Option a)
    where equal (flat_map pure v) v =
      match v with
      | None -> refl
      | Some x -> refl
    proof same where same_type a a = refl
    proof step (x : Bool) (h : equal x true) where holds x = h
    ");
    let src = "module M exposing (x) =\n  proof long_one (xs : List Int) where equal (List.reverse (List.reverse xs)) xs = trans (List.reverse_reverse xs) refl\n";
    insta::assert_snapshot!(fmt(src), @r"
    module M exposing (x) =
      proof long_one (xs : List Int)
      where equal (List.reverse (List.reverse xs)) xs = trans (List.reverse_reverse xs) refl
    ");
}

/// A law of a class lays out as a proof without its proof.
#[test]
fn breaks_a_law_before_its_goal() {
    let src = "class Functor (f : Type -> Type) =
  map : (a -> b) -> f a -> f b
  law identity (v:f a) where equal (map (fun x -> x) v) v
  law composition (g : b -> c) (h : a -> b) (v : f a) where equal (map (fun x -> g (h x)) v) (map g (map h v))
";
    insta::assert_snapshot!(fmt(src), @r"
    class Functor (f : Type -> Type) =
      map : (a -> b) -> f a -> f b
      law identity (v : f a) where equal (map (fun x -> x) v) v
      law composition (g : b -> c) (h : a -> b) (v : f a)
      where equal (map (fun x -> g (h x)) v) (map g (map h v))
    ");
}

/// A contract of one entry stays on the `let`'s line when it fits; several
/// entries take a line each under `where`, and the body a line under `=`.
#[test]
fn lays_out_a_contract_under_where() {
    let src = "inc : Int -> Int\nlet inc x where require (x < 10) = x + 1\ndec : Int -> Int\nlet dec x\nwhere\n    require (x > 0)\n    ensure (fun y -> y < x)\n= x - 1\n";
    insta::assert_snapshot!(fmt(src), @r"
    inc : Int -> Int
    let inc x where require (x < 10) = x + 1
    dec : Int -> Int
    let dec x
    where
      require (x > 0)
      ensure (fun y -> y < x)
    =
      x - 1
    ");
}

#[test]
fn formats_when_attribute_before_module_header() {
    let src = "/// Node runner.\n@when   \"js && !browser\"\nmodule   App.Node   exposing ( main )\n\nlet main () = ()\n";
    insta::assert_snapshot!(fmt(src), @r#"
    /// Node runner.
    @when "js && !browser"
    module App.Node exposing (main)

    let main () = ()
    "#);
}

#[test]
fn preserves_inline_foreign_code_and_preambles_byte_for_byte() {
    let preamble =
        "\"\"\"\n  const k = 2;   \n\tfunction helper(x) {\n    return x * k;\n  }\n  \"\"\"";
    let body = "\"\"\"\n  (d) => helper(d)   \n  \"\"\"";
    let raw = "r#\"(x) => \"raw  \" + x\"#";
    let unformatted = format!(
        "foreign   module   inline   {preamble}\n\ncos : Float -> Float\nforeign   pure   cos   from   inline   \"(d) => Math.cos(d)\"\n\nscaled : Float -> Float\nforeign   scaled   from   inline   {body}\n  arity   1\n\ntag : String -> String\nforeign   tag   from   inline   {raw}\n"
    );
    let expected = format!(
        "foreign module inline {preamble}\n\ncos : Float -> Float\nforeign pure cos from inline \"(d) => Math.cos(d)\"\n\nscaled : Float -> Float\nforeign scaled from inline {body}\n  arity 1\n\ntag : String -> String\nforeign tag from inline {raw}\n"
    );
    let mut map = SourceMap::default();
    let file = map.add("inline.fl", &unformatted);
    let (formatted, kept) =
        super::format_reporting(&unformatted, file, &|_| None).unwrap_or_else(|d| panic!("{d:?}"));
    assert!(kept.is_empty(), "left as written: {kept:?}\n{formatted}");
    assert_eq!(
        formatted, expected,
        "inline foreign literals must survive byte for byte"
    );
    assert_eq!(
        super::format(&formatted, file).as_deref(),
        Ok(formatted.as_str()),
        "formatting must be idempotent"
    );
}

#[test]
fn formats_ownership_modifiers_on_types_binders_classes_and_contracts() {
    let src = "linear   type   Ticket = Ticket Int\naffine   type   Lease = Lease Int\nopaque   linear   type   Secret = Secret Ticket\nclass   Inspect   (linear   a) =\n  tag : a -> String\ntype module Cap =\n  linear   type   Handle\n  affine   type   Badge\nid_linear : forall (linear a) (affine b). a -> b -> a\nlet id_linear x _ = x\n";
    let expected = "linear type Ticket = Ticket Int\naffine type Lease = Lease Int\nopaque linear type Secret = Secret Ticket\nclass Inspect (linear a) =\n  tag : a -> String\ntype module Cap =\n  linear type Handle\n  affine type Badge\nid_linear : forall (linear a) (affine b). a -> b -> a\nlet id_linear x _ = x\n";
    let out = fmt(src);
    assert_eq!(out, expected);
    assert_eq!(
        fmt(&out),
        expected,
        "ownership formatting must be idempotent"
    );
}
