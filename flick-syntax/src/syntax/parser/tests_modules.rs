#[test]
fn module_contract_has_abstract_and_manifest_types_and_dictionary_requirements() {
    let src = "type module HashKey =\n  type Key\n  equality : Eq.Dict Key\n  instance Eq Key from equality\n  type Value = String\n";
    let tree = sexp(src);
    assert!(
        tree.contains("(ModuleTypeDecl type module HashKey = (Members"),
        "{tree}"
    );
    assert!(tree.contains("(ModuleTypeMember type Key)"), "{tree}");
    assert!(tree.contains("(Signature equality :"), "{tree}");
    assert!(tree.contains("(ModuleInstanceReq instance"), "{tree}");
    assert!(
        tree.contains("(ModuleTypeMember type Value = (NameType String))"),
        "{tree}"
    );
}

#[test]
fn module_contract_rejects_implementations_in_its_body() {
    let src = "type module HashKey =\n  let equality = 1\n  type Key\n";
    assert!(!errors(src).is_empty());
    assert!(sexp("type module HashKey =\n  type Key\n").contains("(ModuleTypeMember type Key)"));
}

#[test]
fn named_parameterized_module_header_and_application_are_distinct_nodes() {
    let header = sexp("module HashSet.Make(K : HashKey) exposing (Set, empty)\n");
    assert!(
        header.contains("(ModuleHeader module (ModulePath HashSet . Make)"),
        "{header}"
    );
    assert!(
        header.contains("(ModuleParam K : (NameType HashKey))"),
        "{header}"
    );
    let application = sexp("module Names = HashSet.Make(CaseInsensitive)\n");
    assert!(
        application.contains("(ModuleApplyDecl module Names ="),
        "{application}"
    );
    assert!(
        application.contains("(ModulePath HashSet . Make)"),
        "{application}"
    );
    assert!(
        application.contains("(ModulePath CaseInsensitive)"),
        "{application}"
    );
}

#[test]
fn inline_module_has_a_scoped_declaration_body() {
    let source = "module App.Article exposing (page)\nlet key = 1\nmodule Comments exposing (thread) =\n  thread : Int\n  let thread = key\npage : Int\nlet page = Comments.thread\n";
    assert!(errors(source).is_empty(), "{:?}", errors(source));
    let tree = sexp(source);
    assert!(
        tree.contains("(InlineModuleDecl module (ModulePath Comments)"),
        "{tree}"
    );
    assert!(tree.contains("(Members (Signature thread"), "{tree}");
    assert!(tree.contains("(LetDecl let (VarPat thread)"), "{tree}");

    // Inline modules also parse without an `exposing` clause.
    let plain = "module Inner =\n  x : Int\n  let x = 1\n";
    assert!(errors(plain).is_empty(), "{:?}", errors(plain));
    let plain_tree = sexp(plain);
    assert!(
        plain_tree.contains("(InlineModuleDecl module (ModulePath Inner) = (Members"),
        "{plain_tree}"
    );
}

#[test]
fn parameterized_module_application_rejects_a_dynamic_module_value_at_the_argument() {
    let source = "module App.Parent exposing (Chosen)\nmodule Chosen = App.Make(packed)\n";
    let parsed = parse_str(source);
    assert!(
        parsed.diagnostics.iter().any(|d| d
            .message
            .contains("a named module, not a `Module Sig` value")),
        "{:?}",
        parsed.diagnostics
    );
}

#[test]
fn module_values_and_existential_results_have_dedicated_syntax() {
    let src = "packed : Module HashKey\nlet packed = pack CaseInsensitive as HashKey\nresult : exists K : HashKey. K.Key\nlet result = unpack packed as K in K.value\n";
    let tree = sexp(src);
    assert!(
        tree.contains("(PackExpr pack (ModulePath CaseInsensitive) as (NameType HashKey))"),
        "{tree}"
    );
    assert!(
        tree.contains("(ExistsType exists K : (NameType HashKey) . (NameType K . Key))"),
        "{tree}"
    );
    assert!(
        tree.contains("(UnpackExpr unpack (NameExpr packed) as K in"),
        "{tree}"
    );
}

#[test]
fn pack_and_unpack_lookahead_respects_shape_and_delimiter_nesting() {
    // An inner `pack ... as ...` must not turn an outer `pack` call into a PackExpr.
    assert_eq!(
        sexp("let read = pack (pack Child as AnswerSig)"),
        "(LetDecl let (VarPat read) = (Block (AppExpr (NameExpr pack) (ParenExpr ( \
         (PackExpr pack (ModulePath Child) as (NameType AnswerSig)) )))))"
    );
    // Ordinary calls to functions named `pack` stay AppExpr, even with capitalized or delimited args.
    assert_eq!(
        sexp("let a = pack expr"),
        "(LetDecl let (VarPat a) = (Block (AppExpr (NameExpr pack) (NameExpr expr))))"
    );
    assert_eq!(
        sexp("let a = pack Child"),
        "(LetDecl let (VarPat a) = (Block (AppExpr (NameExpr pack) (NameExpr Child))))"
    );
    assert_eq!(
        sexp("let a = pack Child (pack Other as Sig)"),
        "(LetDecl let (VarPat a) = (Block (AppExpr (NameExpr pack) (NameExpr Child) \
         (ParenExpr ( (PackExpr pack (ModulePath Other) as (NameType Sig)) )))))"
    );
    assert_eq!(
        sexp("let a = pack [pack Child as Sig]"),
        "(LetDecl let (VarPat a) = (Block (AppExpr (NameExpr pack) (ListExpr [ \
         (PackExpr pack (ModulePath Child) as (NameType Sig)) ]))))"
    );
    assert_eq!(
        sexp("let a = pack { m = pack Child as Sig }"),
        "(LetDecl let (VarPat a) = (Block (AppExpr (NameExpr pack) (RecordExpr { \
         (RecordField m = (Block (PackExpr pack (ModulePath Child) as (NameType Sig)))) }))))"
    );
    assert_eq!(
        sexp("let a = (pack x, pack Child as Sig)"),
        "(LetDecl let (VarPat a) = (Block (TupleExpr ( (AppExpr (NameExpr pack) \
         (NameExpr x)) , (PackExpr pack (ModulePath Child) as (NameType Sig)) ))))"
    );

    // Genuine module packs — simple and qualified module paths — still parse as PackExpr.
    assert_eq!(
        sexp("let a = pack Child as AnswerSig"),
        "(LetDecl let (VarPat a) = (Block (PackExpr pack (ModulePath Child) as \
         (NameType AnswerSig))))"
    );
    assert_eq!(
        sexp("let a = pack A.B as Sig"),
        "(LetDecl let (VarPat a) = (Block (PackExpr pack (ModulePath A . B) as (NameType Sig))))"
    );
    assert_eq!(
        sexp("let a = pack A.B.C as M.Sig"),
        "(LetDecl let (VarPat a) = (Block (PackExpr pack (ModulePath A . B . C) as \
         (NameType M . Sig))))"
    );

    // `unpack` lookahead stays at delimiter depth 0 and respects enclosing separators.
    assert_eq!(
        sexp("let a = unpack (pack Child as AnswerSig)"),
        "(LetDecl let (VarPat a) = (Block (AppExpr (NameExpr unpack) (ParenExpr ( \
         (PackExpr pack (ModulePath Child) as (NameType AnswerSig)) )))))"
    );
    assert_eq!(
        sexp("let a = unpack (pack Child as AnswerSig) as K in K.answer"),
        "(LetDecl let (VarPat a) = (Block (UnpackExpr unpack (ParenExpr ( \
         (PackExpr pack (ModulePath Child) as (NameType AnswerSig)) )) as K in \
         (Block (NameExpr K . answer)))))"
    );
    assert_eq!(
        sexp("let a = (unpack x, pack Child as AnswerSig)"),
        "(LetDecl let (VarPat a) = (Block (TupleExpr ( (AppExpr (NameExpr unpack) \
         (NameExpr x)) , (PackExpr pack (ModulePath Child) as (NameType AnswerSig)) ))))"
    );
    assert_eq!(
        sexp("let a = if ok then unpack x else pack Child as AnswerSig"),
        "(LetDecl let (VarPat a) = (Block (IfExpr if (NameExpr ok) then \
         (Block (AppExpr (NameExpr unpack) (NameExpr x))) else \
         (Block (PackExpr pack (ModulePath Child) as (NameType AnswerSig))))))"
    );

    // `let assert ... as "msg"` and infix `pack ... as ...` must not hijack `pack` / `unpack`.
    assert_eq!(
        sexp("let f unpack = let assert Some x = unpack as \"missing\""),
        "(LetDecl let (VarPat f) (Params (VarPat unpack)) = (Block (LetDecl let assert \
         (ConPat Some (VarPat x)) = (Block (NameExpr unpack)) as \"missing\")))"
    );
    assert_eq!(
        sexp("let f unpack = let assert Some x = unpack y as \"missing\""),
        "(LetDecl let (VarPat f) (Params (VarPat unpack)) = (Block (LetDecl let assert \
         (ConPat Some (VarPat x)) = (Block (AppExpr (NameExpr unpack) (NameExpr y))) as \"missing\")))"
    );
    assert_eq!(
        sexp("let f unpack = unpack <| pack M as S"),
        "(LetDecl let (VarPat f) (Params (VarPat unpack)) = (Block (BinExpr (NameExpr unpack) <| \
         (PackExpr pack (ModulePath M) as (NameType S)))))"
    );
    assert_eq!(
        sexp("let f unpack = unpack x == pack M as S"),
        "(LetDecl let (VarPat f) (Params (VarPat unpack)) = (Block (BinExpr \
         (AppExpr (NameExpr unpack) (NameExpr x)) == (PackExpr pack (ModulePath M) as (NameType S)))))"
    );
    assert_eq!(
        sexp("let f pack = let assert Some x = pack None as \"missing\""),
        "(LetDecl let (VarPat f) (Params (VarPat pack)) = (Block (LetDecl let assert \
         (ConPat Some (VarPat x)) = (Block (AppExpr (NameExpr pack) (NameExpr None))) as \"missing\")))"
    );
}

#[test]
fn module_contract_can_require_nominal_class_and_service_identities() {
    let src = "type module Runtime =\n  class Eq = Core.Eq\n  service Clock = Time.Clock\n";
    let tree = sexp(src);
    assert!(
        tree.contains("(ModuleNominalMember class Eq = (ModulePath Core . Eq))"),
        "{tree}"
    );
    assert!(
        tree.contains("(ModuleNominalMember service Clock = (ModulePath Time . Clock))"),
        "{tree}"
    );
}

#[test]
fn higher_order_module_signatures_and_dependent_refinements() {
    let source = "type module Factory = (K : KeyPolicy) -> SetApi with type Element = K.Key\ntype module Adapter = Factory -> Factory\n";
    assert!(errors(source).is_empty(), "{:?}", errors(source));
    let tree = sexp(source);
    assert!(tree.contains("ModuleSignatureArrow"), "{tree}");
    assert!(tree.contains("ModuleSignatureRefinement"), "{tree}");
}

#[test]
fn higher_order_module_expressions_and_result_annotations() {
    let source = "module App.Make(F : Factory)(K : KeyPolicy) : SetApi\nmodule Chosen : SetApi = App.Make(HashSet.Make)(Keys)\nmodule Alias = Chosen\nmodule Adapt = module (F : Factory) -> F\n";
    assert!(errors(source).is_empty(), "{:?}", errors(source));
}

#[test]
fn module_contract_can_require_nested_modules_and_parameterized_modules() {
    let source = "type module Library =\n  module Make : Factory\n  module Keys : KeyPolicy\n";
    assert!(errors(source).is_empty(), "{:?}", errors(source));
}

#[test]
fn foreign_inline_bindings_and_module_preambles_parse() {
    let single = "foreign cos from inline \"(d) => Math.cos(d)\"\n";
    assert_eq!(
        sexp(single),
        "(ForeignDecl foreign cos (ForeignSource from inline \"(d) => Math.cos(d)\"))"
    );

    let mode_and_meta = "foreign pure cos from inline \"\"\"\n  (d) => Math.cos(d)\n  \"\"\"\n  variadic\n";
    let tree = sexp(mode_and_meta);
    assert!(tree.contains("(ForeignDecl foreign pure cos (ForeignSource from inline"), "{tree}");
    assert!(tree.contains("(ForeignMeta (MetaItem variadic))"), "{tree}");

    let raw = "foreign f from inline r#\"(x) => \"hi\"\"#\n";
    assert!(errors(raw).is_empty(), "{:?}", errors(raw));

    let named_module = "foreign module from \"./m.js\" \"m\"\n";
    assert!(errors(named_module).is_empty(), "{:?}", errors(named_module));

    let preamble = "foreign module inline \"\"\"\n  const k = 1;\n  \"\"\"\n";
    let tree = sexp(preamble);
    assert!(tree.starts_with("(ForeignPreamble foreign module inline "), "{tree}");

    assert!(!errors("foreign module global \"x\"\n").is_empty());
    assert!(!errors("foreign f from inline 123\n").is_empty());
    assert!(!errors("foreign f from inline \"a\\{x}\"\n").is_empty());
    assert!(!errors("foreign module inline \"a\\{x}\"\n").is_empty());
}

#[test]
fn foreign_metadata_ends_before_a_bare_not() {
    // `not` starts an argument but is no atom: the metadata ends before it,
    // and the word after is reported, where the parser used to spin
    let source = "foreign pure f from \"./f.mjs\" \"f\"\n  x not\n";
    let found = errors(source);
    assert!(!found.is_empty(), "{found:?}");
}

#[test]
fn foreign_metadata_reads_mut_as_a_word() {
    // `mut` starts a `mut { }` block elsewhere; in metadata it is a word
    let source = "foreign pure f from \"./geom\" \"f\"\n  pointer mut 0\n  pointer 1\n";
    let tree = sexp(source);
    assert!(
        tree.contains("(MetaItem pointer (NameExpr mut) (Literal 0))"),
        "{tree}"
    );
    assert!(tree.contains("(MetaItem pointer (Literal 1))"), "{tree}");
}
