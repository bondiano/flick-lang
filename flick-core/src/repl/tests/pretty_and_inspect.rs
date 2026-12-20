use super::{accept, shown};
use crate::diagnostics::codes;
use crate::repl::Session;
use crate::types::show_signature;

fn strip_ansi(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\x1b' && chars.peek() == Some(&'[') {
            chars.next();
            for c in chars.by_ref() {
                if c.is_ascii_alphabetic() {
                    break;
                }
            }
        } else {
            out.push(ch);
        }
    }
    out
}

#[test]
fn pretty_printer_formats_core_values_truncation_and_cycles() {
    use crate::repl::{PrintOptions, PrintableValue, format_printable, format_value};
    use crate::types::Type;

    let plain80 = PrintOptions::plain();

    // Basic list, record, nested constructors, function, escaped string, opaque, cycle.
    let list_val = PrintableValue::List {
        items: vec![
            PrintableValue::Number("1".into()),
            PrintableValue::Number("2".into()),
            PrintableValue::Number("3".into()),
        ],
        truncated: 0,
    };
    let list_ty = Type::app(Type::con("Prelude", "List"), Type::con("Prelude", "Int"));
    assert_eq!(
        format_value(&list_val, Some(&list_ty), &plain80),
        "[1, 2, 3] : List Int"
    );

    let rec_val = PrintableValue::Record {
        fields: vec![
            ("name".into(), PrintableValue::String("a".into())),
            ("age".into(), PrintableValue::Number("3".into())),
        ],
        truncated: 0,
    };
    assert_eq!(
        format_printable(&rec_val, &plain80),
        "{ name = \"a\", age = 3 }"
    );

    let nested_ctor = PrintableValue::Constructor {
        name: "Some".into(),
        fields: vec![PrintableValue::Constructor {
            name: "Ok".into(),
            fields: vec![PrintableValue::Number("1".into())],
        }],
    };
    assert_eq!(format_printable(&nested_ctor, &plain80), "Some (Ok 1)");

    let fn_ty = Type::pure_fun(Type::Var("a".into()), Type::Var("b".into()));
    assert_eq!(
        format_value(&PrintableValue::Function, Some(&fn_ty), &plain80),
        "<function> : a -> b"
    );

    let escaped = PrintableValue::String("a\nb\t\"c\\d".into());
    assert_eq!(
        format_printable(&escaped, &plain80),
        "\"a\\nb\\t\\\"c\\\\d\""
    );
    assert_eq!(
        format_printable(&PrintableValue::String("\0x\x005\x07".into()), &plain80),
        "\"\\0x\\u{0}5\\u{7}\""
    );

    assert_eq!(
        format_printable(&PrintableValue::Opaque("OrderedMap".into()), &plain80),
        "<OrderedMap>"
    );

    let cyclic_ref = PrintableValue::Ref(Box::new(PrintableValue::Constructor {
        name: "Some".into(),
        fields: vec![PrintableValue::Cycle],
    }));
    assert_eq!(
        format_printable(&cyclic_ref, &plain80),
        "ref (Some <cycle>)"
    );

    // Truncated 10,000-element list preview.
    let truncated_list = PrintableValue::List {
        items: (0..5)
            .map(|n| PrintableValue::Number(n.to_string()))
            .collect(),
        truncated: 9995,
    };
    assert_eq!(
        format_printable(&truncated_list, &plain80),
        "[0, 1, 2, 3, 4, … (9995 more)]"
    );
}

#[test]
fn pretty_printer_wraps_at_widths_40_and_120_and_handles_ansi() {
    use crate::repl::{PrintOptions, PrintableValue, format_value};
    use crate::types::{Elem, Row, Type};

    let plain40 = PrintOptions::plain().with_width(40);
    let plain120 = PrintOptions::plain().with_width(120);
    let colored40 = plain40.with_color(true);
    let colored120 = plain120.with_color(true);

    // Width 40 vs 120: long record breaks cleanly at 40 and stays flat at 120.
    let wide_record = PrintableValue::Record {
        fields: vec![
            (
                "username".into(),
                PrintableValue::String("ada_lovelace".into()),
            ),
            (
                "role".into(),
                PrintableValue::Constructor {
                    name: "Admin".into(),
                    fields: vec![PrintableValue::Number("7".into())],
                },
            ),
            ("active".into(), PrintableValue::Bool(true)),
        ],
        truncated: 0,
    };
    let wide_record_ty = Type::Record(Row {
        entries: vec![
            (Elem::Named("active".into()), Type::con("Prelude", "Bool")),
            (Elem::Named("role".into()), Type::con("App", "Role")),
            (
                Elem::Named("username".into()),
                Type::con("Prelude", "String"),
            ),
        ],
        ..Row::default()
    });
    let at_120 = format_value(&wide_record, Some(&wide_record_ty), &plain120);
    assert_eq!(
        at_120,
        "{ username = \"ada_lovelace\", role = Admin 7, active = true } : { active : Bool; role : Role; username : String }"
    );
    let at_40 = format_value(&wide_record, Some(&wide_record_ty), &plain40);
    assert_eq!(
        at_40,
        "{\n  username = \"ada_lovelace\",\n  role = Admin 7,\n  active = true\n}\n  : { active : Bool; role : Role; username : String }"
    );

    // Long type wraps cleanly under a short value at width 40.
    let wrapped_ty = format_value(
        &PrintableValue::Number("42".into()),
        Some(&wide_record_ty),
        &plain40,
    );
    assert_eq!(
        wrapped_ty,
        "42\n  : { active : Bool; role : Role; username : String }"
    );

    // Non-TTY has zero ANSI escapes; TTY emits ANSI escapes with identical layout.
    assert!(!at_40.contains('\x1b'));
    assert!(!at_120.contains('\x1b'));
    let color_40 = format_value(&wide_record, Some(&wide_record_ty), &colored40);
    let color_120 = format_value(&wide_record, Some(&wide_record_ty), &colored120);
    assert!(color_40.contains("\x1b["));
    assert!(color_120.contains("\x1b["));
    assert_eq!(strip_ansi(&color_40), at_40);
    assert_eq!(strip_ansi(&color_120), at_120);
}

#[test]
fn explicit_show_takes_precedence_while_deriving_show_uses_structural_printer() {
    let mut session = Session::with_target("vm");

    // Handwritten `instance Show` produces `show_fn`.
    accept(&mut session, "type Secret = Secret String");
    accept(
        &mut session,
        "instance Show Secret =\n  let show _ = \"<redacted>\"",
    );
    let secret = accept(&mut session, "Secret \"hunter2\"");
    assert_eq!(secret.show_fn.as_deref(), Some("__repl_show_fn"));

    // Parameterized handwritten `Show` resolves when inner type satisfies `Show`,
    // and falls back cleanly to structural printing when it does not.
    accept(&mut session, "type Box a = Box a");
    accept(
        &mut session,
        "instance Show a => Show (Box a) =\n  let show (Box x) = \"Box<\" ++ show x ++ \">\"",
    );
    let box_int = accept(&mut session, "Box 42");
    assert_eq!(box_int.show_fn.as_deref(), Some("__repl_show_fn"));
    accept(&mut session, "import Std.Base exposing (identity)");
    let box_fn = accept(&mut session, "Box identity");
    assert!(box_fn.show_fn.is_none());

    // `deriving Show` stays structural (`show_fn` is `None`).
    accept(&mut session, "type Point = Point Int Int\n  deriving Show");
    let point = accept(&mut session, "Point 3 4");
    assert!(point.show_fn.is_none());

    // Built-in structural types (`List`, `Option`, `Int`) stay structural.
    let list = accept(&mut session, "[1, 2, 3]");
    assert!(list.show_fn.is_none());
    let opt = accept(&mut session, "Some (Ok 1)");
    assert!(opt.show_fn.is_none());

    // Polymorphic opaque std value (`OrderedMap.empty : OrderedMap k v`) leaves
    // `Show` constrained, so `__repl_show_fn` is skipped and TypePrintContext
    // recognizes it as opaque; a concrete `OrderedMap Int String` uses explicit `Show`.
    accept(&mut session, "import OrderedMap");
    let om = accept(&mut session, "OrderedMap.empty");
    assert!(om.show_fn.is_none());
    let ctx = om.type_print_context();
    assert_eq!(
        ctx.opaque_type_name(om.value_type.as_ref().expect("OrderedMap type")),
        Some("OrderedMap".to_owned())
    );
    let om_concrete = accept(&mut session, "OrderedMap.insert 1 \"a\" OrderedMap.empty");
    assert_eq!(om_concrete.show_fn.as_deref(), Some("__repl_show_fn"));
}

#[test]
fn type_of_expr_checks_polymorphic_constrained_effectful_sections_and_never_mutates() {
    let mut session = Session::with_target("vm");
    accept(&mut session, "import Platform");
    accept(&mut session, "import List");
    accept(&mut session, "let answer = 42");
    let before_phrases = session.phrases().len();

    // Polymorphic stdlib function.
    let map_ty = session
        .type_of_expr("List.map")
        .unwrap_or_else(|d| panic!("List.map failed: {}", shown(&d)));
    assert_eq!(
        show_signature(&map_ty),
        "(a ->{b; c} d)^e -> List a ->{b; c} List d"
    );

    // Class-constrained functions (`Eq` and `Show`).
    let eq_ty = session
        .type_of_expr("(eq _1 _1)")
        .unwrap_or_else(|d| panic!("eq section failed: {}", shown(&d)));
    assert_eq!(show_signature(&eq_ty), "Eq a => a -> Bool");

    let show_ty = session
        .type_of_expr("fun x -> \"<\" ++ show x")
        .unwrap_or_else(|d| panic!("show lambda failed: {}", shown(&d)));
    assert_eq!(show_signature(&show_ty), "Show a => a -> String");

    // Effectful function and direct effectful call (never evaluated or added to session).
    let stdout_fn = session
        .type_of_expr("Platform.stdout_line")
        .unwrap_or_else(|d| panic!("stdout_line failed: {}", shown(&d)));
    assert!(
        show_signature(&stdout_fn).contains("Console"),
        "expected Console effect in {}",
        show_signature(&stdout_fn)
    );
    let stdout_call = session
        .type_of_expr("Platform.stdout_line \"hi\"")
        .unwrap_or_else(|d| panic!("stdout_line call failed: {}", shown(&d)));
    assert!(
        show_signature(&stdout_call).contains("Eff")
            && show_signature(&stdout_call).contains("Console"),
        "expected Eff with Console, got {}",
        show_signature(&stdout_call)
    );

    // Operator sections and constructors.
    let add_ty = session
        .type_of_expr("(+)")
        .unwrap_or_else(|d| panic!("(+) failed: {}", shown(&d)));
    assert_eq!(show_signature(&add_ty), "Int -> Int -> Int");

    let right_add_ty = session
        .type_of_expr("(+ 1)")
        .unwrap_or_else(|d| panic!("(+ 1) failed: {}", shown(&d)));
    assert_eq!(show_signature(&right_add_ty), "Int -> Int");

    let left_add_ty = session
        .type_of_expr("(1 +)")
        .unwrap_or_else(|d| panic!("(1 +) failed: {}", shown(&d)));
    assert_eq!(show_signature(&left_add_ty), "Int -> Int");

    let ctor_ty = session
        .type_of_expr("Some")
        .unwrap_or_else(|d| panic!("Some failed: {}", shown(&d)));
    assert_eq!(show_signature(&ctor_ty), "a^b -> (Option a)^b");

    // Unknown name offers "did you mean" from session bindings.
    let err = session
        .type_of_expr("answr")
        .expect_err("expected unknown name error");
    assert!(
        err.iter()
            .any(|d| d.code == codes::T001 && d.fixes.iter().any(|f| f.message.contains("answer"))),
        "expected T001 with suggestion `answer`, got {err:?}"
    );

    // `:t` never adds a phrase or mutates `it`.
    assert_eq!(session.phrases().len(), before_phrases);
    assert!(session.value("it").is_none());
}

#[test]
fn kind_of_type_infers_higher_kinds_rows_and_regions() {
    let mut session = Session::with_target("vm");
    accept(&mut session, "import Host");

    assert_eq!(
        session.kind_of_type("Option").expect("Option").to_string(),
        "Type -> Type"
    );
    assert_eq!(
        session
            .kind_of_type("Option Int")
            .expect("Option Int")
            .to_string(),
        "Type"
    );
    assert_eq!(
        session.kind_of_type("Result").expect("Result").to_string(),
        "Type -> Type -> Type"
    );
    assert_eq!(
        session
            .kind_of_type("Functor")
            .expect("Functor")
            .to_string(),
        "(Type -> Type) -> Constraint"
    );
    assert_eq!(
        session.kind_of_type("Eff").expect("Eff").to_string(),
        "ServiceRow -> ErrorRow -> Type -> Type"
    );
    assert_eq!(
        session
            .kind_of_type("{Host.Console}")
            .expect("service row")
            .to_string(),
        "ServiceRow"
    );

    // User-defined region-parameterized and capture-row-parameterized types.
    accept(&mut session, "type Handle (s : Region) = Handle Int");
    assert_eq!(
        session.kind_of_type("Handle").expect("Handle").to_string(),
        "Region -> Type"
    );
    accept(
        &mut session,
        "type CaptureBox (c : CaptureRow) a = CaptureBox a",
    );
    assert_eq!(
        session
            .kind_of_type("CaptureBox")
            .expect("CaptureBox")
            .to_string(),
        "CaptureRow -> Type -> Type"
    );

    // Unknown type name suggests close match including session types.
    let err = session
        .kind_of_type("Handel")
        .expect_err("expected unknown type error");
    assert!(
        err.iter()
            .any(|d| d.code == codes::T001 && d.fixes.iter().any(|f| f.message.contains("Handle"))),
        "expected T001 suggesting `Handle`, got {err:?}"
    );
}

#[test]
fn info_browse_and_doc_cover_instances_shadowing_modules_markdown_and_suggestions() {
    use crate::repl::{PrintOptions, render_doc_markdown};

    let mut session = Session::with_target("vm");

    // `:i Show` lists class definition, methods, and instances.
    let show_info = session.info_of("Show").expect(":i Show");
    assert!(show_info.contains("class Show a"), "{show_info}");
    assert!(show_info.contains("show :"), "{show_info}");
    assert!(show_info.contains("instance Show Int"), "{show_info}");

    // Shadowing across 5 phrases: phrase 5 shadows phrase 1 and reports `<repl:5>`.
    accept(&mut session, "let x = 1"); // phrase 1
    accept(&mut session, "let y = 2"); // phrase 2
    accept(&mut session, "let z = 3"); // phrase 3
    accept(&mut session, "let w = 4"); // phrase 4
    accept(&mut session, "let x = \"five\""); // phrase 5
    let x_info = session.info_of("x").expect(":i x");
    assert!(x_info.contains("x : String"), "{x_info}");
    assert!(x_info.contains("<repl:5>"), "{x_info}");
    assert!(
        x_info.contains("shadows") && x_info.contains("<repl:1>"),
        "{x_info}"
    );

    // Effect and effect operation inspection.
    accept(&mut session, "effect Ask =\n  ask : Unit ->{} Int"); // phrase 6
    let ask_op_info = session.info_of("Ask.ask").expect(":i Ask.ask");
    assert!(ask_op_info.contains("Ask.ask :"), "{ask_op_info}");
    assert!(
        ask_op_info.contains("operation of effect `Ask`"),
        "{ask_op_info}"
    );
    assert!(ask_op_info.contains("<repl:6>"), "{ask_op_info}");

    // `:browse List` groups exports with signatures; `:browse` marks session items.
    let list_browse = session.browse_module("List").expect(":browse List");
    assert!(list_browse.contains("module List"), "{list_browse}");
    assert!(list_browse.contains("Values:"), "{list_browse}");
    assert!(
        list_browse.contains(
            "map : forall r e c (linear a) (linear b). (a ->{r; e} b)^c -> List a ->{r; e} List b"
        ),
        "{list_browse}"
    );
    let repl_browse = session.browse_module("").expect(":browse");
    assert!(repl_browse.contains("x : String"), "{repl_browse}");
    assert!(repl_browse.contains("[session <repl:5>]"), "{repl_browse}");

    // `:doc List.map` renders doc comment (when built-in sources are not stripped);
    // documented and undocumented session bindings render unconditionally.
    let plain40 = PrintOptions::plain().with_width(40);
    let map_doc = session.doc_of("List.map", &plain40).expect(":doc List.map");
    assert!(map_doc.contains("List.map :"), "{map_doc}");
    #[cfg(feature = "native-project")]
    assert!(map_doc.contains("Applies `f` to each element"), "{map_doc}");
    assert!(!map_doc.contains('\x1b'));

    accept(
        &mut session,
        "/// Adds one to an integer.\nlet inc_doc = (+ 1)",
    );
    let inc_doc = session.doc_of("inc_doc", &plain40).expect(":doc inc_doc");
    assert!(inc_doc.contains("inc_doc : Int -> Int"), "{inc_doc}");
    assert!(inc_doc.contains("Adds one to an integer."), "{inc_doc}");
    assert!(!inc_doc.contains('\x1b'));

    let undoc = session.doc_of("x", &plain40).expect(":doc x");
    assert!(undoc.contains("x : String"), "{undoc}");
    assert!(undoc.contains("no documentation comment"), "{undoc}");

    // Markdown renderer handles headings, inline code, fenced Flick code blocks, width, and ANSI.
    let md = "# Title\n\nUses `List.map` with **bold** text across a long line that wraps cleanly.\n\n```flick\nlet n = Some 1\n```";
    let plain_md = render_doc_markdown(md, &plain40);
    assert!(!plain_md.contains('\x1b'));
    assert!(plain_md.contains("Title\n====="), "{plain_md}");
    assert!(plain_md.contains("`List.map`"), "{plain_md}");
    assert!(plain_md.contains("  let n = Some 1"), "{plain_md}");
    for line in plain_md.lines() {
        assert!(
            line.chars().count() <= 40,
            "line exceeded width 40: {line:?}"
        );
    }
    let colored_md = render_doc_markdown(md, &plain40.with_color(true));
    assert!(colored_md.contains("\x1b["));

    // Unknown symbol and unknown module produce T001 with "did you mean" including session names.
    accept(&mut session, "let my_counter = 10");
    let sym_err = session
        .info_of("my_countr")
        .expect_err("expected unknown symbol");
    assert!(
        sym_err
            .iter()
            .any(|d| d.code == codes::T001
                && d.fixes.iter().any(|f| f.message.contains("my_counter"))),
        "expected suggestion `my_counter`, got {sym_err:?}"
    );
    let mod_err = session
        .browse_module("Lsit")
        .expect_err("expected unknown module");
    assert!(
        mod_err
            .iter()
            .any(|d| d.code == codes::T001 && d.fixes.iter().any(|f| f.message.contains("List"))),
        "expected suggestion `List`, got {mod_err:?}"
    );
}

#[test]
fn is_service_distinguishes_services_from_effects() {
    let mut session = Session::with_target("vm");
    accept(&mut session, "service Clock =\n  now : Unit ->{} Int");
    accept(&mut session, "effect Ask =\n  ask : Unit ->{} Int");

    assert!(session.is_service("Clock"));
    assert!(session.is_service("Repl.P1.Clock"));
    assert!(!session.is_service("Ask"));
    assert!(!session.is_service("Repl.P2.Ask"));
    assert!(!session.is_service("Unknown"));
}

#[path = "pretty_and_inspect_type_let.rs"]
mod type_let;
