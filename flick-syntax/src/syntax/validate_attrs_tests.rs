use super::K;
use crate::diagnostics::codes;
use crate::source::FileId;
use crate::syntax::parse;

fn messages(src: &str) -> Vec<String> {
    parse(src, FileId::default())
        .diagnostics
        .into_iter()
        .filter(|d| d.code == codes::S014)
        .map(|d| d.message)
        .collect()
}

#[test]
fn inline_takes_one_mode_before_a_top_level_declaration() {
    let inline = |src: &str| -> Vec<(u32, u32)> {
        parse(src, FileId::default())
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::S032)
            .filter_map(|d| d.span.map(|s| (s.start, s.end)))
            .collect()
    };
    for ok in [
        "@inline\nf : Int -> Int\nlet f x = x\n",
        "@inline always\n@export \"f\"\nlet f x = x\n",
        "f : Int -> Int\n@inline never\nlet f x = x\n",
        "rec {\n  @inline\n  let f x = x\n}\n",
        // the checker rejects these targets with the other declarations
        "@inline\ntype T = A\n",
        "type T = @inline A | B\n",
        "type R = R {\n  @inline\n  x : Int\n}\n",
        "@inline.hot sometimes\nlet f x = x\n",
    ] {
        assert_eq!(inline(ok), [], "{ok}");
    }
    for (bad, span) in [
        ("@inline sometimes\nlet f x = x\n", (0, 17)),
        ("@inline always never\nlet f x = x\n", (0, 20)),
        ("@inline 2\nlet f x = x\n", (0, 9)),
        ("@inline\nmodule App.M exposing (..)\n", (0, 7)),
        (
            "module App.M exposing (..)\n@inline\nmodule Inner exposing (f) =\n  let f x = x\n",
            (27, 34),
        ),
        (
            "module App.M exposing (..)\n@inline\nimport List\n",
            (27, 34),
        ),
        (
            "instance Show Int =\n  @inline\n  let show _ = \"\"\n",
            (22, 29),
        ),
        ("let f x = x\n@inline\n", (12, 19)),
    ] {
        assert_eq!(inline(bad), [span], "{bad}");
    }
}

#[test]
fn specialize_takes_one_mode_before_a_signature_or_foreign_entry() {
    use crate::syntax::attr::{SpecializeMode, specialize_mode};

    for (src, mode) in [
        (
            "@specialize pure\n@inline\nf : Int -> Int\nlet f x = x\n",
            Some(SpecializeMode::Pure),
        ),
        (
            "@specialize sync\nf : Int -> Int\nforeign pure f from \"./m\" \"f\"\n",
            Some(SpecializeMode::Sync),
        ),
        ("@specialize.plugin pure\nlet f x = x\n", None),
    ] {
        let parsed = parse(src, FileId::default());
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let attr = parsed.tree.nodes().next().expect("attribute");
        assert_eq!(specialize_mode(attr, src), mode);
    }
    let group = "foreign from \"./m\" {\n  @specialize pure\n  pure f : Int -> Int \"f\"\n}\n";
    let parsed = parse(group, FileId::default());
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
}

#[test]
fn specialize_rejects_bad_modes_and_placements_at_the_attribute() {
    for attr in [
        "@specialize",
        "@specialize fast",
        "@specialize \"pure\"",
        "@specialize pure sync",
        "@specialize(pure)",
        "@specialize pure = sync",
    ] {
        let src = format!("{attr}\nf : Int -> Int\nlet f x = x\n");
        let parsed = parse(&src, FileId::default());
        assert_eq!(
            parsed.diagnostics.len(),
            1,
            "{src}: {:?}",
            parsed.diagnostics
        );
        let d = &parsed.diagnostics[0];
        assert_eq!(d.code, codes::S014, "{src}");
        let span = d.span.expect("attribute");
        assert_eq!(&src[span.start as usize..span.end as usize], attr);
        assert!(parsed.tree.nodes().any(|n| n.kind == K::LetDecl));
    }
    for src in [
        "@specialize pure\nlet f x = x\n",
        "@specialize sync\ntype T = T\n",
        "type T = @specialize pure A | B\n",
        "instance Show Int =\n  @specialize pure\n  let show _ = \"\"\n",
    ] {
        assert_eq!(
            messages(src),
            ["`@specialize` belongs before a top-level value signature"],
            "{src}"
        );
    }
    assert_eq!(
        messages("rec {\n  @specialize pure\n  f : Int -> Int\n  let f x = x\n}\n"),
        ["declare the `@specialize` variant outside the `rec` group"]
    );
}

#[test]
fn optimize_accepts_one_mode_and_recovers_on_the_next_line() {
    for attr in [
        "@optimize(speed)",
        "@optimize ( size )",
        "@optimize(none)",
        "@optimize speed",
        "@optimize size",
        "@optimize none",
        "@optimize.plugin other",
    ] {
        let src = format!("{attr}\nlet f x = x\n");
        let parsed = parse(&src, FileId::default());
        assert!(
            parsed.diagnostics.is_empty(),
            "{src}: {:?}",
            parsed.diagnostics
        );
    }
    for attr in [
        "@optimize",
        "@optimize()",
        "@optimize(fast)",
        "@optimize(\"size\")",
        "@optimize(size = 5)",
        "@optimize(size(x, y, z))",
        "@optimize(speed, speed)",
        "@optimize(speed, size)",
        "@optimize(speed) size",
        "@optimize(size",
        "@optimize speed none",
    ] {
        let src = format!("{attr}\nlet f x = x\n");
        let parsed = parse(&src, FileId::default());
        assert_eq!(
            parsed.diagnostics.len(),
            1,
            "{src}: {:?}",
            parsed.diagnostics
        );
        let d = &parsed.diagnostics[0];
        assert_eq!(d.code, codes::S034, "{src}");
        let span = d.span.expect("attribute");
        assert_eq!(&src[span.start as usize..span.end as usize], attr);
        assert!(parsed.tree.nodes().any(|n| n.kind == K::LetDecl));
    }
}

#[test]
fn stores_is_accepted_on_opaque_and_native_types() {
    let src = "\
@stores
type Foreign a

@stores
type Codec a = Codec (a -> String)
  @native when js || go

@stores
@ts \"Codec<{0}>\"
type MultiAttr a = MultiAttr (a -> String)
  @native when js || go
";
    assert_eq!(messages(src), Vec::<String>::new());
}

#[test]
fn stores_is_rejected_on_ordinary_adts_aliases_and_non_types() {
    assert_eq!(
        messages("@stores\ntype T = T Int\n"),
        ["`@stores` belongs before a type without constructors or a body, or a native type"]
    );
    assert_eq!(
        messages("@stores\ntype alias A = Int\n"),
        ["`@stores` belongs before a type without constructors or a body, or a native type"]
    );
    assert_eq!(
        messages("@stores\nopaque type O = O Int\n"),
        ["`@stores` belongs before a type without constructors or a body, or a native type"]
    );
    assert_eq!(
        messages("@stores\nlet x = 1\n"),
        ["`@stores` belongs before a type declaration"]
    );
    assert_eq!(
        messages("@stores 1\ntype T\n"),
        ["`@stores` takes no argument"]
    );
}
