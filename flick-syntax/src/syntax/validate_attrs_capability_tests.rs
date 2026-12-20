use crate::diagnostics::{Code, codes};
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::parse;

/// The S014 messages and all other diagnostic codes of `src`.
fn reported(src: &str) -> (Vec<String>, Vec<Code>) {
    let mut s014 = Vec::new();
    let mut other = Vec::new();
    for d in parse(src, FileId::default()).diagnostics {
        if d.code == codes::S014 {
            s014.push(d.message);
        } else {
            other.push(d.code);
        }
    }
    (s014, other)
}

const DIGEST: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

#[test]
fn claims_and_their_review_stand_before_a_type_without_a_visible_body() {
    let src = format!(
        "\
@capability DeepImmutable
type Bytes

@reviewed \"pkg@1.2.0 sha256:{DIGEST}\"
@capability Share when Share a
@capability Send when Send a
type Cell a

@capability Send when Send k, Send v
@stores
type Table k v

@capability Share when DeepImmutable a
type Chunk a = Chunk (List a)
  @native when js || go || vm
"
    );
    assert_eq!(reported(&src), (Vec::new(), Vec::new()));
}

#[test]
fn a_claim_is_rejected_where_typing_sees_the_body_or_no_type_follows() {
    for (src, message) in [
        (
            "@capability Send\ntype T = T Int\n",
            "`@capability` belongs before a type without constructors or a body, or a native type",
        ),
        (
            "@capability Send\ntype alias A = Int\n",
            "`@capability` belongs before a type without constructors or a body, or a native type",
        ),
        (
            "@capability Send\nlet x = 1\n",
            "`@capability` belongs before a type declaration",
        ),
        (
            "@reviewed \"pkg@1.2.0 sha256:0123\"\ntype T\n",
            "`@reviewed` takes the package and fingerprint the contracts were checked against: `@reviewed \"pkg@1.2.0 sha256:<64 hex digits>\"`",
        ),
        (
            "@capability Send when Send a,\ntype T a\n",
            "a `when` list does not end with a comma",
        ),
    ] {
        assert_eq!(
            reported(src),
            (vec![message.to_owned()], Vec::new()),
            "{src}"
        );
    }
    let reviewed_before_a_value = format!("@reviewed \"pkg@1.2.0 sha256:{DIGEST}\"\nlet x = 1\n");
    assert_eq!(
        reported(&reviewed_before_a_value).0,
        ["`@reviewed` belongs before a type declaration"]
    );
}

#[test]
fn a_comma_in_an_attribute_that_takes_no_list_is_still_an_error() {
    for (src, message) in [
        ("@stores,\ntype T\n", "`@stores` takes no argument"),
        ("@cell,\ntype T\n", "`@cell` takes no argument"),
        ("@lang json,\ntype Json\n", "`@lang` names one lang item"),
        (
            "@label atom, view\ntype T\n",
            "`@label` names one kind, as `@label atom`",
        ),
        (
            "@sync reader,\nservice S where\n  get : Unit -> Int\n",
            "`@sync` takes `reader` or nothing",
        ),
        (
            "@derive std,\nclass C a where\n  c : a -> a\n",
            "`@derive` names at most the package of its plugin: `@derive std`",
        ),
        (
            "@export \"f\",\nlet f x = x\n",
            "`@export` takes one host export name string, as `@export \"add\"`",
        ),
    ] {
        assert_eq!(reported(src).0, [message], "{src}");
    }
}

/// The text of the first node of `kind` in `src`.
fn text_of<'a>(src: &'a str, tree: &Node, kind: K) -> &'a str {
    fn find(node: &Node, kind: K) -> Option<&Node> {
        if node.kind == kind {
            return Some(node);
        }
        node.nodes().find_map(|n| find(n, kind))
    }
    let node = find(tree, kind).unwrap_or_else(|| panic!("{kind:?} in {src}"));
    let (start, end) = node.range();
    &src[start as usize..end as usize]
}

#[test]
fn a_constructor_variant_attribute_still_stops_at_its_constructor() {
    let src = "type T = | @x A | B\n";
    let parsed = parse(src, FileId::default());
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    assert_eq!(text_of(src, &parsed.tree, K::Attribute), "@x");
    assert_eq!(text_of(src, &parsed.tree, K::Variant), "@x A");
}

#[test]
fn a_declaration_attribute_takes_capitalized_words_and_commas() {
    let src = "@capability Send when Send k, Send v\ntype Table k v\n";
    let parsed = parse(src, FileId::default());
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    assert_eq!(
        text_of(src, &parsed.tree, K::Attribute),
        "@capability Send when Send k, Send v"
    );
}
