//! Validation for core compiler attributes (`@lang`, `@derive`, `@maker`,
//! `@cell`, `@label`, `@owner`, `@sync`, `@stores`, `@capability`,
//! `@reviewed`, `@implicit`, `@when`, `@export`, `@inline`, `@optimize` and `@no_alloc`).
//! Backend-declared type-form attributes (such as `@ts` or `@go`) and unknown
//! attribute errors are validated by the checker against the active backend's
//! descriptor.

use super::attr::{attr_parts, inline_hint, no_alloc, optimize_mode};
use super::capability_attr;
use super::cst::Node;
use super::export_attr;
use super::heads::{CHECKED_BY, INVARIANT_OF};
use super::kind::SyntaxKind as K;
use super::when;
use crate::diagnostics::{Diagnostic, codes};
use crate::source::{FileId, Span};
use crate::syntax::lang::Lang;

/// Placement context of an attribute being validated.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Placement {
    TopLevel {
        before_module_header: bool,
        duplicate_when: bool,
    },
    Nested,
    Variant,
    RecordField,
}

/// `@lang item`, with an item the compiler knows, `@derive` before a
/// class, maybe naming the package whose plugin derives it, or `@maker`
/// before a value that makes an atom, an action or a view; `@cell`
/// marks a type whose values hold one value each, `@label kind` one
/// whose top-level values carry their names where the program runs,
/// `@owner` a service whose handler owns what is made under it, `@sync`
/// one whose operations run at once, `@ts` gives a type its TypeScript
/// form, `@stores` marks a foreign or native type whose values store functions
/// (data with hidden storage), `@implicit` a conversion instance,
/// `@when` a module condition, `@export "name"` a host-named
/// top-level function export, and `@inline` and `@optimize` hints for top-level functions.
#[allow(clippy::too_many_lines)]
pub(super) fn check(
    src: &str,
    file: FileId,
    allow_trailing_attribute: bool,
    placement: Placement,
    node: &Node,
    before: Option<&Node>,
    errors: &mut Vec<Diagnostic>,
) {
    let (top_level, before_module_header, duplicate_when) = match placement {
        Placement::TopLevel {
            before_module_header,
            duplicate_when,
        } => (true, before_module_header, duplicate_when),
        Placement::Nested | Placement::Variant | Placement::RecordField => (false, false, false),
    };
    let Some(parts) = attr_parts(node, src) else {
        return;
    };
    if parts.namespaced {
        return;
    }
    let next = before.map(|n| n.kind);
    let function_attribute = match parts.name {
        "inline" => inline_hint(node, src).map(|hint| (codes::S032, hint.err())),
        "no_alloc" => no_alloc(node, src).map(|condition| (codes::S033, condition.err())),
        "optimize" => optimize_mode(node, src).map(|mode| (codes::S034, mode.err())),
        _ => None,
    };
    if let Some((code, malformed)) = function_attribute {
        // the checker rejects a field, a constructor or a declaration that is no function
        let placed = matches!(placement, Placement::Variant | Placement::RecordField)
            || (top_level
                && next.map_or(allow_trailing_attribute, |kind| {
                    !matches!(
                        kind,
                        K::ModuleHeader | K::ImportDecl | K::InlineModuleDecl | K::ModuleApplyDecl
                    )
                }));
        let message = match malformed {
            Some(why) => why.to_owned(),
            None if placed => return,
            None => format!("`@{}` belongs before a top-level function", parts.name),
        };
        let (start, end) = node.range();
        errors.push(Diagnostic::error(
            code,
            message,
            Span::new(file, start, end),
        ));
        return;
    }
    let args: Vec<(K, &str)> = node
        .child_tokens()
        .filter(|t| t.start >= parts.name_end)
        .map(|t| (t.kind, t.text(src)))
        .collect();
    let message = match (parts.name, args.as_slice()) {
        ("export", _) => match export_attr::read_raw(node, src) {
            Some(Err(why)) => why.to_owned(),
            _ if !top_level => "`@export` belongs before a top-level function".to_owned(),
            _ if matches!(next, Some(K::Signature | K::LetDecl))
                || (next.is_none() && allow_trailing_attribute) =>
            {
                return;
            }
            _ => "`@export` belongs before a top-level function".to_owned(),
        },
        ("when", _) => {
            if duplicate_when && before_module_header {
                "a module may have at most one `@when` attribute: combine conditions with `&&`"
                    .to_owned()
            } else {
                match when::read(node, src) {
                    Some(Err(why)) => why,
                    _ if before_module_header || (next.is_none() && allow_trailing_attribute) => {
                        return;
                    }
                    _ => "`@when` belongs before the module header".to_owned(),
                }
            }
        }
        ("native", _) => {
            "`@native` belongs indented after the body of a top-level `let` definition".to_owned()
        }
        ("derive", [] | [(K::Ident, _)]) => {
            if matches!(placement, Placement::RecordField | Placement::Variant) {
                "`@derive` belongs before a class declaration".to_owned()
            } else {
                return;
            }
        }
        ("derive", _) => {
            "`@derive` names at most the package of its plugin: `@derive std`".to_owned()
        }
        ("maker", []) => {
            if matches!(placement, Placement::RecordField | Placement::Variant) {
                "`@maker` belongs before a declaration".to_owned()
            } else {
                return;
            }
        }
        ("maker", _) => "`@maker` takes no argument".to_owned(),
        ("cell", []) => {
            if matches!(next, Some(K::TypeDecl | K::Attribute))
                || (next.is_none() && allow_trailing_attribute)
            {
                return;
            }
            "`@cell` belongs before a type declaration".to_owned()
        }
        ("cell", _) => "`@cell` takes no argument".to_owned(),
        ("label", [(K::Ident, _)]) => {
            if matches!(next, Some(K::TypeDecl | K::Attribute))
                || (next.is_none() && allow_trailing_attribute)
            {
                return;
            }
            "`@label` belongs before a type declaration".to_owned()
        }
        ("label", _) => "`@label` names one kind, as `@label atom`".to_owned(),
        ("sync", [] | [(K::Ident, "reader")]) => {
            if matches!(next, Some(K::ServiceDecl | K::Attribute))
                || (next.is_none() && allow_trailing_attribute)
            {
                return;
            }
            "`@sync` belongs before a service declaration".to_owned()
        }
        ("sync", _) => "`@sync` takes `reader` or nothing".to_owned(),
        // generated code alone writes it: a source cannot spell `$`
        (name, [(K::Ident, _)]) if CHECKED_BY.ends_with(name) && name.contains('$') => {
            if matches!(next, Some(K::LetDecl)) {
                return;
            }
            "a check is named before the function it reads a constant for".to_owned()
        }
        // generated code alone writes it, before the type it is the
        // invariant of
        (name, [(K::Ident, _), (K::Ident, _), (K::Ident, _)])
            if INVARIANT_OF.ends_with(name) && name.contains('$') =>
        {
            if matches!(next, Some(K::TypeDecl)) {
                return;
            }
            "an invariant is named before the type whose values it holds for".to_owned()
        }
        ("owner", []) => {
            if matches!(next, Some(K::ServiceDecl | K::Attribute))
                || (next.is_none() && allow_trailing_attribute)
            {
                return;
            }
            "`@owner` belongs before a service declaration".to_owned()
        }
        ("owner", _) => "`@owner` takes no argument".to_owned(),
        // constructors or a body show what a type stores itself; a native
        // type is typed as opaque, so `@stores` gives it hidden storage
        ("stores", []) => match unseen_type("stores", before, allow_trailing_attribute) {
            Some(why) => why,
            None => return,
        },
        ("stores", _) => "`@stores` takes no argument".to_owned(),
        // a claim vouches for a representation that typing cannot see
        (capability_attr::TAG, _) => match capability_attr::read(node, src) {
            Some(Err(why)) => why,
            _ => match unseen_type("capability", before, allow_trailing_attribute) {
                Some(why) => why,
                None => return,
            },
        },
        (capability_attr::REVIEWED, _) => match capability_attr::reviewed(node, src) {
            Some(Err(why)) => why.to_owned(),
            _ => match unseen_type("reviewed", before, allow_trailing_attribute) {
                Some(why) => why,
                None => return,
            },
        },
        ("implicit", []) => {
            // a lone attribute is a fragment the formatter checks on its own
            if matches!(next, Some(K::InstanceDecl)) || (next.is_none() && allow_trailing_attribute)
            {
                return;
            }
            "`@implicit` belongs before an instance declaration".to_owned()
        }
        ("implicit", _) => "`@implicit` takes no argument".to_owned(),
        ("lang", [(K::Ident, _)]) if placement == Placement::RecordField => {
            "`@lang` belongs before a declaration or variant".to_owned()
        }
        ("lang", [(K::Ident, item)]) if Lang::from_name(item).is_some() => return,
        ("lang", [(K::Ident, item)]) => format!("unknown lang item `{item}`"),
        ("lang", _) => "`@lang` names one lang item".to_owned(),
        ("pure_impl", [(K::Ident, _)]) => {
            if top_level
                && (matches!(
                    next,
                    Some(
                        K::Signature | K::LetDecl | K::ForeignDecl | K::ForeignEntry | K::Attribute
                    )
                ) || (next.is_none() && allow_trailing_attribute))
            {
                return;
            }
            "`@pure_impl` belongs before a top-level value declaration".to_owned()
        }
        ("pure_impl", _) => "`@pure_impl` names one helper function in this module".to_owned(),
        _ => return,
    };
    let (start, end) = node.range();
    errors.push(Diagnostic::error(
        codes::S014,
        message,
        Span::new(file, start, end),
    ));
}

/// Why `@tag` is misplaced, if it is: it belongs before a type without
/// constructors or a body, or a native type, maybe after other attributes.
fn unseen_type(tag: &str, before: Option<&Node>, allow_trailing: bool) -> Option<String> {
    let seen = |d: &Node| {
        d.kind == K::TypeDecl
            && d.has_token(K::Eq)
            && !d.nodes().any(|n| n.kind == K::NativeOverride)
    };
    match before {
        Some(d) if seen(d) => Some(format!(
            "`@{tag}` belongs before a type without constructors or a body, or a native type"
        )),
        Some(d) if matches!(d.kind, K::TypeDecl | K::Attribute) => None,
        None if allow_trailing => None,
        _ => Some(format!("`@{tag}` belongs before a type declaration")),
    }
}

#[cfg(test)]
mod tests {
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
}

#[cfg(test)]
#[path = "validate_attrs_capability_tests.rs"]
mod capability_tests;
