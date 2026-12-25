//! A type of the syntax tree as a plugin reads it: the parse the compiler
//! already made, so a derive does not read the type's tokens again.

use flick_plugin::{
    ConstraintMeta, EffectRow, Hole, HoleKind, RecordField, Span, Written, WrittenKind,
};

use super::derive::attribute_meta;
use super::source::{BlockSource, docs_above_item};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

/// The type `node` writes, its spans counting from `origin` of `text`.
pub fn written(node: &Node, text: &str, origin: u32) -> Written {
    let (start, end) = node.range();
    let span = Span {
        start: start.saturating_sub(origin),
        end: end.saturating_sub(origin),
    };
    let children: Vec<&Node> = node.nodes().collect();
    let each = |nodes: &[&Node]| -> Vec<Written> {
        nodes.iter().map(|n| written(n, text, origin)).collect()
    };
    let kind = match node.kind {
        K::ParenType => match children[..] {
            [inner] => written(inner, text, origin).kind,
            _ => WrittenKind::Other,
        },
        K::NameType => named(node, text, Vec::new()),
        K::AppType => match children.split_first() {
            Some((head, args)) => match written(head, text, origin).kind {
                WrittenKind::Con {
                    name,
                    args: mut before,
                } => {
                    before.extend(each(args));
                    WrittenKind::Con { name, args: before }
                }
                WrittenKind::Var {
                    name,
                    args: mut before,
                } => {
                    before.extend(each(args));
                    WrittenKind::Var { name, args: before }
                }
                _ => WrittenKind::Other,
            },
            _ => WrittenKind::Other,
        },
        K::TupleType => WrittenKind::Tuple(each(&children)),
        K::UnitType => WrittenKind::Unit,
        K::RecordType => {
            let mut fields: Vec<RecordField> = Vec::new();
            let mut source_index = 0u32;
            for f in children.iter().filter(|n| n.kind == K::RecordTypeField) {
                let Some(label_tok) = f.child_tokens().find(|t| t.kind == K::Ident) else {
                    continue;
                };
                let Some(ty) = f.nodes().find(|n| n.kind != K::Attribute) else {
                    continue;
                };
                let attributes = f
                    .nodes()
                    .filter(|n| n.kind == K::Attribute)
                    .filter_map(|a| attribute_meta(a, text, Some(origin)))
                    .collect();
                let (f_start, f_end) = f.range();
                fields.push(RecordField {
                    name: label_tok.text(text).to_owned(),
                    name_span: Span {
                        start: label_tok.start.saturating_sub(origin),
                        end: label_tok.end.saturating_sub(origin),
                    },
                    span: Span {
                        start: f_start.saturating_sub(origin),
                        end: f_end.saturating_sub(origin),
                    },
                    ty: field_type(f, written(ty, text, origin)),
                    docs: docs_above_item(text, f_start, false),
                    source_index,
                    attributes,
                });
                source_index += 1;
            }
            flick_ir::sort_by_utf16(&mut fields, |f| &f.name);
            WrittenKind::Record {
                fields,
                open: children.iter().any(|n| n.kind == K::RowTail),
            }
        }
        K::ArrowType => {
            let row = children.iter().find(|n| n.kind == K::EffectAnnot);
            let sides: Vec<&Node> = (children.iter().copied())
                .filter(|n| n.kind != K::EffectAnnot)
                .collect();
            match sides[..] {
                [from, to] => WrittenKind::Arrow {
                    from: Box::new(written(from, text, origin)),
                    to: Box::new(written(to, text, origin)),
                    row: row.map(|r| effect_row(r, text, origin)),
                },
                _ => WrittenKind::Other,
            }
        }
        K::CaptureType => match children.first() {
            Some(of) => WrittenKind::Captured(Box::new(written(of, text, origin))),
            None => WrittenKind::Other,
        },
        K::ForallType | K::ConstrainedType => forall_kind(node, text, origin),
        _ => WrittenKind::Other,
    };
    Written { kind, span }
}

/// Match the checker's record representation. The implicit constructor
/// keeps the source type's span. Qualifying it also prevents a local
/// `Option` from changing the meaning of `field? : T`.
fn field_type(field: &Node, ty: Written) -> Written {
    if !field.has_token(K::Question) {
        return ty;
    }
    Written {
        span: ty.span,
        kind: WrittenKind::Con {
            name: "Prelude.Option".into(),
            args: vec![ty],
        },
    }
}

/// Flattens leading `forall` and `=>` constraint layers into [`WrittenKind::Forall`].
fn forall_kind(node: &Node, text: &str, origin: u32) -> WrittenKind {
    let mut vars = Vec::new();
    let mut constraints = Vec::new();
    let mut cur = node;
    loop {
        match cur.kind {
            K::ForallType => {
                vars.extend(
                    cur.child_tokens()
                        .filter(|t| t.kind == K::Ident)
                        .map(|t| t.text(text).to_owned()),
                );
                vars.extend(
                    cur.nodes()
                        .filter(|n| n.kind == K::TypeParam)
                        .filter_map(|p| p.child_tokens().find(|t| t.kind == K::Ident))
                        .map(|t| t.text(text).to_owned()),
                );
                let Some(body) = cur.nodes().filter(|n| n.kind != K::TypeParam).last() else {
                    return WrittenKind::Other;
                };
                cur = body;
            }
            K::ConstrainedType => {
                let parts: Vec<&Node> = cur.nodes().collect();
                let [lhs, rhs] = parts[..] else {
                    return WrittenKind::Other;
                };
                constraints.extend(constraints_of(lhs, text, origin));
                cur = rhs;
            }
            _ => break,
        }
    }
    WrittenKind::Forall {
        vars,
        constraints,
        body: Box::new(written(cur, text, origin)),
    }
}

/// Extracts class constraints from a `K::Context` node or the LHS of `=>`.
pub(crate) fn constraints_of(node: &Node, text: &str, origin: u32) -> Vec<ConstraintMeta> {
    match node.kind {
        K::Context | K::TupleType | K::ParenType => node
            .nodes()
            .flat_map(|child| constraints_of(child, text, origin))
            .collect(),
        _ => {
            let w = written(node, text, origin);
            match w.kind {
                WrittenKind::Con { name, args } | WrittenKind::Var { name, args } => {
                    vec![ConstraintMeta {
                        class: name,
                        args,
                        span: w.span,
                    }]
                }
                _ => Vec::new(),
            }
        }
    }
}

/// The type the user wrote at `span` of the block of `source`, as a derive
/// reads it; what does not parse as exactly that type is no type it reads.
pub fn user_type(source: &BlockSource, span: Span) -> Written {
    let hole = Hole {
        kind: HoleKind::Ty,
        span,
    };
    source.hole_tree(hole).map_or(
        Written {
            kind: WrittenKind::Other,
            span,
        },
        |tree| written(&tree, source.text(), source.start()),
    )
}

/// A `NameType`: a constructor, maybe qualified, a variable, a type-level
/// string literal, or `none`.
fn named(node: &Node, text: &str, args: Vec<Written>) -> WrittenKind {
    let tokens: Vec<_> = node.child_tokens().collect();
    match &tokens[..] {
        [one] if one.kind == K::Ident => WrittenKind::Var {
            name: one.text(text).to_owned(),
            args,
        },
        [one] if one.kind == K::String && args.is_empty() => {
            WrittenKind::StringLit(flick_plugin::string_value(one.text(text)))
        }
        [one] if one.kind == K::NoneKw && args.is_empty() => WrittenKind::None,
        _ if !tokens.is_empty() && tokens.iter().all(|t| matches!(t.kind, K::Con | K::Dot)) => {
            WrittenKind::Con {
                name: tokens.iter().map(|t| t.text(text)).collect(),
                args,
            }
        }
        _ => WrittenKind::Other,
    }
}

/// `{services; errors}`: the rows on either side of the `;`, each open with
/// a tail.
fn effect_row(annot: &Node, text: &str, origin: u32) -> EffectRow {
    let semicolon = annot
        .child_tokens()
        .find(|t| t.kind == K::Semi)
        .map(|t| t.start);
    let mut row = EffectRow::default();
    for part in annot.nodes().filter(|n| n.kind == K::Row) {
        let items: Vec<Written> = (part.nodes())
            .filter(|n| n.kind != K::RowTail)
            .map(|n| written(n, text, origin))
            .collect();
        let open = part.nodes().any(|n| n.kind == K::RowTail);
        if semicolon.is_some_and(|at| part.range().0 > at) {
            row.errors = items;
            row.errors_open = open;
        } else {
            row.services = items;
            row.services_open = open;
        }
    }
    row
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::FileId;
    use crate::syntax::parse;

    /// The type of the signature `f : <ty>`.
    fn of(ty: &str) -> (Written, String) {
        let text = format!("module A exposing (..)\nf : {ty}\nlet f = f\n");
        let tree = parse(&text, FileId::default()).tree;
        let sig = tree
            .nodes()
            .find(|n| n.kind == K::Signature)
            .expect("a signature");
        let node = sig.nodes().next().expect("its type");
        (written(node, &text, node.range().0), text)
    }

    #[test]
    fn a_signature_reads_as_the_types_it_writes() {
        let (ty, _) = of(
            "Shapes.Shape (List a) -> { b : Int; a : f String | r } ->{Server | r; NotFound, E.Bad} (Int, ())^c",
        );
        let WrittenKind::Arrow {
            from,
            to,
            row: None,
        } = ty.kind
        else {
            panic!("an arrow without a row: {ty:?}")
        };
        let WrittenKind::Con { name, args } = from.kind else {
            panic!("a named type: {from:?}")
        };
        assert_eq!(name, "Shapes.Shape");
        assert!(
            matches!(&args[..], [Written { kind: WrittenKind::Con { name, .. }, span }] if name == "List" && span.start == 13)
        );
        let WrittenKind::Arrow {
            from: record,
            to: result,
            row: Some(row),
        } = to.kind
        else {
            panic!("an arrow with a row: {to:?}")
        };
        let WrittenKind::Record { fields, open: true } = record.kind else {
            panic!("an open record: {record:?}")
        };
        let labels: Vec<&str> = fields.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(labels, ["a", "b"]);
        assert_eq!(fields[0].source_index, 1);
        assert_eq!(fields[1].source_index, 0);
        assert!(row.services_open && !row.errors_open);
        assert_eq!(row.errors.len(), 2);
        assert!(matches!(&row.errors[1].kind, WrittenKind::Con { name, .. } if name == "E.Bad"));
        assert!(matches!(result.kind, WrittenKind::Captured(_)));
    }

    #[test]
    fn optional_fields_keep_the_outer_option_and_the_source_type_span() {
        let source = "{ bio? : Option String; id : Int }";
        let WrittenKind::Record { fields, .. } = of(source).0.kind else {
            panic!("expected a record")
        };
        let ty = &fields[0].ty;
        assert_eq!(
            &source[ty.span.start as usize..ty.span.end as usize],
            "Option String"
        );
        let WrittenKind::Con { name, args } = &ty.kind else {
            panic!("expected an optional field")
        };
        assert_eq!(name, "Prelude.Option");
        assert!(
            matches!(&args[..], [Written { kind: WrittenKind::Con { name, .. }, span }]
            if name == "Option" && span == &ty.span)
        );
        assert!(matches!(&fields[1].ty.kind, WrittenKind::Con { name, .. } if name == "Int"));
    }

    #[test]
    fn forall_and_constrained_types_keep_vars_constraints_and_body() {
        let WrittenKind::Forall {
            vars,
            constraints,
            body,
        } = of("forall a. Show a => a -> String").0.kind
        else {
            panic!("expected Forall");
        };
        assert_eq!(vars, ["a"]);
        assert_eq!(constraints.len(), 1);
        assert_eq!(constraints[0].class, "Show");
        assert!(matches!(body.kind, WrittenKind::Arrow { .. }));

        let WrittenKind::Forall {
            vars, constraints, ..
        } = of("Show a => a -> String").0.kind
        else {
            panic!("expected Forall");
        };
        assert!(vars.is_empty());
        assert_eq!(constraints.len(), 1);
        assert_eq!(constraints[0].class, "Show");
    }

    #[test]
    fn type_level_string_and_none_preserve_structure() {
        let WrittenKind::Con { name, args } = of("Record.Label \"email\"").0.kind else {
            panic!("expected Con");
        };
        assert_eq!(name, "Record.Label");
        assert!(
            matches!(&args[..], [Written { kind: WrittenKind::StringLit(s), .. }] if s == "email")
        );

        assert_eq!(of("none").0.kind, WrittenKind::None);
    }
    #[test]
    fn grouped_heads_keep_all_type_arguments() {
        for (source, expected, names) in [
            ("(List) Int", "List", vec!["Int"]),
            ("(f) Int", "f", vec!["Int"]),
            ("(Result String) Int", "Result", vec!["String", "Int"]),
        ] {
            let ty = of(source).0;
            let (name, args) = match ty.kind {
                WrittenKind::Con { name, args } | WrittenKind::Var { name, args } => (name, args),
                other => panic!("{source}: {other:?}"),
            };
            assert_eq!(name, expected);
            let actual: Vec<&str> = args
                .iter()
                .map(|a| match &a.kind {
                    WrittenKind::Con { name, args } if args.is_empty() => name.as_str(),
                    other => panic!("a named argument: {other:?}"),
                })
                .collect();
            assert_eq!(actual, names);
        }
    }

    #[test]
    fn record_field_attributes_keep_spans_docs_utf16_order_and_source_index() {
        let src = "\
module A exposing (User(..))
type User = User {
  /// Display name
  @rename \"user_id\"
  @meta.flag true
  zebra : String
  /// Retries
  @default -1
  alpha : Int
}
";
        let file = FileId::default();
        let parsed = parse(src, file);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let decl = parsed
            .tree
            .nodes()
            .find(|n| n.kind == K::TypeDecl)
            .expect("type decl");
        let variant = decl
            .nodes()
            .find(|n| n.kind == K::Variant)
            .expect("variant");
        let rec = variant
            .nodes()
            .find(|n| n.kind == K::RecordType)
            .expect("record");
        let origin = decl.range().0;
        let WrittenKind::Record {
            fields,
            open: false,
        } = written(rec, src, origin).kind
        else {
            panic!("expected closed record");
        };
        assert_eq!(fields.len(), 2);
        // Canonical UTF-16 order: alpha (source_index 1), zebra (source_index 0).
        assert_eq!(fields[0].name, "alpha");
        assert_eq!(fields[0].source_index, 1);
        assert_eq!(fields[0].docs, "Retries");
        assert_eq!(fields[0].attributes.len(), 1);
        assert_eq!(fields[0].attributes[0].name, "default");
        assert_eq!(fields[0].attributes[0].args, "-1");
        let decl_text = &src[origin as usize..];
        assert_eq!(
            &decl_text[fields[0].attributes[0].span.start as usize
                ..fields[0].attributes[0].span.end as usize],
            "@default -1"
        );

        assert_eq!(fields[1].name, "zebra");
        assert_eq!(fields[1].source_index, 0);
        assert_eq!(fields[1].docs, "Display name");
        assert_eq!(fields[1].attributes.len(), 2);
        assert_eq!(fields[1].attributes[0].name, "rename");
        assert_eq!(fields[1].attributes[0].args, "\"user_id\"");
        assert_eq!(
            &decl_text[fields[1].attributes[0].span.start as usize
                ..fields[1].attributes[0].span.end as usize],
            "@rename \"user_id\""
        );
        assert_eq!(fields[1].attributes[1].name, "meta.flag");
        assert_eq!(fields[1].attributes[1].args, "true");
    }

    #[test]
    fn derive_parameter_kinds_are_independent_of_whitespace() {
        use crate::plugin::derive::target;
        use std::sync::Arc;
        for kind in ["Type -> Type", "Type->Type", "Type  ->Type"] {
            let text: Arc<str> = format!("type Box (f : {kind}) a = Box (f a)\n").into();
            let file = FileId::default();
            let tree = parse(&text, file);
            assert!(tree.diagnostics.is_empty(), "{:?}", tree.diagnostics);
            let node = tree
                .tree
                .nodes()
                .find(|n| n.kind == K::TypeDecl)
                .expect("type declaration");
            let block =
                BlockSource::declaration(Arc::clone(&text), file, node, Arc::default(), true)
                    .block();
            let target = target(node, &text, block, None).expect("derive target");
            assert_eq!(target.params, ["f", "a"]);
            assert_eq!(target.kinds, ["Type -> Type", ""]);
        }
    }
}
