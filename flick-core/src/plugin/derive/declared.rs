//! The types the code of a block declares: what the derive of a class is
//! told of one, its own in `deriving` or a neighbour's, as of a declaration
//! of the module. The block is the declaration, and the fields of the type are the
//! types the user wrote in it.

use flick_plugin::{
    Arena, Block, CaseTarget, Decl, DeriveTarget, Kind, Span, Ty, Visibility, Written,
};

/// A type of a block's code and the classes it names.
pub struct Declared {
    /// What a derive is told of the type, or why it can be told nothing.
    pub target: Result<DeriveTarget, String>,
    pub classes: Vec<String>,
}

/// Each type `arena`, the code of `block`, declares; `read` is the type
/// the user wrote at a span of the block.
pub fn declared(arena: &Arena, block: &Block, read: &dyn Fn(Span) -> Written) -> Vec<Declared> {
    let field = |id: u32| match arena.nodes.get(id as usize).map(|n| &n.kind) {
        Some(Kind::Ty(Ty::Hole(span))) => Some(read(*span)),
        _ => None,
    };
    (arena.nodes.iter())
        .filter_map(|node| match &node.kind {
            Kind::Decl(Decl::Adt {
                name,
                params,
                cases,
                deriving,
                unboxed,
            }) => Some(declared_adt(
                block, name, params, cases, deriving, *unboxed, &field,
            )),
            Kind::Decl(Decl::Error {
                name,
                params,
                fields,
                deriving,
            }) => Some(declared_error(
                block, name, params, fields, deriving, &field,
            )),
            _ => None,
        })
        .collect()
}

fn empty_case(name: String, fields: Vec<Written>) -> CaseTarget {
    CaseTarget {
        name,
        span: Span::default(),
        name_span: Span::default(),
        docs: String::new(),
        attributes: Vec::new(),
        constraints: Vec::new(),
        fields,
        result: None,
        literal: None,
        literal_value: None,
        refined: false,
        constrained: false,
    }
}

fn declared_adt(
    block: &Block,
    name: &str,
    params: &[String],
    cases: &[flick_plugin::Case],
    deriving: &[String],
    unboxed: bool,
    field: &dyn Fn(u32) -> Option<Written>,
) -> Declared {
    let fields: Option<Vec<Vec<Written>>> = (cases.iter())
        .map(|c| c.fields.iter().map(|&f| field(f)).collect())
        .collect();
    let target = fields.map(|fields| {
        // a type over another, which only its block's code makes
        let wraps = match (cases, &fields[..]) {
            ([case], [of]) if unboxed && case.name.contains('$') => of.first().cloned(),
            _ => None,
        };
        let cases = (cases.iter().zip(fields))
            .map(|(c, fields)| empty_case(c.name.clone(), fields))
            .collect();
        DeriveTarget {
            decl: block.clone(),
            name: name.to_owned(),
            name_span: Span::default(),
            params: params.to_vec(),
            param_spans: vec![Span::default(); params.len()],
            kinds: vec![String::new(); params.len()],
            cases,
            alias: None,
            wraps,
            modifiers: if unboxed {
                vec!["unboxed".into(), "type".into()]
            } else {
                vec!["type".into()]
            },
            deriving: deriving.to_vec(),
            deriving_spans: vec![Span::default(); deriving.len()],
            visibility: Visibility::PublicConstructors,
            attributes: Vec::new(),
            local: true,
        }
    });
    let why =
        || format!("cannot derive for `{name}`: a field of it is no type written in the block");
    Declared {
        target: target.ok_or_else(why),
        classes: deriving.to_vec(),
    }
}

fn declared_error(
    block: &Block,
    name: &str,
    params: &[String],
    fields: &[u32],
    deriving: &[String],
    field: &dyn Fn(u32) -> Option<Written>,
) -> Declared {
    let fields: Option<Vec<Written>> = fields.iter().map(|&f| field(f)).collect();
    let target = fields.map(|fields| DeriveTarget {
        decl: block.clone(),
        name: name.to_owned(),
        name_span: Span::default(),
        params: params.to_vec(),
        param_spans: vec![Span::default(); params.len()],
        kinds: vec![String::new(); params.len()],
        cases: vec![empty_case(name.to_owned(), fields)],
        alias: None,
        wraps: None,
        modifiers: vec!["type".into(), "error".into()],
        deriving: deriving.to_vec(),
        deriving_spans: vec![Span::default(); deriving.len()],
        visibility: Visibility::PublicConstructors,
        attributes: Vec::new(),
        local: true,
    });
    let why =
        || format!("cannot derive for `{name}`: a field of it is no type written in the block");
    Declared {
        target: target.ok_or_else(why),
        classes: deriving.to_vec(),
    }
}

#[cfg(test)]
mod tests {
    use flick_plugin::{Builder, Case, Place, WrittenKind, flick};

    use super::*;

    fn wrapped(field: impl Fn(&mut Builder) -> u32) -> Vec<Declared> {
        let whole = Span { start: 0, end: 5 };
        let mut b = Builder::new(whole);
        let base = field(&mut b);
        let root = b.decl(Decl::Adt {
            name: "Meters".into(),
            params: Vec::new(),
            cases: vec![Case {
                name: "Meters$Make".into(),
                fields: vec![base],
            }],
            deriving: vec!["Pairs.Arbitrary".into()],
            unboxed: true,
        });
        let block = Block {
            head: "wrapped".into(),
            text: "Float".into(),
            body: 5,
            place: Place::Declaration,
            tokens: Vec::new(),
            docs: String::new(),
            signature: None,
            module: "App.Main".into(),
        };
        // the user's `Float`, as the host reads a hole of a block
        let read = |span: Span| Written {
            kind: WrittenKind::Con {
                name: "Float".into(),
                args: Vec::new(),
            },
            span,
        };
        declared(&b.finish(root), &block, &read)
    }

    #[test]
    fn a_type_over_the_users_type_tells_a_derive_what_it_wraps() {
        let span = Span { start: 0, end: 5 };
        let found = wrapped(|b| b.ty(Ty::Hole(span)));
        let target = found[0].target.as_ref().expect("a target");
        assert_eq!(target.wraps.as_ref().map(|w| w.span), Some(span));
        assert_eq!(target.cases[0].fields[0].span, span);
        assert!(
            matches!(&target.cases[0].fields[0].kind, WrittenKind::Con { name, .. } if name == "Float")
        );
        assert_eq!(target.modifiers, ["unboxed", "type"]);
        assert_eq!(found[0].classes, ["Pairs.Arbitrary"]);
    }

    #[test]
    fn a_field_the_plugin_made_is_nothing_a_derive_can_read() {
        let found = wrapped(|b| flick!(b, type Float));
        assert_eq!(
            found[0].target.as_ref().err().map(String::as_str),
            Some("cannot derive for `Meters`: a field of it is no type written in the block")
        );
    }

    #[test]
    fn an_error_decl_exposes_its_constructor_fields_and_deriving_classes() {
        let span = Span { start: 0, end: 6 };
        let mut b = Builder::new(span);
        let field = b.ty(Ty::Hole(span));
        let root = b.error_decl(
            "NotFound",
            vec![],
            vec![field],
            vec!["Prelude.Schema".into()],
        );
        let block = Block {
            head: "endpoint".into(),
            text: "String".into(),
            body: 6,
            place: Place::Declaration,
            tokens: Vec::new(),
            docs: String::new(),
            signature: None,
            module: "App.Main".into(),
        };
        let read = |s: Span| Written {
            kind: WrittenKind::Con {
                name: "String".into(),
                args: Vec::new(),
            },
            span: s,
        };
        let found = declared(&b.finish(root), &block, &read);
        assert_eq!(found.len(), 1);
        let target = found[0].target.as_ref().expect("error target");
        assert_eq!(target.name, "NotFound");
        assert_eq!(target.modifiers, ["type", "error"]);
        assert_eq!(target.cases.len(), 1);
        assert_eq!(target.cases[0].name, "NotFound");
        assert_eq!(target.cases[0].fields.len(), 1);
        assert_eq!(target.cases[0].fields[0].span, span);
        assert_eq!(found[0].classes, ["Prelude.Schema"]);
    }
}
