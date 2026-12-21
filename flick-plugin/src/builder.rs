//! Building an [`Arena`]: each node is pushed after the nodes it refers to,
//! with the origin last set by [`Builder::at`].

use crate::{Arena, Decl, Expr, Field, Fundep, Kind, Node, NodeId, Operation, Pat, Span, Ty};

pub struct Builder {
    nodes: Vec<Node>,
    origin: Span,
}

impl Builder {
    /// An empty arena whose nodes stand for `origin` until [`Builder::at`].
    pub fn new(origin: Span) -> Self {
        Builder {
            nodes: Vec::new(),
            origin,
        }
    }

    /// The builder itself: what `flick!` builds in, whether it is given
    /// the builder or a `&mut` of it.
    #[doc(hidden)]
    pub fn as_builder(&mut self) -> &mut Self {
        self
    }

    /// The origin of the nodes pushed from now on.
    pub fn at(&mut self, origin: Span) -> &mut Self {
        self.origin = origin;
        self
    }

    pub fn expr(&mut self, expr: Expr) -> NodeId {
        self.push(Kind::Expr(expr))
    }

    pub fn ty(&mut self, ty: Ty) -> NodeId {
        self.push(Kind::Ty(ty))
    }

    pub fn decl(&mut self, decl: Decl) -> NodeId {
        self.push(Kind::Decl(decl))
    }

    /// The declarations `decls`, in order: the code of a block that gives
    /// several.
    pub fn group(&mut self, decls: Vec<NodeId>) -> NodeId {
        self.decl(Decl::Group(decls))
    }

    /// `decl` with the documentation `text`, which may be several lines;
    /// an empty text is no documentation.
    pub fn doc(&mut self, text: &str, decl: NodeId) -> NodeId {
        if text.is_empty() {
            return decl;
        }
        self.decl(Decl::Doc {
            text: text.to_owned(),
            decl,
        })
    }

    pub fn pat(&mut self, pat: Pat) -> NodeId {
        self.push(Kind::Pat(pat))
    }

    /// A pure function type `input -> output`.
    pub fn arrow(&mut self, input: NodeId, output: NodeId) -> NodeId {
        self.ty(Ty::Function {
            input,
            output,
            services: None,
            errors: None,
        })
    }

    /// An effectful function type `input ->{services; errors} output`.
    pub fn effect_arrow(
        &mut self,
        input: NodeId,
        services: Option<NodeId>,
        errors: Option<NodeId>,
        output: NodeId,
    ) -> NodeId {
        self.ty(Ty::Function {
            input,
            output,
            services,
            errors,
        })
    }

    /// A closed row of types `{A, B}` (or `{}` when empty).
    pub fn row(&mut self, items: Vec<NodeId>) -> NodeId {
        self.ty(Ty::Row { items, tail: None })
    }

    /// An open row of types `{A, B | tail}` (or `{tail}` when `items` is empty).
    pub fn open_row(&mut self, items: Vec<NodeId>, tail: NodeId) -> NodeId {
        self.ty(Ty::Row {
            items,
            tail: Some(tail),
        })
    }

    /// A capture-qualified type `ty^capture`.
    pub fn captured(&mut self, ty: NodeId, capture: NodeId) -> NodeId {
        self.ty(Ty::Captured { ty, capture })
    }

    /// `provide layers { body }`.
    pub fn provide(&mut self, layers: Vec<NodeId>, body: NodeId) -> NodeId {
        self.expr(Expr::Provide { layers, body })
    }

    /// `{ ...base; f1 = v1; … }`.
    pub fn record_spread(&mut self, base: NodeId, fields: Vec<Field>) -> NodeId {
        self.expr(Expr::RecordSpread { base, fields })
    }

    /// `service Name params = operations`.
    pub fn service(
        &mut self,
        name: impl Into<String>,
        params: Vec<String>,
        operations: Vec<Operation>,
    ) -> NodeId {
        self.decl(Decl::Service {
            name: name.into(),
            params,
            operations,
            effect: false,
        })
    }

    /// `effect Name params = operations`.
    pub fn effect(
        &mut self,
        name: impl Into<String>,
        params: Vec<String>,
        operations: Vec<Operation>,
    ) -> NodeId {
        self.decl(Decl::Service {
            name: name.into(),
            params,
            operations,
            effect: true,
        })
    }

    /// `type error Name params [= Name fields…] [deriving C, …]`.
    pub fn error_decl(
        &mut self,
        name: impl Into<String>,
        params: Vec<String>,
        fields: Vec<NodeId>,
        deriving: Vec<String>,
    ) -> NodeId {
        self.decl(Decl::Error {
            name: name.into(),
            params,
            fields,
            deriving,
        })
    }

    /// `class [context =>] Name params [| fundeps] [= members]`.
    pub fn class_decl(
        &mut self,
        context: Vec<NodeId>,
        name: impl Into<String>,
        params: Vec<String>,
        fundeps: Vec<Fundep>,
        members: Vec<NodeId>,
    ) -> NodeId {
        self.decl(Decl::Class {
            context,
            name: name.into(),
            params,
            fundeps,
            members,
        })
    }

    pub fn finish(self, root: NodeId) -> Arena {
        Arena {
            nodes: self.nodes,
            root,
        }
    }

    /// Panics when `kind` refers to a node not pushed yet: ids come from
    /// this builder, so that is a bug of the plugin.
    fn push(&mut self, kind: Kind) -> NodeId {
        let id = NodeId::try_from(self.nodes.len()).expect("fewer than 2^32 nodes");
        assert!(
            kind.children().iter().all(|&child| child < id),
            "node {id} refers to a node pushed after it"
        );
        self.nodes.push(Node {
            kind,
            origin: self.origin,
        });
        id
    }
}

impl Kind {
    /// The nodes this one refers to.
    pub fn children(&self) -> Vec<NodeId> {
        match self {
            Kind::Expr(expr) => expr_children(expr),
            Kind::Ty(ty) => ty_children(ty),
            Kind::Pat(pat) => pat_children(pat),
            Kind::Decl(decl) => decl_children(decl),
        }
    }
}

fn field_values(fields: &[crate::Field]) -> Vec<NodeId> {
    fields.iter().map(|f| f.value).collect()
}

fn expr_children(expr: &Expr) -> Vec<NodeId> {
    match expr {
        Expr::Name(_)
        | Expr::Number(_)
        | Expr::Text(_)
        | Expr::Boolean(_)
        | Expr::Unit
        | Expr::Hole(_)
        | Expr::Lines(_) => Vec::new(),
        Expr::Apply {
            function,
            arguments,
        } => [*function]
            .into_iter()
            .chain(arguments.iter().copied())
            .collect(),
        Expr::Lambda { params, body } => params.iter().copied().chain([*body]).collect(),
        Expr::Record(entries) => field_values(entries),
        Expr::Get { record, .. } => vec![*record],
        Expr::Open { body, .. } | Expr::Task(body) => vec![*body],
        Expr::Items(items) | Expr::Tuple(items) | Expr::Concat(items) => items.clone(),
        Expr::Annot { expr, ty } => vec![*expr, *ty],
        Expr::Match { scrutinee, arms } => [*scrutinee]
            .into_iter()
            .chain(
                arms.iter()
                    .flat_map(|a| [a.pattern].into_iter().chain(a.guard).chain([a.body])),
            )
            .collect(),
        Expr::If {
            condition,
            then,
            otherwise,
        } => vec![*condition, *then, *otherwise],
        Expr::Block { statements, result } => statements.iter().copied().chain([*result]).collect(),
        Expr::Provide { layers, body } => layers.iter().copied().chain([*body]).collect(),
        Expr::RecordSpread {
            base,
            fields: entries,
        } => [*base]
            .into_iter()
            .chain(entries.iter().map(|f| f.value))
            .collect(),
    }
}

fn ty_children(ty: &Ty) -> Vec<NodeId> {
    match ty {
        Ty::Name(_) | Ty::Text(_) | Ty::Wildcard | Ty::Hole(_) | Ty::Signed(_) => Vec::new(),
        Ty::Tuple(items) => items.clone(),
        Ty::Apply {
            function,
            arguments,
        } => [*function]
            .into_iter()
            .chain(arguments.iter().copied())
            .collect(),
        Ty::Record(entries) => field_values(entries),
        Ty::Function {
            input,
            output,
            services,
            errors,
        } => [*input, *output]
            .into_iter()
            .chain(*services)
            .chain(*errors)
            .collect(),
        Ty::Forall { body, .. } => vec![*body],
        Ty::Row { items, tail } => items.iter().copied().chain(*tail).collect(),
        Ty::Captured { ty, capture } => vec![*ty, *capture],
    }
}

fn pat_children(pat: &Pat) -> Vec<NodeId> {
    match pat {
        Pat::Var(_) | Pat::Wildcard | Pat::Hole(_) => Vec::new(),
        Pat::Con { arguments, .. } => arguments.clone(),
        Pat::Record(entries) => field_values(entries),
        Pat::Tuple(items) => items.clone(),
    }
}

fn decl_children(decl: &Decl) -> Vec<NodeId> {
    match decl {
        Decl::Let {
            params, ty, body, ..
        } => params.iter().copied().chain(*ty).chain([*body]).collect(),
        Decl::Signature { ty, .. } | Decl::Alias { ty, .. } => vec![*ty],
        Decl::Adt { cases, .. } => cases
            .iter()
            .flat_map(|c| c.fields.iter().copied())
            .collect(),
        Decl::Instance {
            context,
            head,
            members,
        } => (context.iter().copied())
            .chain([*head])
            .chain(members.iter().copied())
            .collect(),
        Decl::Group(decls) => decls.clone(),
        Decl::Hole(_) => Vec::new(),
        Decl::Doc { decl, .. } | Decl::Checked { decl, .. } | Decl::Invariant { decl, .. } => {
            vec![*decl]
        }
        Decl::Service { operations, .. } => operations.iter().map(|op| op.ty).collect(),
        Decl::Error { fields, .. } => fields.clone(),
        Decl::Class {
            context, members, ..
        } => context
            .iter()
            .copied()
            .chain(members.iter().copied())
            .collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::Builder;
    use crate::{Expr, Field, Kind, Span};

    fn span(start: u32, end: u32) -> Span {
        Span { start, end }
    }

    #[test]
    fn nodes_come_after_their_children_with_the_origin_last_set() {
        let mut b = Builder::new(span(0, 10));
        let x = b.at(span(2, 3)).expr(Expr::Hole(span(2, 3)));
        let name = b.at(span(0, 1)).expr(Expr::Name("Pair.make".into()));
        let call = b.at(span(0, 10)).expr(Expr::Apply {
            function: name,
            arguments: vec![x],
        });
        let record = b.expr(Expr::Record(vec![Field {
            label: "pair".into(),
            value: call,
        }]));
        let arena = b.finish(record);
        assert_eq!(arena.root, 3);
        let origins: Vec<Span> = arena.nodes.iter().map(|n| n.origin).collect();
        assert_eq!(origins, [span(2, 3), span(0, 1), span(0, 10), span(0, 10)]);
        assert_eq!(arena.nodes[2].kind.children(), [1, 0]);
        assert_eq!(
            arena.nodes[3].kind,
            Kind::Expr(Expr::Record(vec![Field {
                label: "pair".into(),
                value: 2
            }]))
        );
    }

    #[test]
    #[should_panic(expected = "refers to a node pushed after it")]
    fn a_node_cannot_refer_ahead() {
        let mut b = Builder::new(span(0, 1));
        b.expr(Expr::Items(vec![0]));
    }

    #[test]
    fn v07_ast_builders_track_children_and_structure() {
        use crate::{Decl, Fundep, OpModifier, Operation, Ty};

        let mut b = Builder::new(span(0, 10));
        let unit = b.ty(Ty::Name("Unit".into()));
        let int = b.ty(Ty::Name("Int".into()));
        let store = b.ty(Ty::Name("Store".into()));
        let tail = b.ty(Ty::Name("r".into()));
        let open = b.open_row(vec![store], tail);
        let err = b.ty(Ty::Name("Missing".into()));
        let err_row = b.row(vec![err]);
        let eff_fn = b.effect_arrow(unit, Some(open), Some(err_row), int);
        let cap = b.ty(Ty::Name("c".into()));
        let captured = b.captured(eff_fn, cap);

        let svc = b.service(
            "Store",
            vec!["a".into()],
            vec![Operation {
                modifier: Some(OpModifier::Tail),
                name: "get".into(),
                ty: captured,
            }],
        );
        let err_decl = b.error_decl("Missing", vec![], vec![int], vec!["Eq".into()]);
        let cls_head = b.ty(Ty::Name("Eq".into()));
        let cls_sig = b.decl(Decl::Signature {
            name: "read".into(),
            ty: eff_fn,
        });
        let cls = b.class_decl(
            vec![cls_head],
            "Readable",
            vec!["a".into(), "b".into()],
            vec![Fundep {
                from: vec!["a".into()],
                to: vec!["b".into()],
            }],
            vec![cls_sig],
        );

        let layer = b.expr(Expr::Name("live".into()));
        let base = b.expr(Expr::Name("state".into()));
        let one = b.expr(Expr::Number(1.0));
        let updated = b.record_spread(
            base,
            vec![Field {
                label: "count".into(),
                value: one,
            }],
        );
        let provided = b.provide(vec![layer], updated);
        let root_let = b.decl(Decl::Let {
            name: "run".into(),
            params: vec![],
            ty: None,
            body: provided,
            rec: false,
        });
        let group = b.group(vec![svc, err_decl, cls, root_let]);
        let arena = b.finish(group);

        assert_eq!(arena.nodes[open as usize].kind.children(), [store, tail]);
        assert_eq!(
            arena.nodes[eff_fn as usize].kind.children(),
            [unit, int, open, err_row]
        );
        assert_eq!(
            arena.nodes[captured as usize].kind.children(),
            [eff_fn, cap]
        );
        assert_eq!(arena.nodes[svc as usize].kind.children(), [captured]);
        assert_eq!(arena.nodes[err_decl as usize].kind.children(), [int]);
        assert_eq!(
            arena.nodes[cls as usize].kind.children(),
            [cls_head, cls_sig]
        );
        assert_eq!(arena.nodes[updated as usize].kind.children(), [base, one]);
        assert_eq!(
            arena.nodes[provided as usize].kind.children(),
            [layer, updated]
        );
    }
}
