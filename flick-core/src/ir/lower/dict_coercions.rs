//! Lowering of synthetic stage-coerced dictionary instances (`#2279`).

use flick_ir::{Dict, Expr, ExprKind, InstanceInfo, Item, ItemKind};

use super::{Lower, abstraction};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{DictCoercion, let_parts};

impl Lower<'_> {
    pub(super) fn extend_dict_coercions(
        &mut self,
        coercions: &[DictCoercion],
        root: Span,
        items: &mut Vec<Item>,
    ) {
        for coercion in coercions {
            let info = InstanceInfo {
                module: self.module.to_owned(),
                name: coercion.name.clone(),
                class: coercion.class.clone(),
                span: (root.start, root.end),
                context: coercion.context.clone(),
                supers: coercion.supers.clone(),
                derived: None,
                defaults: Vec::new(),
                generic: None,
                enumerates: None,
            };
            let methods = coercion
                .methods
                .iter()
                .map(|m| {
                    #[cfg(not(target_arch = "wasm32"))]
                    let (source_ir, target_ir) = (m.source_ir.clone(), m.target_ir.clone());
                    #[cfg(target_arch = "wasm32")]
                    let (source_ir, target_ir) = (None, None);
                    let mut body = Expr::with_ty(
                        ExprKind::Method {
                            dict: coercion.source_dict.clone(),
                            name: m.name.clone(),
                            type_args: Vec::new(),
                        },
                        root,
                        source_ir.clone(),
                    );
                    if !m.own_dicts.is_empty() {
                        let dicts = m.own_dicts.iter().cloned().map(Dict::Given).collect();
                        body =
                            Expr::with_ty(ExprKind::Dicts(Box::new(body), dicts), root, source_ir);
                    }
                    if let Some(lift) = &m.lift {
                        body = self.apply_data_lift(body, lift, root, target_ir);
                    }
                    if !m.own_dicts.is_empty() {
                        let ty = body.ty.clone();
                        body = Expr::with_ty(
                            ExprKind::Abstract(m.own_dicts.clone(), Box::new(body)),
                            root,
                            ty,
                        );
                    }
                    (m.name.clone(), body)
                })
                .collect();
            items.push(Item {
                kind: ItemKind::Instance {
                    info: Box::new(info),
                    methods,
                },
                span: root,
            });
        }
    }

    /// The methods an instance defines.
    pub(super) fn methods(&mut self, decl: &Node, instance: &str) -> Vec<(String, Expr)> {
        #[cfg(target_arch = "wasm32")]
        let _ = instance;
        decl.nodes()
            .filter(|n| n.kind == K::Members)
            .flat_map(Node::nodes)
            .filter(|n| n.kind == K::LetDecl)
            .filter_map(|member| {
                self.fresh_definition();
                let name = let_parts(member, self.text).name?;
                #[cfg(not(target_arch = "wasm32"))]
                {
                    self.current_item = format!("instance {instance}::{name}");
                }
                let dicts = self.givens(member);
                let value = self.definition(member);
                let value = if dicts.is_empty() {
                    value
                } else {
                    abstraction::abstract_value(dicts, value)
                };
                Some((name, value))
            })
            .collect()
    }

    pub(super) fn unsupported(&mut self, node: &Node) {
        let what = match node.kind {
            K::TryExpr | K::CatchExpr | K::ProvideExpr => "handlers of effects",
            _ => "`schema` expressions",
        };
        self.diagnostics.push(Diagnostic::error(
            codes::P012,
            format!("{what} are checked, but not compiled yet"),
            self.span(node),
        ));
    }
}
