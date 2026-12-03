//! Check the kinds of applicative type expressions. Anonymous functions are
//! lifted to private type-level definitions, with their free variables passed
//! as leading arguments. This uses the same interface and substitution path as
//! named functions, including when a client applies an imported closure.

use super::{Checker, Form, K, Kind, Node, Type, TypeDef};
use crate::diagnostics::codes;
use crate::resolve::{alias_names, shortest_cycle};
use crate::types::convert::{Free, TyVar};

fn simple_parameter(node: &Node) -> bool {
    matches!(node.kind, K::VarPat | K::WildcardPat)
}

/// Leave other index forms with the existing phase checker until their own
/// evaluators are available.
fn supported(node: &Node) -> bool {
    match node.kind {
        K::MatchType | K::BinaryType | K::IfType | K::TypeLet | K::LitType => false,
        K::FunType => node
            .nodes()
            .all(|n| simple_parameter(n) || (n.kind == K::TypeBlock && supported(n))),
        K::ListType => node
            .nodes()
            .all(|n| n.kind == K::NameType && n.has_token(K::String)),
        _ => node.nodes().all(supported),
    }
}

impl Checker<'_> {
    /// This evaluator handles finite applicative definitions. A cycle through
    /// another definition, including a transparent alias, cannot be unfolded.
    pub(super) fn cyclic_type_functions(&mut self, decls: &[&Node]) -> Vec<(u32, u32)> {
        let definitions: Vec<_> = decls
            .iter()
            .filter_map(|&node| {
                let name = self.con_token(node)?;
                let def = self.env.type_def(&self.env.module, &name)?;
                let relevant = match node.kind {
                    K::TypeDecl => matches!(def.form, Form::Alias { .. }),
                    K::TypeLetDecl => !node.has_token(K::RecKw),
                    _ => false,
                };
                relevant.then_some((name, node))
            })
            .collect();
        let edges: Vec<Vec<usize>> = definitions
            .iter()
            .map(|(_, node)| {
                alias_names(node, self.text)
                    .iter()
                    .filter_map(|name| definitions.iter().position(|(id, _)| id == name))
                    .collect()
            })
            .collect();
        let mut cyclic = Vec::new();
        for (i, (name, node)) in definitions.iter().enumerate() {
            if node.kind == K::TypeLetDecl && shortest_cycle(i, &edges).is_some() {
                cyclic.push(node.range());
                self.error(
                    codes::T096,
                    self.signature_name_span(node),
                    format!("type-level function `{name}` has a cyclic definition"),
                );
            }
        }
        cyclic
    }

    pub(super) fn compile_type_function(&mut self, decl: &Node) {
        let Some(block) = decl.nodes().find(|n| n.kind == K::TypeBlock) else {
            return;
        };
        let Some(result) = block.nodes().next() else {
            return;
        };
        let params: Vec<_> = decl
            .nodes()
            .filter(|n| n.kind == K::Params)
            .flat_map(Node::nodes)
            .collect();
        if decl.has_token(K::RecKw)
            || !params.iter().all(|p| simple_parameter(p))
            || !supported(block)
        {
            return;
        }
        let Some(name) = self.con_token(decl) else {
            return;
        };
        let Some(def) = self.env.type_def(&self.env.module, &name) else {
            return;
        };
        let kind = def.kind.clone();
        let mark = self.cx.tyvars.len();
        if let Some((_, result_kind)) = self.function_parameters(&params, &kind) {
            let body = self.ty(result, &result_kind, Free::Reject);
            if let Some(TypeDef {
                form: Form::TypeLet { body: target, .. },
                ..
            }) = self.env.type_def_mut(&name)
            {
                *target = Some(body);
            }
        }
        self.cx.tyvars.truncate(mark);
    }

    fn function_parameters(&mut self, params: &[&Node], kind: &Kind) -> Option<(Vec<TyVar>, Kind)> {
        let mut result = kind.clone();
        let mut vars = Vec::new();
        for param in params {
            let input = self.kinds.fresh();
            let output = self.kinds.fresh();
            if self
                .kinds
                .unify(&result, &Kind::arrow(input.clone(), output.clone()))
                .is_err()
            {
                return None;
            }
            result = output;
            let name = self.text_of(param);
            let var = TyVar {
                ty: Type::Var(name.clone()),
                name,
                kind: input,
            };
            self.cx.tyvars.push(var.clone());
            vars.push(var);
        }
        Some((vars, result))
    }

    pub(in crate::types) fn type_closure(
        &mut self,
        node: &Node,
        expected: &Kind,
        free: Free,
    ) -> Type {
        let mut parts: Vec<_> = node.nodes().collect();
        let Some(block) = parts.pop() else {
            return Type::Error;
        };
        let Some(body) = block.nodes().next() else {
            return Type::Error;
        };
        if !parts.iter().all(|p| simple_parameter(p)) || !supported(block) {
            self.unreduced(node, "this type-level callback");
            return Type::Error;
        }
        // Keep the bindings' lexical names inside the definition and apply the
        // actual types outside it; in local annotations the latter may be metas.
        let saved = self.cx.tyvars.clone();
        for var in &mut self.cx.tyvars {
            var.ty = Type::Var(var.name.clone());
        }
        let parameters = self.function_parameters(&parts, expected);
        let Some((params, result_kind)) = parameters else {
            self.cx.tyvars = saved;
            self.error(
                codes::T002,
                self.span(node),
                format!(
                    "a type-level callback needs a function kind, found {}",
                    self.kinds.resolve_deep(expected)
                ),
            );
            return Type::Error;
        };
        let capture_start = self.cx.tyvars.len();
        let body_free = if matches!(free, Free::Fresh) {
            Free::Quantify
        } else {
            free
        };
        let template = self.ty(body, &result_kind, body_free);
        let newly_bound = self.cx.tyvars.split_off(capture_start);
        self.cx.tyvars = saved;
        for mut var in newly_bound {
            if matches!(free, Free::Fresh) {
                var.ty = self.store.fresh_of(&var.kind);
            }
            self.cx.tyvars.push(var);
        }
        let captures: Vec<_> = self
            .cx
            .tyvars
            .iter()
            .enumerate()
            .filter(|(index, var)| {
                if params.iter().any(|p| p.name == var.name)
                    || self.cx.tyvars[index + 1..]
                        .iter()
                        .any(|v| v.name == var.name)
                {
                    return false;
                }
                let mut used = false;
                template.visit(&mut |t| used |= matches!(t, Type::Var(n) if n == &var.name));
                used
            })
            .map(|(_, v)| v.clone())
            .collect();
        let name = format!("TypeClosure${}", node.range().0);
        let formals = captures
            .iter()
            .chain(&params)
            .map(|p| p.name.clone())
            .collect();
        let kind = Kind::arrows(captures.iter().map(|p| p.kind.clone()), expected.clone());
        let kind = self.kinds.zonk(&kind, true);
        self.env.define_type(
            &name,
            TypeDef::of(
                kind,
                Form::TypeLet {
                    params: formals,
                    recursive: false,
                    body: Some(template),
                },
            ),
        );
        Type::apps(
            Type::con(&self.env.module, &name),
            captures.into_iter().map(|c| c.ty),
        )
    }
}
