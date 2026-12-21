//! A named type and the arguments applied to it: kinds of the arguments,
//! saturated aliases, and `Module Sig`.

use crate::diagnostics::codes;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::classes::capability::capability_class;
use crate::types::convert::Free;
use crate::types::env::{Form, ModuleRequirement, TypeDef};
use crate::types::kinds::Kind;
use crate::types::ty::Type;
use crate::types::type_let::{Stop, is_call, outer_calls};

impl Checker<'_> {
    /// A name or an application `F a b`, with its kind.
    #[allow(clippy::too_many_lines)]
    pub(super) fn applied(&mut self, node: &Node, children: &[&Node], free: Free) -> (Type, Kind) {
        let (head_node, args) = match node.kind {
            K::AppType => (children[0], &children[1..]),
            _ => (node, &[][..]),
        };
        let (head, mut kind) = if head_node.kind == K::NameType {
            match self.type_name(head_node, free) {
                Some(found) => found,
                None => return (Type::Error, Kind::Type),
            }
        } else {
            let kind = self.kinds.fresh();
            (self.ty(head_node, &kind, free), kind)
        };
        let first_class_module =
            matches!(&head, Type::Con { module, name } if module == "Prelude" && name == "Module");
        if let Type::Con { module, name } = &head
            && let Some(Form::Alias { params, .. }) =
                self.env.type_def(module, name).map(|d| &d.form)
            && params.len() > args.len()
            && !self.env.is_witness_manifest_alias(module, name)
        {
            let n = params.len();
            self.error(
                codes::T002,
                self.span(node),
                format!(
                    "type alias `{name}` needs {n} type argument(s), here it has {}",
                    args.len()
                ),
            );
            return (Type::Error, Kind::Type);
        }
        // Storage capability classes (`Send`, `Share`, `DeepImmutable`) range
        // over both `Type` and `ErrorRow` arguments (`#2363`); `Dup`/`Discard`
        // stay restricted to `Type`.
        if let Type::Con { module, name } = &head
            && args.len() == 1
            && capability_class(module, name).is_some()
        {
            let arg = args[0];
            let is_error_row_syntax = (arg.kind == K::RowType && arg.nodes().next().is_some())
                || arg.kind == K::UnionType
                || (arg.kind == K::NameType && arg.has_token(K::NoneKw));
            let expected_arg = if is_error_row_syntax {
                Kind::ErrorRow
            } else {
                self.kinds.fresh()
            };
            let arg_ty = self.ty(arg, &expected_arg, free);
            if arg_ty != Type::Error && matches!(expected_arg, Kind::Meta(_)) {
                self.capability_arg_kinds
                    .push((expected_arg, self.span(arg), self.text_of(arg)));
            }
            return (Type::app(head, arg_ty), Kind::Constraint);
        }
        // the arguments of a type-level function wait until it selects them
        let call = is_call(&head);
        // an alias over a call expands where it is applied, so that a call
        // that rejects the arguments is reported there
        let computed_alias = matches!(&head, Type::Con { module, name }
            if self.env.type_def(module, name).is_some_and(|d| matches!(&d.form,
                Form::Alias { body, opaque: false, .. } if body.contains(&mut is_call))));
        self.let_args += u32::from(call);
        let mut ty = head;
        for arg in args {
            let (param, result) = match self.kinds.resolve(&kind) {
                Kind::Arrow(p, r) | Kind::Fun(p, r) => (*p, *r),
                Kind::Meta(_) => {
                    let (p, r) = (self.kinds.fresh(), self.kinds.fresh());
                    let _ = self.kinds.unify(&kind, &Kind::arrow(p.clone(), r.clone()));
                    (p, r)
                }
                other => {
                    self.let_args -= u32::from(call);
                    let text = self.text_of(head_node);
                    self.error(
                        codes::T002,
                        self.span(arg),
                        format!("`{text}` has kind {other} and takes no more type arguments"),
                    );
                    return (Type::Error, Kind::Type);
                }
            };
            ty = Type::app(ty, self.ty(arg, &param, free));
            kind = result;
        }
        self.let_args -= u32::from(call);
        if call && self.let_args == 0 {
            ty = self.reduce_type(&ty, node);
        } else if computed_alias && self.let_args == 0 {
            match self.checked_index_head(&ty) {
                Ok(expanded) => ty = expanded,
                // a call that waits is checked again once it is known
                Err(Stop::Stuck) => {}
                Err(stop) => return (self.reduction_stopped(stop, node), kind),
            }
        }
        if (call || computed_alias) && self.let_args == 0 {
            // a call that waits here may reject what its unknowns become
            let span = self.span(node);
            let written = (is_call(&ty) || computed_alias).then(|| self.text_of(node));
            outer_calls(&ty, &mut |part| {
                let text = written.clone().filter(|_| part == &ty);
                self.indices.pending.push((part.clone(), span, text));
            });
        }
        if first_class_module {
            let (_, applied) = ty.spine();
            let static_parameterized = if let [signature] = &applied[..]
                && let Type::Con { module, name } = self.whnf(signature)
                && let Some(definition) = self.env.type_def(&module, &name)
            {
                match &definition.form {
                    Form::ModuleSignature { signature } => signature.has_parameterized(),
                    Form::ModuleContract { requirements } => requirements
                        .iter()
                        .any(|r| matches!(r, ModuleRequirement::Module { .. })),
                    _ => false,
                }
            } else {
                false
            };
            if static_parameterized {
                self.error(
                    codes::T068,
                    self.span(node),
                    "a static parameterized module or nested module cannot be carried by `Module Sig`; apply factories and flatten the runtime contract before packing",
                );
            }
            let (_, applied) = ty.spine();
            if let [signature] = &applied[..]
                && let Type::Con { module, name } = self.whnf(signature)
                && let Some(TypeDef {
                    form: Form::ModuleContract { requirements },
                    ..
                }) = self.env.type_def(&module, &name)
            {
                let abstract_names: Vec<String> = requirements
                    .iter()
                    .filter_map(|requirement| match requirement {
                        ModuleRequirement::Nominal {
                            name,
                            identity: None,
                            ..
                        } => Some(name.clone()),
                        _ => None,
                    })
                    .collect();
                for name in abstract_names {
                    self.error(
                        codes::T063,
                        self.span(node),
                        format!(
                            "`Module {}` cannot carry abstract class or service `{name}`; use a manifest identity in the contract",
                            self.text_of(args[0])
                        ),
                    );
                }
            }
        }
        (ty, kind)
    }
}
