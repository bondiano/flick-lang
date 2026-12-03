//! Application heads, argument kinds, and type-level reduction.

use super::{Checker, Free, K, Kind, Node, Type, codes};
use crate::types::env::{Form, ModuleRequirement, TypeDef};
use crate::types::row_functions::is_row_function;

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
        let expands_index = !self.indices.elaborating
            && (self.is_type_computation(&head)
                || matches!(&head, Type::Con {module, name} if self.env.type_def(module,name).is_some_and(|d| {
                    matches!(&d.form, Form::Alias {body, opaque: false,..} if body.contains(&mut |t| matches!(t,Type::Con {..}) && self.is_type_computation(t)))
                })));
        let mut ty = head;
        for arg in args {
            let (param, result) = match self.kinds.resolve(&kind) {
                Kind::Arrow(p, r) => (*p, *r),
                Kind::Meta(_) => {
                    let (p, r) = (self.kinds.fresh(), self.kinds.fresh());
                    let _ = self.kinds.unify(&kind, &Kind::arrow(p.clone(), r.clone()));
                    (p, r)
                }
                other => {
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
        if self.indices.elaborating
            && node.kind == K::AppType
            && is_row_function(ty.application_head())
        {
            // Alias skeletons can still be open while a definition is
            // converted. Check its record domain once declarations are final.
            self.indices.pending.push((ty.clone(), self.span(node)));
        }
        if expands_index {
            match self.checked_index_head(&ty) {
                Ok(result) => {
                    let span = self.span(node);
                    result.visit(&mut |part| {
                        if matches!(part, Type::App { .. })
                            && is_row_function(part.application_head())
                        {
                            self.indices.pending.push((part.clone(), span));
                        }
                    });
                    ty = result;
                }
                Err(message) => {
                    self.error(codes::T096, self.span(node), message);
                    return (Type::Error, kind);
                }
            }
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

include!("convert_names.rs");
