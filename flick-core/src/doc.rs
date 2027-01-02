//! `flick doc`: a Markdown page per module from its interface, with the
//! `///` comments of its source. Types show their kinds and definitions,
//! values their full source types: `forall`, class constraints, service and
//! error rows, captures.

mod comments;
#[cfg(not(slim))]
pub mod json;

use std::collections::HashMap;
use std::fmt::Write;

#[cfg(feature = "native-project")]
pub use comments::{
    DocComment, DocLine, located_comments, located_member_docs, located_module_comment,
};
pub use comments::{
    DocDirectives, comments, format_for_display, leading_doc, member_docs, module_comment,
    parse_directives,
};
#[cfg(not(slim))]
pub use json::{
    CoverageGap, DOC_SCHEMA_VERSION, DocCatalog, DocClass, DocConstructor, DocEffects, DocField,
    DocFieldMode, DocInstance, DocKindMember, DocMethod, DocModule, DocModuleInput, DocOpClass,
    DocOperation, DocOwnership, DocPackage, DocService, DocSignature, DocType, DocTypeForm,
    DocTypeRef, DocValue, DocValueKind, catalog, check_coverage,
};

use crate::iface::{Decl, Export, Interface, Namespace};
use crate::source::FileId;
use crate::syntax;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{
    Form, Kind, ModuleNominalKind, ModuleRequirement, ModuleSignature, TypeDef, decl_param_names,
    format_markdown, show_signature, show_type,
};

/// The page of `interface`, its comments from `text`.
pub fn page(interface: &Interface, text: &str) -> String {
    let docs = comments(text);
    page_with_metadata(interface, text, &|export| {
        (docs.get(&export.entity.name).cloned(), None)
    })
}

/// Render the same public interface with declaration provenance supplied by the host.
/// The callback is asked only about exported top-level declarations, never private ones.
pub fn page_with_metadata(
    interface: &Interface,
    text: &str,
    metadata: &impl Fn(&Export) -> (Option<String>, Option<String>),
) -> String {
    let contracts = source_module_declarations(text, &interface.module);
    let parsed = (!text.is_empty()).then(|| syntax::parse(text, FileId::new(0)));
    let mut out = format!("# {}\n", interface.module);
    if let Some(comment) = module_comment(text) {
        let parsed = parse_directives(&comment);
        if !parsed.body.is_empty() {
            let _ = writeln!(out, "\n{}", parsed.body);
        }
    }
    let doc = |export: &Export, out: &mut String| {
        let (comment, source) = metadata(export);
        if let Some(url) = source {
            let _ = writeln!(out, "\n[Source]({url})");
        }
        if let Some(d) = comment {
            let parsed = parse_directives(&d);
            if !parsed.body.is_empty() {
                let _ = write!(out, "\n{}\n", parsed.body);
            }
        }
    };
    let types: Vec<&Export> = interface
        .exports
        .iter()
        .filter(|e| e.entity.namespace == Namespace::Type && e.parent.is_none())
        .collect();
    if !types.is_empty() {
        out.push_str("\n## Types\n");
    }
    for e in types {
        let name = &e.entity.name;
        let _ = write!(out, "\n### `{name}`\n");
        doc(e, &mut out);
        if let Some(def) = &e.definition {
            let _ = writeln!(out, "\nKind: `{}`", def.kind);
            if let Some(shown) = type_variance(interface, e, def, parsed.as_ref(), text) {
                let _ = writeln!(out, "\nVariance: {shown}");
            }
            if matches!(
                def.form,
                Form::ModuleContract { .. } | Form::ModuleSignature { .. }
            ) && e.entity.module == interface.module
                && let Some(declaration) = contracts.get(name.as_str())
            {
                let _ = writeln!(out, "\n```flick\n{declaration}\n```");
                match &def.form {
                    Form::ModuleSignature { signature } => {
                        expanded_signature(name, signature, &mut out);
                    }
                    Form::ModuleContract { requirements } => expanded_signature(
                        name,
                        &ModuleSignature::Structure {
                            requirements: requirements.clone(),
                        },
                        &mut out,
                    ),
                    _ => unreachable!("module contract declaration"),
                }
            } else {
                definition(interface, e, &def.form, &mut out);
            }
        }
    }
    let values: Vec<&Export> = interface
        .exports
        .iter()
        .filter(|e| {
            e.entity.namespace == Namespace::Value
                && e.parent.is_none()
                && !e.entity.name.contains('$')
        })
        .collect();
    if !values.is_empty() {
        out.push_str("\n## Values\n");
    }
    for e in values {
        let name = &e.entity.name;
        let ty = e
            .scheme
            .as_ref()
            .map_or_else(|| "?".to_owned(), show_signature);
        let _ = write!(out, "\n### `{name}`\n\n```flick\n{name} : {ty}\n```\n");
        if let Some(reason) = &e.blocked {
            let _ = writeln!(out, "\nBlocked: {reason}");
        }
        let implementation = format!("{name}$server");
        if interface
            .exports
            .iter()
            .any(|x| x.entity.name == implementation)
        {
            let _ = writeln!(
                out,
                "\nServer function: a public endpoint, `POST /_flick/fn`. Anyone who reaches \
                 the server can call it with any payload, so it checks who calls itself."
            );
        }
        doc(e, &mut out);
    }
    out
}

pub(super) fn type_variance(
    interface: &Interface,
    export: &Export,
    def: &TypeDef,
    parsed: Option<&syntax::Parse>,
    text: &str,
) -> Option<String> {
    if def.variance.is_empty() {
        return None;
    }
    let names = match &def.form {
        Form::Class { params, .. } => Some(params.clone()),
        _ if export.entity.module == interface.module => {
            parsed.and_then(|p| decl_param_names(&p.tree, text, &export.entity.name))
        }
        _ => None,
    };
    format_markdown(names.as_deref(), &def.variance)
}

fn expanded_signature(name: &str, signature: &ModuleSignature, out: &mut String) {
    let _ = writeln!(
        out,
        "\nExpanded module signature:\n\n```text\n{name} : {}\n```",
        signature.display()
    );
}

/// A contract's dictionary or proof requirement, as its source writes it.
fn evidence_line(requirement: &ModuleRequirement) -> String {
    match requirement {
        ModuleRequirement::Dictionary { head, from } => {
            format!("  instance {} from {from}", show_type(head))
        }
        ModuleRequirement::Proof { name, head, from } => {
            format!(
                "  proof {name} where lawful {} from {from}",
                show_type(head)
            )
        }
        _ => String::new(),
    }
}

fn module_contract(name: &str, requirements: &[ModuleRequirement], out: &mut String) {
    if requirements.iter().any(|r| {
        matches!(
            r,
            ModuleRequirement::Module { .. } | ModuleRequirement::Kind { .. }
        )
    }) {
        let signature = ModuleSignature::Structure {
            requirements: requirements.to_vec(),
        };
        expanded_signature(name, &signature, out);
        return;
    }
    let mut lines = Vec::new();
    for requirement in requirements {
        lines.push(match requirement {
            ModuleRequirement::Kind { .. } | ModuleRequirement::Module { .. } => {
                unreachable!("structured signature descriptions are rendered above")
            }
            ModuleRequirement::Type {
                name,
                params,
                manifest,
                ..
            } => {
                let params = params
                    .iter()
                    .map(|p| p.name.as_str())
                    .collect::<Vec<_>>()
                    .join(" ");
                let head = if params.is_empty() {
                    name.clone()
                } else {
                    format!("{name} {params}")
                };
                manifest.as_ref().map_or_else(
                    || format!("  type {head}"),
                    |ty| format!("  type {head} = {}", show_type(ty)),
                )
            }
            ModuleRequirement::Value { name, ty } => {
                format!("  {name} : {}", show_signature(ty))
            }
            ModuleRequirement::Nominal {
                name,
                category,
                identity,
                definition,
                methods,
            } => {
                let keyword = match category {
                    ModuleNominalKind::Class => "class",
                    ModuleNominalKind::Service => "service",
                };
                if let Some(e) = identity {
                    format!("  {keyword} {name} = {}.{}", e.module, e.name)
                } else if let Some(def) = definition {
                    let (params, members) = match &def.form {
                        Form::Class { params, .. } => (
                            params.as_slice(),
                            methods
                                .iter()
                                .map(|(n, ty)| format!("    {n} : {}", show_signature(ty)))
                                .collect::<Vec<_>>(),
                        ),
                        Form::Service {
                            params, operations, ..
                        } => (
                            params.as_slice(),
                            operations
                                .iter()
                                .map(|op| format!("    {} : {}", op.name, show_signature(&op.ty)))
                                .collect::<Vec<_>>(),
                        ),
                        _ => (&[][..], Vec::new()),
                    };
                    let suffix = if params.is_empty() {
                        String::new()
                    } else {
                        format!(" {}", params.join(" "))
                    };
                    if members.is_empty() {
                        format!("  {keyword} {name}{suffix}")
                    } else {
                        format!("  {keyword} {name}{suffix} =\n{}", members.join("\n"))
                    }
                } else {
                    format!("  {keyword} {name}")
                }
            }
            evidence @ (ModuleRequirement::Dictionary { .. } | ModuleRequirement::Proof { .. }) => {
                evidence_line(evidence)
            }
        });
    }
    let _ = writeln!(
        out,
        "\n```flick\ntype module {name} =\n{}\n```",
        lines.join("\n")
    );
}

/// A kind constructor is applied to one payload per arrow in its checked kind.
fn kind_member(name: &str, mut kind: &Kind) -> String {
    let mut rendered = name.to_owned();
    while let Kind::Arrow(payload, result) = kind {
        let _ = write!(rendered, " {}", payload.atom());
        kind = result;
    }
    rendered
}

pub(super) fn kind_declaration(
    interface: &Interface,
    name: &str,
    params: &[(String, bool)],
    members: &[String],
    own_member: Option<&Kind>,
) -> String {
    let mut declaration = format!("kind {name}");
    for (param, _) in params {
        let _ = write!(declaration, " {param}");
    }
    let mut exported: HashMap<_, _> = interface
        .members(name)
        .filter_map(|m| Some((m.entity.name.as_str(), &m.definition.as_ref()?.kind)))
        .collect();
    if let Some(kind) = own_member {
        exported.insert(name, kind);
    }
    let variants: Vec<_> = members
        .iter()
        .filter_map(|m| exported.get(m.as_str()).map(|kind| kind_member(m, kind)))
        .collect();
    format!("{declaration} = {}", variants.join(" | "))
}

fn definition(interface: &Interface, e: &Export, form: &Form, out: &mut String) {
    let name = &e.entity.name;
    match form {
        Form::ModuleContract { requirements } => module_contract(name, requirements, out),
        Form::ModuleSignature { signature } => expanded_signature(name, signature, out),
        Form::Alias { params, body, .. } => {
            let params: String = params.iter().fold(String::new(), |mut acc, p| {
                let _ = write!(acc, " {p}");
                acc
            });
            let _ = writeln!(
                out,
                "\n```flick\ntype alias {name}{params} = {}\n```",
                show_type(body)
            );
        }
        Form::Adt { .. } | Form::Error => {
            let constructors: Vec<String> = interface
                .members(name)
                .filter(|m| m.entity.namespace == Namespace::Constructor)
                .map(|m| {
                    let ty = m.scheme.as_ref().map_or_else(String::new, show_signature);
                    format!("{} : {ty}", m.entity.name)
                })
                .collect();
            if constructors.is_empty() {
                out.push_str("\nOpaque: its constructors are not exported.\n");
            } else {
                let _ = writeln!(out, "\n```flick\n{}\n```", constructors.join("\n"));
            }
        }
        Form::Service { operations, .. } => {
            let ops: Vec<String> = operations
                .iter()
                .map(|o| format!("  {} : {}", o.name, show_signature(&o.ty)))
                .collect();
            let _ = writeln!(out, "\n```flick\nservice {name} =\n{}\n```", ops.join("\n"));
        }
        Form::Class {
            params,
            supers,
            methods,
            ..
        } => {
            let context: Vec<String> = supers.iter().map(show_type).collect();
            let context = if context.is_empty() {
                String::new()
            } else {
                format!("({}) => ", context.join(", "))
            };
            let methods: Vec<String> = methods
                .iter()
                .map(|m| {
                    let ty = interface
                        .exports
                        .iter()
                        .find(|x| x.entity.name == *m && x.parent.as_deref() == Some(name))
                        .and_then(|x| x.scheme.as_ref())
                        .map_or_else(String::new, show_signature);
                    format!("  {m} : {ty}")
                })
                .collect();
            let _ = writeln!(
                out,
                "\n```flick\nclass {context}{name} {} =\n{}\n```",
                params.join(" "),
                methods.join("\n")
            );
        }
        Form::Kind {
            params,
            members,
            member,
        } => {
            let declaration = kind_declaration(interface, name, params, members, member.as_ref());
            let _ = writeln!(out, "\n```flick\n{declaration}\n```");
        }
        Form::Nominal { .. } | Form::KindMember | Form::TypeLet { .. } => {
            if e.decl == Decl::Opaque {
                out.push_str("\nOpaque.\n");
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::ir::tests::check_text;
    use crate::source::FileId;
    use crate::syntax;

    #[test]
    fn kind_member_payloads_are_rendered_from_the_interface() {
        let source = "module App.Index exposing (Index(..))\nkind Index k = End | Index k | More Symbol (Index k)\n";
        let (_, interface) = check_text("App.Index", source).expect("checked kind");
        let page = super::page(&interface, "");
        assert!(
            page.contains("\nkind Index k = End | Index k | More Symbol (Index k)\n"),
            "{page}"
        );
    }

    #[test]
    fn exported_contract_aliases_document_members_of_private_source_signatures() {
        let source = "module Contracts exposing (Public)\ntype module Hidden =\n  seed : Int\ntype module Public = Hidden\n";
        let (_, interface) = check_text("Contracts", source).expect("checks");
        let page = super::page(&interface, source);
        assert!(page.contains("type module Public = Hidden"), "{page}");
        assert!(page.contains("seed : Int"), "{page}");
    }
    #[test]
    fn module_signature_documentation_preserves_valid_source_declarations() {
        let source = "module App.Contracts exposing (..)\ntype module Input =\n  seed : Int\ntype module Output =\n  answer : Int\ntype module Factory = (K : Input) -> Output\ntype module Namespace =\n  module Make : Factory\n";
        let (_, interface) = check_text("App.Contracts", source).expect("checks");
        let page = super::page(&interface, source);
        assert!(
            page.contains("type module Factory = (K : Input) -> Output"),
            "{page}"
        );
        for block in page.split("```flick\n").skip(1) {
            let code = block.split("```").next().expect("code fence");
            let parsed = syntax::parse(code, FileId::new(0));
            assert!(
                parsed.diagnostics.is_empty(),
                "{code}: {:?}",
                parsed.diagnostics
            );
        }
        let without_source = super::page(&interface, "");
        assert!(
            without_source.contains("Expanded module signature"),
            "{without_source}"
        );
        assert!(without_source.contains("```text\n"), "{without_source}");
    }
}

include!("doc/module_source.rs");
