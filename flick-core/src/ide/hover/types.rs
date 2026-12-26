use std::fmt::Write;
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};

use super::{Ide, Source, as_written, kinds::enclosing_rigid_vars, tree};
use crate::ide::Target;
use crate::iface::Entity;
use crate::project::Analyzed;
use crate::resolve::module_syntax;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{
    EvalBudget, Form, ModuleSignature, Type, TypeDef, TypeQueryOptions, TypeQueryReport,
    TypeQueryStatus, builtins, evaluate_type_query, format_kind_scheme, lang, show_type,
};

impl Ide<'_> {
    #[inline(never)]
    pub(super) fn type_hover(
        &self,
        file: FileId,
        entity: &Entity,
        source: Option<&Source>,
        definition: Option<&TypeDef>,
        range: &mut (u32, u32),
    ) -> Option<String> {
        let local_alias = self
            .analysis
            .module(&entity.module)
            .is_some_and(|m| m.typing.aliases.contains_key(&entity.name));
        let public_alias = definition.is_some_and(|d| matches!(&d.form, Form::Alias { .. }));
        if (local_alias || public_alias)
            && let Some(source) = source
            && let Some(decl) = source.tree.nodes().find(|d| {
                d.kind == K::TypeDecl
                    && tree::name_of(d, K::Con, &source.text) == Some(entity.name.as_str())
            })
        {
            if source.target == Target::File(file)
                && decl.child_tokens().any(|t| (t.start, t.end) == *range)
            {
                range.1 = decl
                    .nodes()
                    .filter(|n| n.kind == K::TypeParam)
                    .last()
                    .map_or(range.1, |n| n.range().1);
            }
            return Some(as_written(decl, &source.text));
        }
        let definition = definition?;
        Some(match &definition.form {
            Form::Kind { .. } => source
                .and_then(|source| {
                    source
                        .tree
                        .nodes()
                        .find(|d| {
                            d.kind == K::KindDecl
                                && tree::name_of(d, K::Con, &source.text)
                                    == Some(entity.name.as_str())
                        })
                        .map(|decl| strip_lang_attrs(&as_written(decl, &source.text)))
                })
                .unwrap_or_else(|| format!("kind {}", entity.name)),
            Form::KindMember => format!("{} : {}", entity.name, definition.kind),
            Form::TypeLet {
                params, recursive, ..
            } => format_type_let_definition(entity, definition, params, *recursive, source),
            Form::Alias { params, body, .. } => {
                let params = params.iter().fold(String::new(), |mut acc, p| {
                    let _ = write!(acc, " {p}");
                    acc
                });
                format!("type alias {}{params} = {}", entity.name, show_type(body))
            }
            Form::Error => format!("type error {}", entity.name),
            Form::Service { .. } => format!("service {}", entity.name),
            Form::ModuleContract { .. } | Form::ModuleSignature { .. } => {
                if let Some(source) = source
                    && let Some(decl) = source.tree.nodes().find(|decl| {
                        decl.kind == K::ModuleTypeDecl
                            && tree::name_of(decl, K::Con, &source.text)
                                == Some(entity.name.as_str())
                    })
                {
                    return Some(as_written(decl, &source.text));
                }
                let signature = match &definition.form {
                    Form::ModuleContract { requirements } => ModuleSignature::Structure {
                        requirements: requirements.clone(),
                    }
                    .display(),
                    Form::ModuleSignature { signature } => signature.display(),
                    _ => unreachable!("module signature form"),
                };
                format!("type module {} =\n{signature}", entity.name)
            }
            _ => format!(
                "type {} : {}",
                entity.name,
                format_kind_scheme(&definition.kind)
            ),
        })
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn with_type_application_hover(
        &self,
        file: FileId,
        offset: u32,
        entity: &Entity,
        definition: Option<&TypeDef>,
        range: (u32, u32),
        mut base: String,
        budget: EvalBudget,
        cancelled: Option<&AtomicBool>,
    ) -> Option<String> {
        let Some(m) = self.module(file) else {
            return Some(base);
        };
        if !is_reducible_entity(entity, definition) {
            return Some(base);
        }
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        if is_declaration_header(&path, offset) {
            return Some(base);
        }
        let Some(app_node) = find_applied_node(&path, range, definition) else {
            return Some(base);
        };
        let raw = app_node.text(text);
        let app_src = raw.trim();
        if app_src.is_empty() {
            return Some(base);
        }
        let Some(report) = self.run_type_query(m, &path, app_src, budget, cancelled) else {
            return (!cancelled.is_some_and(|f| f.load(Ordering::Relaxed))).then_some(base);
        };
        if let Some(extra) = format_application_line(app_src, app_node.kind, &report) {
            let _ = write!(base, "\n\n{extra}");
        }
        Some(base)
    }

    #[inline(never)]
    fn run_type_query(
        &self,
        m: &Analyzed,
        path: &[&Node],
        expr_src: &str,
        budget: EvalBudget,
        cancelled: Option<&AtomicBool>,
    ) -> Option<TypeQueryReport> {
        let text = self.text(m.file);
        let syntax = module_syntax(&m.tree, text, m.file);
        let local_vars = enclosing_rigid_vars(self, m, path);
        let imported = |imp: &str| self.interface(imp).cloned();
        let opts = TypeQueryOptions {
            own_declarations: Some(&m.typing.declarations),
            local_vars: &local_vars,
            budget,
            cancelled,
            calls: 0,
        };
        let report = evaluate_type_query(
            expr_src,
            m.file,
            &m.name,
            &syntax,
            &imported,
            builtins(),
            &opts,
        )
        .ok()?;
        (report.status != TypeQueryStatus::Cancelled).then_some(report)
    }
}

fn format_type_let_definition(
    entity: &Entity,
    definition: &TypeDef,
    params: &[String],
    recursive: bool,
    source: Option<&Source>,
) -> String {
    let mut sig = None;
    let mut decl = None;
    if let Some(source) = source {
        for d in source.tree.nodes() {
            if tree::name_of(d, K::Con, &source.text) == Some(entity.name.as_str()) {
                if d.kind == K::KindSignature && sig.is_none() {
                    sig = Some(as_written(d, &source.text));
                } else if d.kind == K::TypeLetDecl && decl.is_none() {
                    decl = Some(as_written(d, &source.text));
                }
            }
        }
    }
    let mut out = sig.unwrap_or_else(|| {
        format!(
            "type {} : {}",
            entity.name,
            format_kind_scheme(&definition.kind)
        )
    });
    out.push('\n');
    if let Some(decl) = decl {
        out.push_str(&decl);
    } else {
        out.push_str(if recursive {
            "type let rec "
        } else {
            "type let "
        });
        out.push_str(&entity.name);
        for p in params {
            out.push(' ');
            out.push_str(p);
        }
    }
    out
}

fn is_reducible_entity(entity: &Entity, definition: Option<&TypeDef>) -> bool {
    if lang::table()
        .row_operation(&entity.module, &entity.name)
        .is_some()
    {
        return true;
    }
    match definition.map(|d| &d.form) {
        Some(Form::TypeLet { .. }) => true,
        Some(Form::Alias { body, .. }) => body.contains(&mut |t| matches!(t, Type::Index(_))),
        _ => false,
    }
}

fn is_declaration_header(path: &[&Node], offset: u32) -> bool {
    if path.iter().any(|n| {
        matches!(
            n.kind,
            K::KindSignature | K::ImportDecl | K::ModuleHeader | K::KindDecl
        )
    }) {
        return true;
    }
    if let Some(decl) = path.iter().find(|n| n.kind == K::TypeLetDecl) {
        let in_body = decl
            .nodes()
            .find(|n| n.kind == K::TypeBlock)
            .is_some_and(|b| b.range().0 <= offset && offset <= b.range().1);
        if !in_body {
            return true;
        }
    }
    false
}

fn find_applied_node<'a>(
    path: &[&'a Node],
    token_range: (u32, u32),
    definition: Option<&TypeDef>,
) -> Option<&'a Node> {
    let name_idx = path.iter().rposition(|n| {
        n.kind == K::NameType && n.range().0 <= token_range.0 && token_range.1 <= n.range().1
    })?;
    let name_node = path[name_idx];
    let is_pipe_rhs = |node: &Node, child: &Node| {
        node.kind == K::BinaryType
            && node.has_token(K::PipeGt)
            && node.nodes().nth(1).is_some_and(|rhs| ptr::eq(rhs, child))
    };
    if let Some(parent) = name_idx.checked_sub(1).and_then(|i| path.get(i)).copied() {
        if parent.kind == K::AppType && parent.nodes().next().is_some_and(|h| ptr::eq(h, name_node))
        {
            return Some(
                name_idx
                    .checked_sub(2)
                    .and_then(|i| path.get(i))
                    .copied()
                    .filter(|g| is_pipe_rhs(g, parent))
                    .unwrap_or(parent),
            );
        }
        if is_pipe_rhs(parent, name_node) {
            return Some(parent);
        }
    }
    matches!(
        definition.map(|d| &d.form),
        Some(Form::TypeLet { params, body, .. })
            if params.is_empty() && body.as_ref().is_some_and(|b| b.params.is_empty())
    )
    .then_some(name_node)
}

fn format_application_line(
    app_src: &str,
    node_kind: K,
    report: &TypeQueryReport,
) -> Option<String> {
    let mut out = collapse_ws(app_src);
    match &report.status {
        TypeQueryStatus::Plain if node_kind != K::NameType => {
            out.push_str(" : ");
            out.push_str(&report.kind_display);
        }
        TypeQueryStatus::Plain | TypeQueryStatus::Cancelled => return None,
        status => status.append_to(&mut out, false),
    }
    Some(out)
}

fn collapse_ws(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for part in s.split_whitespace() {
        if !out.is_empty() {
            out.push(' ');
        }
        out.push_str(part);
    }
    out
}

/// Strips internal `@lang <word>` annotations from built-in `kind` declarations.
pub(crate) fn strip_lang_attrs(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for line in text.lines() {
        if !line.trim_start().starts_with("@lang ") {
            if !out.is_empty() {
                out.push('\n');
            }
            out.push_str(line);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use crate::ide::tests::fixture_of;
    use crate::iface::Namespace;

    #[test]
    fn a_module_signature_hover_without_source_retains_dependent_names() {
        let fixture = fixture_of(&[(
            "src/App/Contracts.fl",
            "module App.Contracts exposing (Factory)\ntype module Input =\n  type Key\ntype module Output =\n  type Value\ntype module Factory = (K : Input) -> Output with type Value = K.Key\n",
        )]);
        let ide = fixture.ide();
        let module = ide.analysis.module("App.Contracts").expect("contracts");
        let factory = module
            .interface
            .find(Namespace::Type, "Factory")
            .expect("factory");
        let shown = ide
            .type_hover(
                module.file,
                &factory.entity,
                None,
                factory.definition.as_deref(),
                &mut (0, 0),
            )
            .expect("hover");
        assert!(shown.contains("type module Factory"), "{shown}");
        assert!(shown.contains("K.Key"), "{shown}");
        assert!(!shown.contains("$module:"), "{shown}");
    }
}
