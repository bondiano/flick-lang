//! Checking and lowering for REPL-only `let! <pattern> = <expr>` phrases.

use std::collections::{BTreeSet, HashSet};
use std::path::Path;

use super::analysis::{TaskInfo, inspect_task};
use super::errors::collect_def_spans;
use super::phrase_log::SessionPhraseKind;
use super::render::{Layout, Name, Space};
use super::{Accepted, Session};

use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::Namespace;
use crate::resolve::declarations;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;

const LET_BANG_UNWRAP: &str = "__repl_let_bang_unwrap";
const LET_BANG_RHS: &str = "__repl_let_bang_rhs";
const LET_BANG_VAL: &str = "__repl_let_bang_val";

/// Execution metadata for a REPL `let! <pattern> = <expr>` phrase.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LetBang {
    /// Local binding name of the RHS expression (`__repl_let_bang_rhs`).
    pub rhs_binding: String,
    /// Local binding name receiving the evaluated/awaited pure value (`__repl_let_bang_val`).
    pub val_binding: String,
    /// Local names bound by `<pattern>`, in declaration order.
    pub binders: Vec<String>,
}

struct LetBangParts {
    pat_start: usize,
    pat_end: usize,
    body_start: usize,
    body_end: usize,
    binders: Vec<String>,
}

/// Returns `true` when `decl` is a `let! <pattern> = <expr>` declaration.
pub(super) fn is_let_bang_decl(node: &Node) -> bool {
    node.kind == K::LetDecl && node.has_token(K::Bang)
}

/// Returns `true` when `tree` contains any top-level `let!` declaration.
pub(super) fn has_top_let_bang(tree: &Node) -> bool {
    tree.nodes().any(is_let_bang_decl)
}

/// Returns `true` for internal generated bindings used by REPL lowering.
pub(super) fn is_internal_binding(name: &str) -> bool {
    name.starts_with("__repl_")
}

/// Returns `true` for internal REPL bindings or compiler-synthesized `$` companions
/// (such as `T$schema`, `Port$parse`, `$test_*`) that must not appear in user scope
/// listings or generated `exposing (...)` clauses.
pub(super) fn is_hidden_binding(name: &str) -> bool {
    is_internal_binding(name) || name.contains('$')
}

impl Session {
    pub(super) fn enter_let_bang(
        &mut self,
        module: String,
        path: &Path,
        file: FileId,
        input: &str,
        tree: &Node,
    ) -> Result<Accepted<'_>, Vec<Diagnostic>> {
        let parts = self.extract_let_bang_parts(file, input, tree)?;
        let rhs_src = &input[parts.body_start..parts.body_end];
        let (head, shadowed) = self.let_bang_context(&module, &parts.binders, rhs_src, file);
        let (wrap_in_task, task_info) = self.probe_let_bang_rhs(
            &module,
            path,
            file,
            &head,
            input,
            parts.body_start,
            parts.body_end,
            &shadowed,
        )?;
        let (is_task, ok_type, err_type, effects, all_effects) = match task_info {
            Some(info) => (
                true,
                Some(info.ok_type),
                info.err_type,
                info.effects,
                info.all_effects,
            ),
            None => (false, None, None, Vec::new(), Vec::new()),
        };

        let full_layout = Layout::let_bang_module(
            &head,
            LET_BANG_UNWRAP,
            LET_BANG_RHS,
            LET_BANG_VAL,
            input,
            parts.pat_start,
            parts.pat_end,
            parts.body_start,
            parts.body_end,
            &shadowed,
            wrap_in_task,
            is_task,
        );
        let (layout, diagnostics, compilation) = self.check_and_sign(path, full_layout);
        let mut placed = self.place(diagnostics, path, &layout, file);
        self.attach_definition_labels(&mut placed, input, file, false);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            self.files.remove(path);
            self.record_failed(input, file, &placed);
            return Err(placed);
        }

        let value_type = if is_task {
            ok_type.clone()
        } else {
            Self::binding_scheme(&compilation, &module, LET_BANG_VAL)
        };

        let def_spans = collect_def_spans(tree, input, file, false);
        let log_module = module.clone();
        self.commit_phrase(
            path,
            module,
            file,
            &layout,
            &[],
            &compilation,
            &[],
            Vec::new(),
            def_spans,
        );
        let fallback_ty = if is_task {
            ok_type.as_ref().or(value_type.as_ref())
        } else {
            value_type.as_ref()
        };
        let committed = self.phrases.last().expect("the let! phrase just entered");
        let snapshots = Self::build_let_bang_snapshots(
            &log_module,
            &committed.names,
            &parts.binders,
            fallback_ty,
        );
        self.push_phrase_log(
            log_module,
            SessionPhraseKind::LetBang,
            input.to_owned(),
            snapshots,
        );
        Ok(Accepted {
            phrase: self.phrases.last().expect("the let! phrase just entered"),
            compilation,
            diagnostics: placed,
            expression: false,
            value_type,
            effects,
            all_effects,
            is_task,
            ok_type,
            err_type,
            show_fn: None,
            let_bang: Some(LetBang {
                rhs_binding: LET_BANG_RHS.to_owned(),
                val_binding: LET_BANG_VAL.to_owned(),
                binders: parts.binders,
            }),
        })
    }

    fn extract_let_bang_parts(
        &self,
        file: FileId,
        input: &str,
        tree: &Node,
    ) -> Result<LetBangParts, Vec<Diagnostic>> {
        let top_nodes: Vec<&Node> = tree.nodes().collect();
        if top_nodes.len() != 1 || !is_let_bang_decl(top_nodes[0]) {
            return Err(vec![self.input_error(
                file,
                "`let!` must be entered as a single REPL phrase".to_owned(),
            )]);
        }
        let decl = top_nodes[0];
        let Some(bang) = decl.child_tokens().find(|t| t.kind == K::Bang) else {
            return Err(vec![
                self.input_error(file, "malformed `let!` phrase".to_owned()),
            ]);
        };
        let Some(eq) = decl.child_tokens().find(|t| t.kind == K::Eq) else {
            return Err(vec![
                self.input_error(file, "expected `=` in `let!` phrase".to_owned()),
            ]);
        };
        let Some(body) = decl.nodes().find(|n| n.kind == K::Block) else {
            return Err(vec![self.input_error(
                file,
                "expected an expression after `=` in `let!` phrase".to_owned(),
            )]);
        };

        let between = &input[bang.end as usize..eq.start as usize];
        let pat_slice = between.trim();
        let pat_start = between
            .find(pat_slice)
            .map_or(bang.end as usize, |rel| bang.end as usize + rel);
        let pat_end = pat_start + pat_slice.len();
        let (body_start, body_end) = body.range();
        let binders = declarations(tree, input, file)
            .into_iter()
            .filter(|d| d.namespace == Namespace::Value)
            .map(|d| d.name)
            .collect();
        Ok(LetBangParts {
            pat_start,
            pat_end,
            body_start: body_start as usize,
            body_end: body_end as usize,
            binders,
        })
    }

    fn let_bang_context(
        &self,
        module: &str,
        binders: &[String],
        rhs_src: &str,
        file: FileId,
    ) -> (String, Vec<(String, String)>) {
        let mut own: BTreeSet<Name> = BTreeSet::new();
        for name in binders {
            own.insert((Space::Value, name.clone()));
        }
        own.insert((Space::Value, LET_BANG_UNWRAP.to_owned()));
        own.insert((Space::Value, LET_BANG_RHS.to_owned()));
        own.insert((Space::Value, LET_BANG_VAL.to_owned()));

        let head = format!(
            "module {module} exposing (..)\n{}",
            self.scope_imports(&own, &[])
        );

        let rhs_idents: HashSet<&str> = lex(rhs_src, file)
            .0
            .into_iter()
            .filter(|t| t.kind == K::Ident)
            .map(|t| &rhs_src[t.start as usize..t.end as usize])
            .collect();

        let mut shadowed = Vec::new();
        for name in binders {
            if !rhs_idents.contains(name.as_str()) {
                continue;
            }
            if let Some((_, prev_mod)) = self.scope.names.get(&(Space::Value, name.clone())) {
                let qualifier = self
                    .scope
                    .modules
                    .get(prev_mod)
                    .and_then(|alias| alias.as_deref())
                    .unwrap_or(prev_mod.as_str());
                shadowed.push((name.clone(), qualifier.to_owned()));
            }
        }
        (head, shadowed)
    }

    #[expect(clippy::too_many_arguments, reason = "RHS probe parameters")]
    fn probe_let_bang_rhs(
        &mut self,
        module: &str,
        path: &Path,
        file: FileId,
        head: &str,
        input: &str,
        body_start: usize,
        body_end: usize,
        shadowed: &[(String, String)],
    ) -> Result<(bool, Option<TaskInfo>), Vec<Diagnostic>> {
        let mut wrap_in_task = false;
        let rhs_layout = Layout::let_bang_rhs(
            head,
            LET_BANG_RHS,
            input,
            body_start,
            body_end,
            shadowed,
            false,
        );
        let (mut probe_layout, mut probe_diags, mut probe_comp) =
            self.check_and_sign(path, rhs_layout);
        if self.has_pure_init_error(path, &probe_diags) {
            wrap_in_task = true;
            let task_rhs_layout = Layout::let_bang_rhs(
                head,
                LET_BANG_RHS,
                input,
                body_start,
                body_end,
                shadowed,
                true,
            );
            (probe_layout, probe_diags, probe_comp) = self.check_and_sign(path, task_rhs_layout);
        }
        let mut placed_probe = self.place(probe_diags, path, &probe_layout, file);
        self.attach_definition_labels(&mut placed_probe, input, file, false);
        if placed_probe.iter().any(|d| d.severity == Severity::Error) {
            self.files.remove(path);
            self.record_failed(input, file, &placed_probe);
            return Err(placed_probe);
        }
        let rhs_scheme = Self::binding_scheme(&probe_comp, module, LET_BANG_RHS);
        let task_info = rhs_scheme
            .as_ref()
            .and_then(|ty| inspect_task(ty, &self.handled_effects, &self.provided_services));
        Ok((wrap_in_task, task_info))
    }
}
