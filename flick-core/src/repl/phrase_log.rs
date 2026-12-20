//! Structured session phrase log and lost-binding tracking (`#1016`).
//!
//! Records every committed phrase with its kind (`Import`, `Declaration`,
//! `LetBang`, `Expression`, `Handle`, `Provide`), caches plain-data `let!`
//! snapshots, and tracks non-data `let!` bindings marked lost after a backend
//! switch, `:restart`, or automatic crash recovery so they remain visible to
//! `:t`, `:i`, and completion while failing at use with a `:rerun <N>` hint.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use flick_ir::{Dict, Expr, ExprKind, Item, ItemKind, Module};

use super::Session;
use super::let_bang::is_internal_binding;
use super::value::PrintableValue;
use crate::diagnostics::Diagnostic;
use crate::iface::{Export, Namespace};
use crate::project::Compilation;
use crate::resolve::{Import, declarations};
use crate::sort::sort_dyn;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::types::{Type, show_type};

/// Structural kind of a committed REPL phrase in [`Session::phrase_log`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SessionPhraseKind {
    /// Phrase consisting solely of `import` declarations.
    Import,
    /// Pure top-level declaration phrase (`let`, `type`, `class`, `instance`, `effect`, `service`, `foreign`).
    Declaration,
    /// Effectful `let! <pattern> = <expr>` binding phrase.
    LetBang,
    /// Evaluated expression bound to `it`.
    Expression,
    /// Session-wide `:handle <expr>` handler installation.
    Handle,
    /// Session-wide `:provide <expr>` layer installation.
    Provide,
    /// Live in-place `:redef` or hotswap redefinition of an existing binding.
    Redef,
}

/// Snapshot of one binder introduced by a committed `let!` phrase.
#[derive(Debug, Clone)]
pub struct LetBangSnapshot {
    pub name: String,
    pub ty: Option<Type>,
    pub display_type: String,
    pub value: Option<PrintableValue>,
}

/// One committed entry in the session's chronological phrase log.
#[derive(Debug, Clone)]
pub struct LoggedPhrase {
    /// 1-based phrase number matching `<repl:N>` and `:rerun <N>`.
    pub id: usize,
    /// Internal phrase module name (`Repl.P<n>`).
    pub module: String,
    pub kind: SessionPhraseKind,
    pub source: String,
    /// Non-empty for `LetBang` phrases with value binders.
    pub let_bang_binders: Vec<LetBangSnapshot>,
}

/// Metadata for a binding kept in the type environment for `:t`/completion
/// after a restart or backend switch because its runtime value could not be
/// serialized as plain data.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LostBinding {
    pub name: String,
    /// 1-based phrase number to pass to `:rerun <N>` to recreate this binding.
    pub phrase_id: usize,
    /// Human-readable reason the value was not restored (e.g. `"a mutable Ref"`).
    pub reason: String,
    /// Original lost `let!` binding name when this binding is transitively tainted.
    pub origin_name: Option<String>,
    /// Original lost `let!` phrase number when this binding is transitively tainted.
    pub origin_phrase_id: Option<usize>,
}

impl LostBinding {
    /// Formats the user-facing diagnostic emitted when a phrase references this lost binding.
    #[must_use]
    pub fn diagnostic_message(&self) -> String {
        if let (Some(origin), Some(origin_id)) = (&self.origin_name, self.origin_phrase_id) {
            format!(
                "binding `{}` depends on lost binding `{origin}` (from phrase {origin_id}: {}); \
                 run `:rerun {origin_id}` to recreate `{origin}` and `:rerun {}` to redefine `{}`",
                self.name, self.reason, self.phrase_id, self.name
            )
        } else {
            format!(
                "binding `{}` was lost on session restart/switch ({}); \
                 run `:rerun {}` to recreate it",
                self.name, self.reason, self.phrase_id
            )
        }
    }
}

/// Classifies a non-expression, non-`let!` phrase as [`SessionPhraseKind::Import`]
/// when it contains only `import` statements, or [`SessionPhraseKind::Declaration`]
/// otherwise.
pub(super) fn classify_declaration_kind(
    tree: &Node,
    input: &str,
    file: FileId,
    imports: &[Import],
) -> SessionPhraseKind {
    if !imports.is_empty() && declarations(tree, input, file).is_empty() {
        SessionPhraseKind::Import
    } else {
        SessionPhraseKind::Declaration
    }
}

impl Session {
    /// Chronological log of all committed phrases in this session.
    #[must_use]
    pub fn phrase_log(&self) -> &[LoggedPhrase] {
        &self.phrase_log
    }

    /// Looks up a committed phrase by its 1-based phrase number.
    #[must_use]
    pub fn phrase_by_id(&self, id: usize) -> Option<&LoggedPhrase> {
        self.phrase_log.iter().find(|entry| entry.id == id)
    }

    /// Active bindings currently marked lost after a restart or backend switch.
    #[must_use]
    pub fn lost_bindings(&self) -> &BTreeMap<String, LostBinding> {
        &self.lost_bindings
    }

    /// Phrase modules checked into the type environment only for lost/tainted
    /// bindings (never executed on the runtime backend).
    #[must_use]
    pub fn lost_only_modules(&self) -> &BTreeSet<String> {
        &self.lost_only_modules
    }

    /// Updates cached runtime snapshots for the binders of a committed `let!` module.
    pub fn set_let_bang_snapshots(
        &mut self,
        module: &str,
        values: Vec<(String, Option<PrintableValue>)>,
    ) {
        let Some(entry) = self
            .phrase_log
            .iter_mut()
            .rev()
            .find(|e| e.module == module && e.kind == SessionPhraseKind::LetBang)
        else {
            return;
        };
        for (name, val) in values {
            if let Some(binder) = entry.let_bang_binders.iter_mut().find(|b| b.name == name) {
                binder.value = val;
            }
        }
    }

    /// Purely typechecks a lost `let!` phrase into the session environment
    /// without executing it on any runtime, preserving `:t`, `:i`, and
    /// completion while marking every binder lost with a `:rerun <N>` hint.
    ///
    /// # Errors
    /// Returns compiler diagnostics if `source` fails to parse or typecheck in
    /// the current session environment.
    pub fn enter_lost_let_bang(
        &mut self,
        original_phrase_id: usize,
        source: &str,
        reasons: &BTreeMap<String, String>,
    ) -> Result<Vec<String>, Vec<Diagnostic>> {
        let accepted = self.enter(source)?;
        let module = accepted.phrase.module.clone();
        let binders = accepted
            .let_bang
            .as_ref()
            .map_or_else(Vec::new, |plan| plan.binders.clone());
        self.lost_only_modules.insert(module.clone());
        for name in &binders {
            let reason = reasons
                .get(name)
                .cloned()
                .unwrap_or_else(|| "non-serializable value".to_owned());
            let lost = LostBinding {
                name: name.clone(),
                phrase_id: original_phrase_id,
                reason,
                origin_name: None,
                origin_phrase_id: None,
            };
            self.lost_modules
                .insert((module.clone(), name.clone()), lost.clone());
            self.lost_bindings.insert(name.clone(), lost);
        }
        Ok(binders)
    }

    /// Purely typechecks a declaration that transitively depends on a lost
    /// binding so `:t`, `:i`, and completion remain intact while any runtime
    /// use of its value exports fails with an actionable `:rerun` diagnostic.
    ///
    /// # Errors
    /// Returns compiler diagnostics if `source` fails to parse or typecheck in
    /// the current session environment.
    pub fn enter_lost_declaration(
        &mut self,
        original_phrase_id: usize,
        source: &str,
        root_lost: &LostBinding,
    ) -> Result<Vec<String>, Vec<Diagnostic>> {
        let accepted = self.enter(source)?;
        let module = accepted.phrase.module.clone();
        let exported: Vec<String> = accepted
            .phrase
            .names
            .iter()
            .filter(|e| {
                e.entity.module == module
                    && e.entity.namespace == Namespace::Value
                    && !is_internal_binding(&e.entity.name)
            })
            .map(|e| e.entity.name.clone())
            .collect();
        self.lost_only_modules.insert(module.clone());
        let origin_name = root_lost
            .origin_name
            .clone()
            .unwrap_or_else(|| root_lost.name.clone());
        let origin_phrase_id = root_lost.origin_phrase_id.unwrap_or(root_lost.phrase_id);
        for name in &exported {
            let lost = LostBinding {
                name: name.clone(),
                phrase_id: original_phrase_id,
                reason: root_lost.reason.clone(),
                origin_name: Some(origin_name.clone()),
                origin_phrase_id: Some(origin_phrase_id),
            };
            self.lost_modules
                .insert((module.clone(), name.clone()), lost.clone());
            self.lost_bindings.insert(name.clone(), lost);
        }
        Ok(exported)
    }

    /// Returns the first [`LostBinding`] referenced directly or transitively by
    /// `root_module` in `compilation`, if any.
    #[must_use]
    pub fn check_uses_lost_binding(
        &self,
        compilation: &Compilation,
        root_module: &str,
    ) -> Option<LostBinding> {
        if self.lost_modules.is_empty() {
            return None;
        }
        let modules: HashMap<&str, &Module> = compilation
            .modules
            .iter()
            .filter(|m| m.name == root_module || m.name.starts_with("Repl.P"))
            .map(|m| (m.name.as_str(), m.ir.as_ref()))
            .collect();
        let root_ir = modules.get(root_module)?;

        let mut visited: HashSet<(String, String)> = HashSet::new();
        let mut queue: VecDeque<(String, String)> = VecDeque::new();
        let mut initial_refs = HashSet::new();
        for item in &root_ir.items {
            item.each_body(&mut |expr| collect_expr_refs(expr, &mut initial_refs));
        }
        let mut initial_targets: Vec<(String, String)> = initial_refs.into_iter().collect();
        sort_dyn(&mut initial_targets, &mut Ord::cmp);
        for target in initial_targets {
            if let Some(lost) = self.lost_modules.get(&target) {
                return Some(lost.clone());
            }
            if visited.insert(target.clone()) {
                queue.push_back(target);
            }
        }

        while let Some((mod_name, item_name)) = queue.pop_front() {
            let Some(ir_mod) = modules.get(mod_name.as_str()) else {
                continue;
            };
            let mut next_refs = HashSet::new();
            for item in &ir_mod.items {
                if item_matches_name(item, &item_name) {
                    item.each_body(&mut |expr| collect_expr_refs(expr, &mut next_refs));
                }
            }
            let mut next_targets: Vec<(String, String)> = next_refs.into_iter().collect();
            sort_dyn(&mut next_targets, &mut Ord::cmp);
            for target in next_targets {
                if let Some(lost) = self.lost_modules.get(&target) {
                    return Some(lost.clone());
                }
                if visited.insert(target.clone()) {
                    queue.push_back(target);
                }
            }
        }
        None
    }

    pub(super) fn push_phrase_log(
        &mut self,
        module: String,
        kind: SessionPhraseKind,
        source: String,
        let_bang_binders: Vec<LetBangSnapshot>,
    ) {
        let id = self.phrases.len();
        self.phrase_log.push(LoggedPhrase {
            id,
            module,
            kind,
            source,
            let_bang_binders,
        });
    }

    pub(super) fn build_let_bang_snapshots(
        module: &str,
        names: &[Export],
        binder_names: &[String],
        fallback_ty: Option<&Type>,
    ) -> Vec<LetBangSnapshot> {
        binder_names
            .iter()
            .map(|name| {
                let ty = names
                    .iter()
                    .find(|e| {
                        e.entity.module == module
                            && e.entity.namespace == Namespace::Value
                            && e.entity.name == *name
                    })
                    .and_then(|e| e.scheme.clone())
                    .or_else(|| {
                        if binder_names.len() == 1 {
                            fallback_ty.cloned()
                        } else {
                            None
                        }
                    });
                let display_type = ty.as_ref().map_or_else(|| "unknown".to_owned(), show_type);
                LetBangSnapshot {
                    name: name.clone(),
                    ty,
                    display_type,
                    value: None,
                }
            })
            .collect()
    }
}

fn item_matches_name(item: &Item, target: &str) -> bool {
    match &item.kind {
        ItemKind::Value { name, .. } => name == target,
        ItemKind::Instance { info, .. } => info.name == target,
        ItemKind::Foreign(f) => f.name == target,
        ItemKind::Destructure { pattern, .. } => pat_binds(pattern, target),
        ItemKind::Constructor(_) | ItemKind::Service { .. } => false,
    }
}

fn pat_binds(pat: &flick_ir::Pat, target: &str) -> bool {
    match pat {
        flick_ir::Pat::Bind(name) => name == target,
        flick_ir::Pat::Tuple(ps) | flick_ir::Pat::Con(_, ps) | flick_ir::Pat::Or(ps) => {
            ps.iter().any(|p| pat_binds(p, target))
        }
        flick_ir::Pat::List(ps, rest) => {
            ps.iter().any(|p| pat_binds(p, target))
                || rest.as_deref().is_some_and(|r| pat_binds(r, target))
        }
        flick_ir::Pat::Record(fields) => fields.iter().any(|(_, p)| pat_binds(p, target)),
        flick_ir::Pat::As(inner, name) => name == target || pat_binds(inner, target),
        flick_ir::Pat::Wild | flick_ir::Pat::Lit(_) => false,
    }
}

fn collect_expr_refs(expr: &Expr, out: &mut HashSet<(String, String)>) {
    match &expr.kind {
        ExprKind::Global { module, name, .. } if module.starts_with("Repl.P") => {
            out.insert((module.clone(), name.clone()));
        }
        ExprKind::Method { dict, .. } => collect_dict_refs(dict, out),
        ExprKind::Dicts(_, dicts) => {
            for d in dicts {
                collect_dict_refs(d, out);
            }
        }
        _ => {}
    }
    expr.each_child(&mut |child| collect_expr_refs(child, out));
}

fn collect_dict_refs(dict: &Dict, out: &mut HashSet<(String, String)>) {
    match dict {
        Dict::Instance { module, name, args } => {
            if module.starts_with("Repl.P") {
                out.insert((module.clone(), name.clone()));
            }
            for arg in args {
                collect_dict_refs(arg, out);
            }
        }
        Dict::Value { module, name } => {
            if module.starts_with("Repl.P") {
                out.insert((module.clone(), name.clone()));
            }
        }
        Dict::Structural { fields, .. } => {
            for f in fields {
                collect_dict_refs(f, out);
            }
        }
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => collect_dict_refs(dict, out),
        Dict::Apply { func, args } => {
            collect_dict_refs(func, out);
            for arg in args {
                collect_dict_refs(arg, out);
            }
        }
        Dict::Field(_)
        | Dict::Opened { .. }
        | Dict::Given(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Error => {}
    }
}
