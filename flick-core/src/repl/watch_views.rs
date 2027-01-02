//! One check for every watch a refresh recalculates: each expression is
//! bound to a name of its own in one `Repl.View` module, so the project is
//! checked and lowered once rather than once per watch.

use std::collections::BTreeSet;

use super::Session;
use super::analysis::inspect_task;
use super::render::{Layout, Space};
use super::view::VIEW_MODULE;
use super::watch_cover::{RevisionPrints, WatchCover};
use crate::diagnostics::Severity;
use crate::project::{Compilation, ModuleCache};
use crate::sort::filled;
use crate::types::{Type, show_signature};

/// Watch expressions checked together.
pub struct WatchViews {
    /// The view module, one binding per watch, and every module it imports.
    pub compilation: Compilation,
    /// The binding of each expression, in the order given.
    pub watches: Vec<WatchView>,
}

/// One expression of [`WatchViews`].
pub struct WatchView {
    /// Its binding in [`VIEW_MODULE`].
    pub name: String,
    /// Its formatted type.
    pub signature: Option<String>,
    /// Its checked type.
    pub value_type: Option<Type>,
    is_task: bool,
}

impl Session {
    /// Checks `exprs` as the bindings of one view module, against earlier
    /// phrases and without committing anything. `None` when that check
    /// fails: [`Session::check_view`] on each expression then places every
    /// error on the watch it belongs to.
    pub fn check_watch_views(&mut self, exprs: &[&str]) -> Option<WatchViews> {
        let names: Vec<String> = (0..exprs.len())
            .map(|at| format!("__repl_watch_{at}"))
            .collect();
        // a watch never reads the session's `it`, so it is not imported
        let own: BTreeSet<_> = filled(
            (names.iter().map(String::as_str).chain(["it"]))
                .map(|name| (Space::Value, name.to_owned())),
        );
        let mut layout = Layout::default();
        layout.generated(&format!(
            "module {VIEW_MODULE} exposing (..)\n{}",
            self.scope_imports(&own, &[])
        ));
        for (name, expr) in names.iter().zip(exprs) {
            layout.generated(&Layout::named_expression("", name, expr, None).text);
        }
        let qid = self.next_query_id();
        let file = (self.sources).add(format!("<repl:watches:{qid}>"), exprs.join("\n"));
        let path = self.repl_module_path(VIEW_MODULE);
        let mut cache = ModuleCache::default();
        let (layout, diagnostics, compilation) =
            self.check_and_sign_with(&path, layout, None, Some(&mut cache));
        let placed = self.place(diagnostics, &path, &layout, file);
        self.files.remove(&path);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            return None;
        }
        let watches = (names.into_iter())
            .map(|name| {
                let value_type = Self::binding_scheme(&compilation, VIEW_MODULE, &name);
                let is_task = (value_type.as_ref())
                    .and_then(|ty| inspect_task(ty, &self.handled_effects, &self.provided_services))
                    .is_some();
                WatchView {
                    name,
                    signature: value_type.as_ref().map(show_signature),
                    value_type,
                    is_task,
                }
            })
            .collect();
        Some(WatchViews {
            compilation,
            watches,
        })
    }

    /// Why `watch` of `views` cannot be watched, as [`Session::watch_refusal`].
    #[must_use]
    pub fn watch_view_refusal(&self, views: &WatchViews, watch: &WatchView) -> Option<String> {
        Self::value_refusal(
            &views.compilation,
            Some(&watch.name),
            watch.value_type.as_ref(),
            watch.signature.as_deref(),
            watch.is_task,
        )
    }

    /// The coverage of a calculation of `watch`, as [`Session::watch_cover`].
    #[must_use]
    pub fn watch_view_cover(
        &self,
        views: &WatchViews,
        watch: &WatchView,
        prints: &mut RevisionPrints,
    ) -> WatchCover {
        self.cover_of(&views.compilation, Some(&watch.name), prints)
    }
}
