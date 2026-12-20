//! A `mut { … }` block: a fresh region that provides `mut s` to its body and
//! that neither its value nor its errors may carry out.

use std::mem;

use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::convert::TyVar;
use crate::types::effects::Site;
use crate::types::kinds::Kind;
use crate::types::ty::{Row, Type};

use super::{state_entry, without_region_state};

impl Checker<'_> {
    #[allow(clippy::too_many_lines)]
    pub(in crate::types) fn mut_block(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let Some(body) = node.nodes().next() else {
            return Type::Error;
        };
        let name = node.child_tokens().find(|t| t.kind == K::Ident);
        let span = node
            .child_tokens()
            .find(|t| t.kind == K::MutKw)
            .map_or_else(|| self.span(node), |t| self.token_span(t));
        self.store.level += 1;
        let region = self.store.skolem(name.map_or("s", |n| n.text(self.text)));
        let Type::Skolem(id) = region else {
            unreachable!("fresh skolem")
        };
        self.cx.regions.rigid_kinds.push((id, Kind::Region));
        self.cx.regions.storage_blocks.push((id, span));
        #[cfg(not(target_arch = "wasm32"))]
        self.typing.scope_skolems.insert(id, node.range());
        self.typing
            .storage_blocks
            .insert(node.range(), self.storage_region_name(&region));
        let tyvars = self.cx.tyvars.len();
        if let Some(name) = name {
            self.cx.tyvars.push(TyVar {
                name: name.text(self.text).to_owned(),
                ty: region.clone(),
                kind: Kind::Region,
            });
        }
        let external = self.cx.runtime;
        let calls = self.cx.stage.calls;
        let observed = self.cx.stage.storage.observed.len();
        self.cx
            .regions
            .open_storage
            .push((id, self.cx.locals.len()));
        self.cx.stage.storage.bound.push(region.clone());
        // in a pure context the block runs a raise or a `try` at once
        let local = self.cx.stage.pure.is_some();
        let outer_at_once = mem::take(&mut self.cx.stage.storage.at_once);
        let outer_pending_at_once = mem::take(&mut self.cx.stage.storage.pending_at_once);
        let outer_site = self.cx.stage.site;
        if local
            && let Some(Site::Pure {
                name,
                reason,
                arrow,
                ..
            }) = self.sites.get(outer_site).cloned()
        {
            self.sites.push(Site::Pure {
                name,
                reason,
                in_mut: true,
                arrow,
            });
            self.cx.stage.site = self.sites.len() - 1;
        }
        // the block provides `mut s` to the rows of its calls, which may
        // only name it once a row variable is solved
        let outer_services = self.cx.stage.services.clone();
        self.cx.stage.services = Type::Row(Row {
            entries: vec![state_entry(region.clone())],
            tail: Some(Box::new(outer_services.clone())),
            ..Row::default()
        });
        let perf_mark = self.cx.performed.len();
        let result = self.block(body, expected);
        let body_performed = self.cx.performed.split_off(perf_mark);
        for (svcs, errs) in body_performed {
            let svcs = without_region_state(&self.store, &svcs, &region);
            self.cx.performed.push((svcs, errs));
        }
        self.cx.stage.services = outer_services;
        self.cx.stage.site = outer_site;
        let at_once = mem::replace(&mut self.cx.stage.storage.at_once, outer_at_once);
        let pending_at_once = mem::replace(
            &mut self.cx.stage.storage.pending_at_once,
            outer_pending_at_once,
        );
        if at_once && local {
            self.typing.storage_at_once.insert(node.range());
        } else if !pending_at_once.is_empty() && local {
            self.typing
                .pending_widened_at_once
                .push((node.range(), pending_at_once));
        } else {
            self.cx.stage.storage.at_once |= at_once;
            self.cx
                .stage
                .storage
                .pending_at_once
                .extend(pending_at_once);
        }
        self.cx.stage.storage.bound.pop();
        self.cx.regions.open_storage.pop();
        let operations = self.cx.stage.storage.observed.split_off(observed);
        for used in operations {
            if self.store.resolve(&used) != region {
                self.cx.stage.storage.observed.push(used);
            }
        }
        self.cx.runtime = external
            || self.cx.stage.calls != calls
            || self.cx.stage.storage.observed.len() > observed;
        self.cx.tyvars.truncate(tyvars);
        self.store.level -= 1;
        self.grow();
        if let Err(escaped) = self.store.leave(&result) {
            let at = body
                .nodes()
                .last()
                .map_or_else(|| self.span(body), |value| self.span(value));
            self.region_escape(escaped, "the returned value holds a local region", at);
        }
        let errors = self.cx.stage.errors.clone();
        if let Err(escaped) = self.store.leave(&errors) {
            let at = self.span(body);
            self.region_escape(
                escaped,
                "an error leaving the block holds a local region",
                at,
            );
        }
        self.note_value(node.range(), &result);
        result
    }
}
