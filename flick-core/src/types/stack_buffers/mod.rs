//! Static placement, lifetime, escape and byte-budget verification for
//! `Buffer.Stack` physical host stack buffers (`FLICK-T150`, `#2038`).

mod escape;
mod layout;

use std::collections::{HashMap, HashSet};

use super::open_blocks::members;
use super::typing::{Range, Ref, StackBufferCallKind, StackBufferSite};
use super::{Checker, let_parts};
use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::{self, Lang};

use self::layout::{integer, preorder};

/// Default per-frame host stack byte budget (64 KiB, including cleanup headroom).
pub(crate) const DEFAULT_HOST_STACK_BUDGET: u64 = 65_536;
/// Tightened per-frame host stack byte budget inside concurrent fibers / async tasks.
pub(crate) const FIBER_HOST_STACK_BUDGET: u64 = 16_384;
/// Mandatory cleanup, unwinding and ABI headroom reserved on every stack-buffer frame.
pub(crate) const CLEANUP_HEADROOM_BYTES: u64 = 4_096;
/// Stack descriptor bytes `{ ptr data, i32 len, i32 elem_width }` beside backing bytes.
const DESCRIPTOR_BYTES: u64 = 16;
const STACK_ABI_ALIGN: u64 = 16;

pub(super) type Refusal<'n> = (&'n Node, String);

struct FnStackInfo {
    span: Span,
    own_bytes: u64,
    explicit_budget: Option<u64>,
    concurrent_context: bool,
    has_stack_buf: bool,
    callees: HashSet<String>,
}

impl Checker<'_> {
    /// Checks all `Buffer.Stack` sites, escapes, lifetimes and byte budgets.
    pub(super) fn stack_buffers(&mut self, tree: &Node) {
        if self.env.module == "Buffer.Stack" {
            return;
        }
        let decls: Vec<&Node> = tree
            .nodes()
            .filter(|n| !matches!(n.kind, K::ModuleHeader | K::ImportDecl))
            .collect();
        let mut checked_heads = HashSet::new();
        let mut fn_infos: HashMap<String, FnStackInfo> = HashMap::new();
        let mut errors: Vec<(Span, String)> = Vec::new();
        let mut sites: Vec<(Range, StackBufferSite)> = Vec::new();
        let foreign_names: HashSet<String> = members(&decls)
            .filter(|d| d.kind == K::ForeignDecl)
            .filter_map(|d| {
                d.child_tokens()
                    .find(|t| t.kind == K::Ident)
                    .map(|t| t.text(self.text).to_owned())
            })
            .collect();

        for decl in members(&decls).filter(|d| d.kind == K::LetDecl) {
            let parts = let_parts(decl, self.text);
            let (Some(name), Some(body)) = (parts.name, parts.body) else {
                continue;
            };
            let fn_concurrent = self.decl_is_concurrent(&name, body);
            let mut info = FnStackInfo {
                span: self.span(decl),
                own_bytes: 0,
                explicit_budget: None,
                concurrent_context: fn_concurrent,
                has_stack_buf: false,
                callees: HashSet::new(),
            };
            let active_region = self.typing.storage_helpers.get(&decl.range()).cloned();
            self.walk_stack_body(
                body,
                &name,
                active_region.as_deref(),
                fn_concurrent,
                &foreign_names,
                &mut checked_heads,
                &mut info,
                &mut sites,
                &mut errors,
            );
            fn_infos.insert(name, info);
        }

        for decl in &decls {
            self.find_stray_stack_ctor(decl, &checked_heads, &mut errors);
        }

        let names: Vec<String> = fn_infos.keys().cloned().collect();
        for fname in &names {
            let info = &fn_infos[fname];
            if !info.has_stack_buf {
                continue;
            }
            let mut visiting = HashSet::new();
            let mut memo = HashMap::new();
            match chain_stack_bytes(fname, &fn_infos, &mut visiting, &mut memo) {
                Err(cycle_fn) => errors.push((
                    info.span,
                    format!(
                        "cannot prove a static host stack byte bound across recursion through `{cycle_fn}`; use `Static.area`, `Arena`, or `Buffer.Frame` instead"
                    ),
                )),
                Ok(chain_bytes) => {
                    let limit = effective_budget(info);
                    let total = chain_bytes.saturating_add(CLEANUP_HEADROOM_BYTES);
                    if total > limit {
                        errors.push((
                            info.span,
                            format!(
                                "host stack buffers in `{fname}` and its nested calls require {total} bytes (including {CLEANUP_HEADROOM_BYTES} bytes cleanup headroom), exceeding the {limit}-byte frame budget"
                            ),
                        ));
                    }
                }
            }
        }

        for (range, site) in sites {
            self.typing.stack_buffers.insert(range, site);
        }
        for (span, msg) in errors {
            self.error(codes::T150, span, msg);
        }
    }

    /// Visits `body` with a stack of its own: a chain of operators nests as
    /// deep as it is long.
    #[allow(clippy::too_many_arguments)]
    fn walk_stack_body(
        &self,
        body: &Node,
        enclosing_fn: &str,
        active_region: Option<&str>,
        in_concurrent: bool,
        foreign_names: &HashSet<String>,
        checked_heads: &mut HashSet<Range>,
        info: &mut FnStackInfo,
        sites: &mut Vec<(Range, StackBufferSite)>,
        errors: &mut Vec<(Span, String)>,
    ) {
        let mut pending = vec![(body, active_region, in_concurrent)];
        while let Some((node, active_region, in_concurrent)) = pending.pop() {
            let next_region = if node.kind == K::MutExpr {
                self.typing
                    .storage_blocks
                    .get(&node.range())
                    .map(String::as_str)
                    .or(active_region)
            } else {
                active_region
            };
            let next_concurrent =
                in_concurrent || node.kind == K::TaskExpr || self.is_concurrent_call(node);

            if let Some(Ref::Value { module, name }) = self.typing.names.get(&node.range())
                && module == &self.env.module
            {
                info.callees.insert(name.clone());
            }

            if node.kind == K::AppExpr {
                let children: Vec<&Node> = node.nodes().collect();
                if let Some((head, args)) = children.split_first()
                    && let Some(kind) = self.stack_ctor(head)
                {
                    checked_heads.insert(head.range());
                    info.has_stack_buf = true;
                    match self.validate_stack_call(
                        kind,
                        node,
                        args,
                        next_region,
                        next_concurrent,
                        enclosing_fn,
                        foreign_names,
                    ) {
                        Ok((site, bytes, explicit_budget)) => {
                            info.own_bytes = info.own_bytes.saturating_add(bytes);
                            if let Some(b) = explicit_budget {
                                info.explicit_budget =
                                    Some(info.explicit_budget.map_or(b, |prev| prev.min(b)));
                            }
                            if next_concurrent {
                                info.concurrent_context = true;
                            }
                            let call_end = match kind {
                                StackBufferCallKind::Make => args[1].range().1,
                                StackBufferCallKind::WithBuffer => args[2].range().1,
                                StackBufferCallKind::WithBudget => args[3].range().1,
                            };
                            sites.push(((head.range().0, call_end), site));
                        }
                        Err((err_node, msg)) => errors.push((self.span(err_node), msg)),
                    }
                }
            }

            if node.kind == K::Block {
                self.check_block_make_escapes(node, enclosing_fn, foreign_names, errors);
            }

            let below = pending.len();
            pending.extend(
                node.nodes()
                    .map(|child| (child, next_region, next_concurrent)),
            );
            pending[below..].reverse();
        }
    }

    fn parse_stack_call_args<'n>(
        &self,
        kind: StackBufferCallKind,
        call: &'n Node,
        args: &[&'n Node],
        in_concurrent: bool,
    ) -> Result<(Option<u64>, &'n Node, Option<&'n Node>), Refusal<'n>> {
        match kind {
            StackBufferCallKind::Make => {
                let [layout, _fill] = args else {
                    return Err((
                        call,
                        "`Buffer.Stack.make` requires layout and fill arguments".into(),
                    ));
                };
                Ok((None, *layout, None))
            }
            StackBufferCallKind::WithBuffer => {
                let [layout, _fill, body] = args else {
                    return Err((
                        call,
                        "`Buffer.Stack.with_buffer` requires layout, fill and callback arguments"
                            .into(),
                    ));
                };
                Ok((None, *layout, Some(*body)))
            }
            StackBufferCallKind::WithBudget => {
                let [budget_arg, layout, _fill, body] = args else {
                    return Err((
                        call,
                        "`Buffer.Stack.with_budget` requires budget, layout, fill and callback arguments"
                            .into(),
                    ));
                };
                let b = integer(budget_arg, self.text).ok_or_else(|| {
                    (
                        *budget_arg,
                        "host stack budget must be a constant integer in bytes".to_owned(),
                    )
                })?;
                if b <= i128::from(CLEANUP_HEADROOM_BYTES) {
                    return Err((
                        *budget_arg,
                        format!(
                            "host stack budget ({b} bytes) must exceed the {CLEANUP_HEADROOM_BYTES}-byte cleanup headroom"
                        ),
                    ));
                }
                let ceiling = if in_concurrent {
                    FIBER_HOST_STACK_BUDGET
                } else {
                    DEFAULT_HOST_STACK_BUDGET
                };
                let b_u64 = u64::try_from(b).unwrap_or(u64::MAX);
                if b_u64 > ceiling {
                    return Err((
                        *budget_arg,
                        format!(
                            "host stack budget ({b_u64} bytes) exceeds the {ceiling}-byte frame ceiling"
                        ),
                    ));
                }
                Ok((Some(b_u64), *layout, Some(*body)))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn validate_stack_call<'n>(
        &self,
        kind: StackBufferCallKind,
        call: &'n Node,
        args: &[&'n Node],
        active_region: Option<&str>,
        in_concurrent: bool,
        enclosing_fn: &str,
        foreign_names: &HashSet<String>,
    ) -> Result<(StackBufferSite, u64, Option<u64>), Refusal<'n>> {
        let (explicit_budget, layout_node, body_node) =
            self.parse_stack_call_args(kind, call, args, in_concurrent)?;

        let (elem_width, align, count) = self.validate_layout(layout_node)?;
        let payload = u64::from(count)
            .checked_mul(u64::from(elem_width))
            .ok_or_else(|| {
                (
                    layout_node,
                    "host stack buffer byte size overflows".to_owned(),
                )
            })?;
        let align_u64 = u64::from(align);
        let aligned_payload = payload
            .checked_add(align_u64 - 1)
            .map(|v| v & !(align_u64 - 1))
            .ok_or_else(|| {
                (
                    layout_node,
                    "host stack buffer aligned size overflows".to_owned(),
                )
            })?;
        let align_pad = align_u64.saturating_sub(STACK_ABI_ALIGN);
        let site_bytes = aligned_payload
            .saturating_add(align_pad)
            .saturating_add(DESCRIPTOR_BYTES);

        let limit = explicit_budget.unwrap_or(if in_concurrent {
            FIBER_HOST_STACK_BUDGET
        } else {
            DEFAULT_HOST_STACK_BUDGET
        });
        let required = site_bytes.saturating_add(CLEANUP_HEADROOM_BYTES);
        if required > limit {
            return Err((
                call,
                format!(
                    "host stack buffer requires {required} bytes ({aligned_payload} payload + {align_pad} align pad + {DESCRIPTOR_BYTES} descriptor + {CLEANUP_HEADROOM_BYTES} cleanup headroom), exceeding the {limit}-byte budget"
                ),
            ));
        }

        if let Some(body) = body_node {
            self.check_callback_safety(body, enclosing_fn, foreign_names)?;
        }
        let region = match kind {
            StackBufferCallKind::Make => Some(
                active_region
                    .ok_or_else(|| {
                        (
                            call,
                            "`Buffer.Stack.make` requires an enclosing `mut` region; use `Buffer.Stack.with_buffer` or `mut { ... }`"
                                .to_owned(),
                        )
                    })?
                    .to_owned(),
            ),
            StackBufferCallKind::WithBuffer | StackBufferCallKind::WithBudget => None,
        };
        Ok((
            StackBufferSite {
                kind,
                elem_width,
                align,
                count,
                region,
            },
            site_bytes,
            explicit_budget,
        ))
    }

    fn find_stray_stack_ctor(
        &self,
        decl: &Node,
        checked_heads: &HashSet<Range>,
        errors: &mut Vec<(Span, String)>,
    ) {
        for node in preorder(decl) {
            if !checked_heads.contains(&node.range()) && self.stack_ctor(node).is_some() {
                errors.push((
                    self.span(node),
                    "host stack buffer constructor must be directly applied to a constant layout"
                        .to_owned(),
                ));
            }
        }
    }

    pub(super) fn stack_ctor(&self, node: &Node) -> Option<StackBufferCallKind> {
        let Some(Ref::Value { module, name }) = self.typing.names.get(&node.range()) else {
            return None;
        };
        if lang::is(Lang::StackBufferMake, module, name) {
            Some(StackBufferCallKind::Make)
        } else if lang::is(Lang::StackBufferWith, module, name) {
            Some(StackBufferCallKind::WithBuffer)
        } else if lang::is(Lang::StackBufferWithBudget, module, name) {
            Some(StackBufferCallKind::WithBudget)
        } else {
            None
        }
    }

    pub(super) fn is_concurrent_call(&self, node: &Node) -> bool {
        let Some(Ref::Value { module, .. }) = self.typing.names.get(&node.range()) else {
            return false;
        };
        matches!(
            module.as_str(),
            "Fiber" | "FiberHandle" | "Parallel" | "Async" | "Effect.Concurrency"
        )
    }

    fn decl_is_concurrent(&self, name: &str, body: &Node) -> bool {
        if body.kind == K::TaskExpr {
            return true;
        }
        let Some(ty) = self.env.value(&self.env.entity(Namespace::Value, name)) else {
            return false;
        };
        let rendered = format!("{ty:?}");
        rendered.contains("\"Async\"") || rendered.contains("\"Fiber\"")
    }
}

fn effective_budget(info: &FnStackInfo) -> u64 {
    let ceiling = if info.concurrent_context {
        FIBER_HOST_STACK_BUDGET
    } else {
        DEFAULT_HOST_STACK_BUDGET
    };
    info.explicit_budget.map_or(ceiling, |b| b.min(ceiling))
}

fn chain_stack_bytes(
    name: &str,
    infos: &HashMap<String, FnStackInfo>,
    visiting: &mut HashSet<String>,
    memo: &mut HashMap<String, u64>,
) -> Result<u64, String> {
    if let Some(&cached) = memo.get(name) {
        return Ok(cached);
    }
    if !visiting.insert(name.to_owned()) {
        return Err(name.to_owned());
    }
    let Some(info) = infos.get(name) else {
        visiting.remove(name);
        return Ok(0);
    };
    let mut max_child = 0u64;
    for callee in &info.callees {
        if infos.contains_key(callee) {
            let child = chain_stack_bytes(callee, infos, visiting, memo)?;
            max_child = max_child.max(child);
        }
    }
    visiting.remove(name);
    let total = info.own_bytes.saturating_add(max_child);
    memo.insert(name.to_owned(), total);
    Ok(total)
}

#[cfg(test)]
#[path = "../stack_buffers_tests.rs"]
mod tests;
