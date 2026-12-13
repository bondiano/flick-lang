//! Structural retry tracking for speculative call-site inlining trials across
//! steps and rounds without retaining user source strings.

use std::cmp::Ordering;

use flick_ir::{Expr, ExprKind, Lit, Span, Stage};

/// Maximum AST nodes hashed into a speculative call-site fingerprint.
const FINGERPRINT_NODE_LIMIT: usize = 32;

/// Bounds repeated failed speculative trials for the same call site across
/// steps and rounds, storing `(key, count)` pairs in a sorted vector with a
/// 1-bit domain tag distinguishing site-head retries from unchanged-expression
/// skips.
#[derive(Debug, Default)]
pub(in crate::opt) struct InlineRetryTracker(Vec<(u64, u32)>);

impl InlineRetryTracker {
    fn find(&self, key: u64) -> Result<usize, usize> {
        let (mut lo, mut hi) = (0, self.0.len());
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.0[mid].0.cmp(&key) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Ok(mid),
            }
        }
        Err(lo)
    }

    fn get(&self, key: u64) -> u32 {
        self.find(key).map_or(0, |idx| self.0[idx].1)
    }

    fn inc(&mut self, key: u64) {
        match self.find(key) {
            Ok(idx) => self.0[idx].1 = self.0[idx].1.saturating_add(1),
            Err(idx) => {
                self.0.push((key, 1));
                let mut i = self.0.len() - 1;
                while i > idx {
                    self.0.swap(i - 1, i);
                    i -= 1;
                }
            }
        }
    }

    /// Returns `true` when `expr` has already failed unchanged, or its call
    /// site has reached `max_failed_retries`.
    pub(super) fn should_skip(&self, expr: &Expr, nodes: u32, max_failed_retries: u32) -> bool {
        if max_failed_retries == 0 {
            return true;
        }
        let span = expr.span;
        if self.get(retry_key(span, head_fingerprint(expr), 1)) >= max_failed_retries {
            return true;
        }
        self.get(retry_key(span, expr_fingerprint(expr, nodes), 0)) >= 1
    }

    /// Records a declined speculative trial for `expr`.
    pub(super) fn record_failure(&mut self, expr: &Expr, nodes: u32) {
        let span = expr.span;
        self.inc(retry_key(span, head_fingerprint(expr), 1));
        self.inc(retry_key(span, expr_fingerprint(expr, nodes), 0));
    }
}

fn retry_key(span: Span, mut fp: u64, domain: u64) -> u64 {
    fnv_mix(&mut fp, domain);
    fnv_mix(&mut fp, u64::from(span.file.index()));
    fnv_mix(&mut fp, (u64::from(span.start) << 32) | u64::from(span.end));
    fp
}

fn fnv_mix(h: &mut u64, v: u64) {
    *h ^= v;
    *h = h.wrapping_mul(0x0100_0000_01b3);
}

fn fnv_str(h: &mut u64, s: &str) {
    fnv_mix(h, u64::try_from(s.len()).unwrap_or(u64::MAX));
    for &b in s.as_bytes() {
        fnv_mix(h, u64::from(b));
    }
}

fn head_fingerprint(expr: &Expr) -> u64 {
    let mut head = expr;
    let mut depth = 0_u64;
    while let ExprKind::App { func, .. } = &head.kind {
        head = func;
        depth += 1;
        if depth >= FINGERPRINT_NODE_LIMIT as u64 {
            break;
        }
    }
    hash_expr(head, depth, 1)
}

fn expr_fingerprint(expr: &Expr, nodes: u32) -> u64 {
    hash_expr(expr, u64::from(nodes), FINGERPRINT_NODE_LIMIT)
}

fn hash_expr(root: &Expr, seed: u64, limit: usize) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ seed;
    let mut stack = vec![root];
    let mut visited = 0_usize;
    while let Some(e) = stack.pop() {
        visited += 1;
        if visited > limit {
            break;
        }
        fnv_mix(
            &mut h,
            (u64::from(e.span.start) << 32) | u64::from(e.span.end),
        );
        let (tag, s1, s2): (u64, &str, &str) = match &e.kind {
            ExprKind::App {
                arg_first, stage, ..
            } => {
                let st = match stage {
                    Stage::Pure => 0,
                    Stage::Sync => 4,
                    Stage::Runtime => 8,
                };
                (1 + u64::from(*arg_first) * 2 + st, "", "")
            }
            ExprKind::Lit(Lit::Unit) => (15, "", ""),
            ExprKind::Lit(Lit::Bool(b)) => (16 + u64::from(*b), "", ""),
            ExprKind::Lit(Lit::Int(n)) => {
                fnv_mix(&mut h, u64::from(n.cast_unsigned()));
                (18, "", "")
            }
            ExprKind::Lit(Lit::Int64(n)) => {
                fnv_mix(&mut h, n.cast_unsigned());
                (19, "", "")
            }
            ExprKind::Lit(Lit::Float(x)) => {
                fnv_mix(&mut h, x.to_bits());
                (20, "", "")
            }
            ExprKind::Lit(Lit::BigInt(s) | Lit::String(s)) => (21, s, ""),
            ExprKind::Lit(_) => (22, "", ""),
            ExprKind::Local(s) => (23, s, ""),
            ExprKind::Var(s) => (24, s, ""),
            ExprKind::Global { module, name, .. } => (25, module, name),
            ExprKind::Con(c) => (26, &c.module, &c.name),
            ExprKind::Method { name, .. } => (27, name, ""),
            ExprKind::Field(_, s) => (28, s, ""),
            ExprKind::Match(_, arms) => (30 + u64::try_from(arms.len()).unwrap_or(0), "", ""),
            ExprKind::Block(stmts, _) => (50 + u64::try_from(stmts.len()).unwrap_or(0), "", ""),
            ExprKind::Dicts(_, dicts) => (70 + u64::try_from(dicts.len()).unwrap_or(0), "", ""),
            ExprKind::If(..) => (90, "", ""),
            ExprKind::Binary(..) => (91, "", ""),
            ExprKind::Record(fields) => (92 + u64::try_from(fields.len()).unwrap_or(0), "", ""),
            ExprKind::Tuple(items) => (110 + u64::try_from(items.len()).unwrap_or(0), "", ""),
            ExprKind::List(items) => (130 + u64::try_from(items.len()).unwrap_or(0), "", ""),
            _ => (200, "", ""),
        };
        fnv_mix(&mut h, tag);
        if !s1.is_empty() {
            fnv_str(&mut h, s1);
        }
        if !s2.is_empty() {
            fnv_str(&mut h, s2);
        }
        if limit > 1 {
            e.each_child(&mut |child| {
                if stack.len() < limit {
                    stack.push(child);
                }
            });
        }
    }
    h
}
