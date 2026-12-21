//! An arena allocator names where its block lives with a witness of the
//! built-in `Arena` module. A program that mentions one needs a target that
//! can allocate there; managed memory needs nothing.

use crate::{Expr, ExprKind, Module, Span};

/// The module the location witnesses belong to.
pub const ARENA_MODULE: &str = "Arena";

/// Each location witness of `Arena` and the capability it needs.
const LOCATIONS: [(&str, &str); 4] = [
    ("linear_memory", "memory.linear"),
    ("internal_ram", "memory.internal-ram"),
    ("external_ram", "memory.external-ram"),
    ("read_only_flash", "memory.read-only-flash"),
];

impl Module {
    /// Each use of an `Arena` location witness, with the capability it
    /// needs. Whether `Arena` is the built-in module is the caller's check.
    pub fn each_location_requirement(&self, mut f: impl FnMut(&'static str, Span)) {
        fn walk(expr: &Expr, f: &mut dyn FnMut(&'static str, Span)) {
            if let ExprKind::Global { module, name, .. } = &expr.kind
                && module == ARENA_MODULE
                && let Some((_, capability)) = LOCATIONS.iter().find(|(n, _)| n == name)
            {
                f(capability, expr.span);
            }
            expr.each_child(&mut |child| walk(child, f));
        }
        for item in &self.items {
            item.each_body(&mut |body| walk(body, &mut f));
        }
    }
}
