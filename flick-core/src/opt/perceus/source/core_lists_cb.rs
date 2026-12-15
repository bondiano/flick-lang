//! Closed pure templates for callback-taking `flick:rt` list operations not
//! lowered directly to VM intrinsics.

use flick_ir::BinOp;

use super::expr_builder::ExprBuilder;
use super::{Expr, Span};

pub(super) fn template(from: &str, bind: &str, stages: usize, span: Span) -> Option<Expr> {
    if from != "flick:rt" {
        return None;
    }
    let b = ExprBuilder::new(span, "$lcb");
    match (bind, stages) {
        ("listInitialize", 2) => Some(list_initialize(&b)),
        _ => None,
    }
}

fn list_initialize(b: &ExprBuilder) -> Expr {
    b.lam(
        &["n", "f"],
        b.gen_strict(b.block(
            vec![b.var_decl("i", b.int(0))],
            b.while_(
                b.bin(BinOp::Lt, b.var("i"), b.loc("n")),
                b.block(
                    vec![
                        b.let_("idx", b.var("i")),
                        b.assign("i", b.add_i(b.var("i"), b.int(1))),
                    ],
                    b.yield_(b.app(b.loc("f"), b.loc("idx"))),
                ),
            ),
        )),
    )
}
