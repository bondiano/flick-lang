use std::collections::BTreeMap;
use std::thread;

use flick_ir::{
    Arith, BinOp, Exports, Expr, ExprKind, FileId, Initialization, IrType, Item, ItemKind, Lit,
    Module, Num, Param, Pat, Span, Stage, Stmt, TypeRef,
};

use super::eval::{EvalConfig, NoPrimitives};
use super::walk;
use super::{NoInlineCost, OptimizeContext, optimize_with_cost};
use crate::Known;
use crate::dict_norm::NoInstanceLookup;
use crate::ownership::ModuleOwnershipPlan;

fn at() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn float_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Float".into(),
        args: vec![],
    })
}

fn typed(kind: ExprKind, ty: TypeRef) -> Expr {
    Expr::with_ty(kind, at(), Some(ty))
}

fn long_let_chain_module(lines: usize) -> Module {
    let ty = float_ty();
    let mut stmts = Vec::with_capacity(lines);
    for i in 1..lines {
        let prev = typed(ExprKind::Local(format!("x{}", i - 1)), ty.clone());
        let rhs = typed(
            ExprKind::Lit(Lit::Float(f64::from(
                u32::try_from(i).expect("index fits u32"),
            ))),
            ty.clone(),
        );
        let sum = typed(
            ExprKind::Binary(
                BinOp::Arith(Arith::Add, Num::Float),
                Box::new(prev),
                Box::new(rhs),
            ),
            ty.clone(),
        );
        let name = format!("x{i}");
        stmts.push(Stmt::let_typed(
            Pat::Bind(name.clone()),
            vec![(name, ty.clone())],
            sum,
        ));
    }
    let tail = typed(ExprKind::Local(format!("x{}", lines - 1)), ty.clone());
    let body = typed(ExprKind::Block(stmts, Box::new(tail)), ty.clone());
    let param = Param {
        pat: Pat::Bind("x0".into()),
        stage: Stage::Pure,
        ty: Some(ty.clone()),
        binder_types: vec![("x0".into(), ty.clone())],
    };
    let lambda = Expr::new(
        ExprKind::Lambda {
            params: vec![param],
            body: Box::new(body),
        },
        at(),
    );
    Module {
        name: "App".into(),
        items: vec![Item {
            kind: ItemKind::Value {
                name: "run".into(),
                type_params: vec![],
                dicts: vec![],
                dict_constraints: vec![],
                ty: None,
                inline: None,
                optimize: None,
                body: lambda,
            },
            span: at(),
        }],
        types: vec![],
        preambles: vec![],
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
        builtin: false,
    }
}

#[test]
fn optimize_and_analyze_long_let_chain_fits_on_a_small_stack() {
    let handle = thread::Builder::new()
        .name("opt-deep-stack".into())
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut module = long_let_chain_module(50_000);
            let lang = Known::of(&[]);
            let config = EvalConfig::default();
            let exported = |name: &str| name == "run";
            let generics = |_: &str, _: &str| None;
            let arity = |_: &str, _: &str| None;
            let builtin = |_: &str| false;
            let ctx = OptimizeContext {
                exported: &exported,
                generics: &generics,
                definitions: &generics,
                arity: &arity,
                lang: &lang,
                builtin: &builtin,
                eval_config: &config,
                primitives: &NoPrimitives,
                inline_cost: &NoInlineCost,
                instances: &NoInstanceLookup,
                spans: &|_| {},
            };
            let report = optimize_with_cost(&mut module, &ctx);
            assert!(report.inline.ir_nodes_after > 50_000);

            let plan = ModuleOwnershipPlan::for_module(&module, &|_, _| None);
            let _ = plan.stats;

            let ItemKind::Value { body, .. } = &mut module.items[0].kind else {
                unreachable!()
            };
            let mut uses = 0usize;
            walk::each_use(body, &mut |name| {
                if name == "x0" {
                    uses += 1;
                }
            });
            assert_eq!(uses, 1);
            assert_eq!(body.uses("x0"), 1);
            assert!(walk::droppable(body));
            let copy = body.clone();
            assert_eq!(*body, copy);
            walk::respan(body, at());
            walk::rename(body, "$r");
            drop(copy);
            drop(module);
        })
        .expect("spawn small-stack thread");
    handle
        .join()
        .expect("50,000-line optimize on 256 KiB stack");
}
