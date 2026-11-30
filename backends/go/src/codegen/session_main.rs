//! Emits `main.go` for Go replay REPL sessions (`#1015`), chaining prior
//! `:provide` layers, `:handle` handlers, re-run non-data `let!` bindings,
//! and the active phrase entry in chronological order.

use std::collections::{BTreeSet, HashMap};

use flick_backend_support::reach::Key;
use flick_ir::{Expr, ExprKind, FileId, Span};
use flick_pretty::{Document, DocumentArena, docvec};

use super::layout::{block, print, statement};
use super::main_file::module_inits;
use super::session::{SessionCompilePlan, SessionStep, StepAction, let_bang_runner_name};
use super::{Gen, Input, RUNTIME_PACKAGE, names, shape};

pub(super) fn emit_session_main(
    input: &Input,
    shapes: &HashMap<Key, shape::Shape>,
    plan: &SessionCompilePlan,
    deps: &HashMap<String, BTreeSet<String>>,
    emitted_modules: &BTreeSet<String>,
    packages: &[&str],
    zones: bool,
) -> String {
    let a = &DocumentArena::new();
    let builtin_roots: Vec<String> = emitted_modules
        .iter()
        .filter(|m| !m.starts_with("Repl."))
        .cloned()
        .collect();
    let builtin_inits = module_inits(a, &builtin_roots, deps, |_| true);

    let active = plan.steps.last();
    let is_decl = matches!(active.map(|s| &s.action), Some(StepAction::ActiveDecl));
    let show_fn_doc = match active {
        Some(SessionStep {
            module,
            action:
                StepAction::ActiveExpr {
                    show_entry: Some(show),
                    ..
                },
        }) => {
            let expr = global_value_expr(input, shapes, a, module, show);
            docvec![
                a,
                "func(fb *flickrt.Fiber, v flickrt.Value) flickrt.Value { return flickrt.Apply(fb, ",
                expr,
                ", v) }"
            ]
        }
        _ => a.text("nil"),
    };

    let body_doc = build_step_chain(input, shapes, a, &plan.steps, emitted_modules);

    let import_packages = a.concat(
        packages
            .iter()
            .map(|package| docvec![a, "import _ \"flick.app/", *package, "\"", a.lines(2)]),
    );
    let (import_zones, use_zones) = if zones {
        (
            docvec![a, "import _ \"time/tzdata\"", a.lines(2)],
            Some(statement(a, "flickrt.UseZones()")),
        )
    } else {
        (a.empty(), None)
    };
    let is_decl_str = if is_decl { "true" } else { "false" };
    let run_stmt = statement(
        a,
        docvec![
            a,
            "replRunEntry(",
            is_decl_str,
            ", func(fb *flickrt.Fiber) flickrt.Value ",
            body_doc,
            ", ",
            show_fn_doc,
            ")"
        ],
    );
    let main_stmts = use_zones.into_iter().chain(builtin_inits).chain([run_stmt]);
    print(docvec![
        a,
        "package main",
        a.lines(2),
        "import \"",
        RUNTIME_PACKAGE,
        "\"",
        a.lines(2),
        import_packages,
        import_zones,
        "func main() ",
        block(a, main_stmts),
        a.line()
    ])
}

#[allow(clippy::too_many_lines)]
fn build_step_chain<'a>(
    input: &'a Input<'a>,
    shapes: &'a HashMap<Key, shape::Shape>,
    a: &'a DocumentArena<'a>,
    steps: &[SessionStep],
    emitted_modules: &BTreeSet<String>,
) -> Document<'a> {
    let Some((first, rest)) = steps.split_first() else {
        return block(a, [statement(a, "return flickrt.Unit")]);
    };
    let has_init = emitted_modules.contains(&first.module);
    let init_stmt = has_init.then(|| {
        let init_name = a.alloc_str(&names::init(&first.module));
        statement(a, docvec![a, init_name, "()"])
    });
    match &first.action {
        StepAction::InitOnly => {
            let inner = build_step_chain(input, shapes, a, rest, emitted_modules);
            let mut stmts = Vec::new();
            if let Some(s) = init_stmt {
                stmts.push(s);
            }
            stmts.push(statement(
                a,
                docvec![
                    a,
                    "return func(fb *flickrt.Fiber) flickrt.Value ",
                    inner,
                    "(fb)"
                ],
            ));
            block(a, stmts)
        }
        StepAction::RerunLetBang => {
            let runner = a.alloc_str(&let_bang_runner_name(&first.module));
            let inner = build_step_chain(input, shapes, a, rest, emitted_modules);
            let stmts = vec![
                statement(a, docvec![a, "_ = ", runner, "(fb)"]),
                statement(
                    a,
                    docvec![
                        a,
                        "return func(fb *flickrt.Fiber) flickrt.Value ",
                        inner,
                        "(fb)"
                    ],
                ),
            ];
            block(a, stmts)
        }
        StepAction::Provide { entry } => {
            let layer_expr = global_value_expr(input, shapes, a, &first.module, entry);
            let inner = build_step_chain(input, shapes, a, rest, emitted_modules);
            let mut stmts = Vec::new();
            if let Some(s) = init_stmt {
                stmts.push(s);
            }
            stmts.push(statement(
                a,
                docvec![
                    a,
                    "return flickrt.Provide(fb, ",
                    layer_expr,
                    ", flickrt.Eff(func(fb *flickrt.Fiber) flickrt.Value ",
                    inner,
                    "))"
                ],
            ));
            block(a, stmts)
        }
        StepAction::Handle { entry, style } => {
            let handler_expr = global_value_expr(input, shapes, a, &first.module, entry);
            let inner = build_step_chain(input, shapes, a, rest, emitted_modules);
            let mut stmts = Vec::new();
            if let Some(s) = init_stmt {
                stmts.push(s);
            }
            let arg = match style.as_str() {
                "install_handler_task" | "install_handler_task_task" => {
                    docvec![
                        a,
                        "flickrt.Eff(func(fb *flickrt.Fiber) flickrt.Value ",
                        inner,
                        ")"
                    ]
                }
                _ => {
                    docvec![
                        a,
                        "flickrt.Fn(func(fb *flickrt.Fiber, _ flickrt.Value) flickrt.Value ",
                        inner,
                        ")"
                    ]
                }
            };
            let call_doc = docvec![a, "flickrt.Apply(fb, ", handler_expr, ", ", arg, ")"];
            if matches!(
                style.as_str(),
                "install_handler_thunk_task" | "install_handler_task_task"
            ) {
                stmts.push(statement(
                    a,
                    docvec![a, "return flickrt.Run(fb, ", call_doc, ")"],
                ));
            } else {
                stmts.push(statement(a, docvec![a, "hRes := ", call_doc]));
                stmts.push(statement(
                    a,
                    "if hEff, ok := hRes.(flickrt.Eff); ok { return flickrt.Run(fb, hEff) }",
                ));
                stmts.push(statement(a, "return hRes"));
            }
            block(a, stmts)
        }
        StepAction::ActiveDecl => {
            let mut stmts = Vec::new();
            if let Some(s) = init_stmt {
                stmts.push(s);
            }
            stmts.push(statement(a, "return flickrt.Unit"));
            block(a, stmts)
        }
        StepAction::ActiveLetBang => {
            let runner = a.alloc_str(&let_bang_runner_name(&first.module));
            block(a, [statement(a, docvec![a, "return ", runner, "(fb)"])])
        }
        StepAction::ActiveExpr { entry, is_task, .. } => {
            let val_expr = global_value_expr(input, shapes, a, &first.module, entry);
            let mut stmts = Vec::new();
            if let Some(s) = init_stmt {
                stmts.push(s);
            }
            if *is_task {
                stmts.push(statement(
                    a,
                    docvec![a, "return flickrt.Run(fb, ", val_expr, ")"],
                ));
            } else {
                stmts.push(statement(a, docvec![a, "return ", val_expr]));
            }
            block(a, stmts)
        }
    }
}

fn global_value_expr<'a>(
    input: &'a Input<'a>,
    shapes: &'a HashMap<Key, shape::Shape>,
    a: &'a DocumentArena<'a>,
    module: &str,
    name: &str,
) -> Document<'a> {
    let mut g = Gen::new("__repl_main", shapes, input, a);
    let expr = Expr {
        kind: ExprKind::Global {
            module: module.to_owned(),
            name: name.to_owned(),
            type_args: Vec::new(),
        },
        ty: None,
        span: Span::new(FileId::new(0), 0, 0),
    };
    g.expr(&expr).doc
}
