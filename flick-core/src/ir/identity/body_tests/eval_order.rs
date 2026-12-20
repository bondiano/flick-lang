use std::collections::BTreeMap;

use flick_ir::{
    Arith, BinOp, Expr, ExprKind, Handler, ItemKind, Lit, Module, Num, OpClass, Pat, Stmt,
    StorageOp,
};

use super::{assert_distinct_body, project_values, validate_lowered};
use crate::ir::tests::lower_text;

#[derive(Clone, Debug, PartialEq)]
enum EvalVal {
    Int(i32),
    Str(String),
    Bool(bool),
    Unit,
    Tuple(Vec<EvalVal>),
    Record(Vec<(String, EvalVal)>),
    StorageHandle(usize),
    Thunk(Box<Expr>, BTreeMap<String, EvalVal>),
    Closure {
        params: Vec<Pat>,
        body: Box<Expr>,
        env: BTreeMap<String, EvalVal>,
    },
    PerformOp {
        effect: String,
        op: String,
    },
    LazyMake,
    AwaitLazy,
}

struct TraceEval<'m> {
    globals: BTreeMap<(String, String), &'m Expr>,
    handlers: Vec<(Handler, BTreeMap<String, EvalVal>)>,
    heap: Vec<BTreeMap<String, EvalVal>>,
    trace: Vec<String>,
}

impl<'m> TraceEval<'m> {
    fn new(module: &'m Module) -> Self {
        let mut globals = BTreeMap::new();
        for item in &module.items {
            if let ItemKind::Value { name, body, .. } = &item.kind {
                globals.insert((module.name.clone(), name.clone()), body);
            }
        }
        Self {
            globals,
            handlers: Vec::new(),
            heap: Vec::new(),
            trace: Vec::new(),
        }
    }

    fn run_unit_fn(&mut self, module: &str, name: &str) -> EvalVal {
        let body = *self
            .globals
            .get(&(module.to_owned(), name.to_owned()))
            .unwrap_or_else(|| panic!("missing function `{module}.{name}`"));
        let env = BTreeMap::new();
        let func = self.eval(body, &env);
        self.apply(func, EvalVal::Unit)
    }

    fn bind_pat(pat: &Pat, value: EvalVal, env: &mut BTreeMap<String, EvalVal>) -> bool {
        match (pat, value) {
            (Pat::Wild, _) | (Pat::Lit(Lit::Unit), EvalVal::Unit) => true,
            (Pat::Bind(name), val) => {
                env.insert(name.clone(), val);
                true
            }
            (Pat::Lit(Lit::Int(a)), EvalVal::Int(b)) => *a == b,
            (Pat::Lit(Lit::String(a)), EvalVal::Str(b)) => *a == b,
            (Pat::Tuple(pats), EvalVal::Tuple(vals)) if pats.len() == vals.len() => pats
                .iter()
                .zip(vals)
                .all(|(p, v)| Self::bind_pat(p, v, env)),
            _ => false,
        }
    }

    fn apply(&mut self, func: EvalVal, arg: EvalVal) -> EvalVal {
        match func {
            EvalVal::Closure {
                params,
                body,
                mut env,
            } => {
                let (first, rest) = params.split_first().expect("non-empty params");
                assert!(Self::bind_pat(first, arg, &mut env), "pattern match");
                if rest.is_empty() {
                    self.eval(&body, &env)
                } else {
                    EvalVal::Closure {
                        params: rest.to_vec(),
                        body,
                        env,
                    }
                }
            }
            EvalVal::PerformOp { effect, op } => self.perform(&effect, &op, arg),
            EvalVal::LazyMake => arg,
            EvalVal::AwaitLazy => match arg {
                EvalVal::Thunk(body, env) => self.eval(&body, &env),
                other => panic!("await_lazy on non-thunk: {other:?}"),
            },
            other => panic!("cannot apply non-callable value: {other:?}"),
        }
    }

    fn perform(&mut self, effect: &str, op: &str, arg: EvalVal) -> EvalVal {
        let handler_idx = self.handlers.iter().rposition(|(h, _)| {
            h.effects
                .iter()
                .any(|he| he.effect == effect && he.operations.iter().any(|o| o.name == op))
        });
        if let Some(idx) = handler_idx {
            let (handler, env) = self.handlers[idx].clone();
            let op_arm = handler
                .effects
                .iter()
                .find(|he| he.effect == effect)
                .and_then(|he| he.operations.iter().find(|o| o.name == op))
                .expect("matched op arm")
                .clone();
            assert_eq!(
                op_arm.class,
                OpClass::Tail,
                "trace evaluator expects tail operation handlers"
            );
            let saved = self.handlers.split_off(idx);
            let f = self.eval(&op_arm.function, &env);
            let result = self.apply(f, arg);
            self.handlers.extend(saved);
            return result;
        }
        let label = match &arg {
            EvalVal::Str(s) => s.clone(),
            EvalVal::Int(n) => n.to_string(),
            EvalVal::Unit => "()".to_owned(),
            other => format!("{other:?}"),
        };
        self.trace.push(format!("ambient:{op}:{label}"));
        EvalVal::Int(1)
    }

    #[allow(clippy::too_many_lines)]
    fn eval(&mut self, expr: &Expr, env: &BTreeMap<String, EvalVal>) -> EvalVal {
        match &expr.kind {
            ExprKind::Lit(Lit::Int(n)) => EvalVal::Int(*n),
            ExprKind::Lit(Lit::String(s)) => EvalVal::Str(s.clone()),
            ExprKind::Lit(Lit::Bool(b)) => EvalVal::Bool(*b),
            ExprKind::Lit(Lit::Unit) => EvalVal::Unit,
            ExprKind::Local(name) | ExprKind::Var(name) => env
                .get(name)
                .cloned()
                .unwrap_or_else(|| panic!("unbound local `{name}`")),
            ExprKind::Global { module, name, .. } => {
                if module == "Prelude" && name == "lazy_make" {
                    return EvalVal::LazyMake;
                }
                if module == "Prelude" && (name == "await_lazy" || name == "await_eff") {
                    return EvalVal::AwaitLazy;
                }
                let body = *self
                    .globals
                    .get(&(module.clone(), name.clone()))
                    .unwrap_or_else(|| panic!("unknown global `{module}.{name}`"));
                self.eval(body, &BTreeMap::new())
            }
            ExprKind::Perform { effect, op, .. } => EvalVal::PerformOp {
                effect: effect.clone(),
                op: op.clone(),
            },
            ExprKind::Lambda { params, body } => EvalVal::Closure {
                params: params.iter().map(|p| p.pat.clone()).collect(),
                body: body.clone(),
                env: env.clone(),
            },
            ExprKind::Task(body) => EvalVal::Thunk(body.clone(), env.clone()),
            ExprKind::Await(inner) => match self.eval(inner, env) {
                EvalVal::Thunk(body, thunk_env) => self.eval(&body, &thunk_env),
                other => other,
            },
            ExprKind::App {
                func,
                arg,
                arg_first,
                ..
            } => {
                let (f_val, a_val) = if *arg_first {
                    let a_val = self.eval(arg, env);
                    let f_val = self.eval(func, env);
                    (f_val, a_val)
                } else {
                    let f_val = self.eval(func, env);
                    let a_val = self.eval(arg, env);
                    (f_val, a_val)
                };
                self.apply(f_val, a_val)
            }
            ExprKind::Binary(op, lhs, rhs) => {
                let left = self.eval(lhs, env);
                let right = self.eval(rhs, env);
                match (op, left, right) {
                    (BinOp::Arith(Arith::Add, Num::Int), EvalVal::Int(a), EvalVal::Int(b)) => {
                        EvalVal::Int(a + b)
                    }
                    (BinOp::Concat, EvalVal::Str(a), EvalVal::Str(b)) => {
                        EvalVal::Str(format!("{a}{b}"))
                    }
                    other => panic!("unsupported binary op in trace eval: {other:?}"),
                }
            }
            ExprKind::Block(stmts, tail) => {
                let mut local_env = env.clone();
                for stmt in stmts {
                    match stmt {
                        Stmt::Let { pat, value, .. } => {
                            let val = self.eval(value, &local_env);
                            assert!(Self::bind_pat(pat, val, &mut local_env));
                        }
                        Stmt::Var { name, value, .. }
                        | Stmt::Assign(name, value)
                        | Stmt::Fun { name, value, .. } => {
                            let val = self.eval(value, &local_env);
                            local_env.insert(name.clone(), val);
                        }
                        Stmt::Expr(e) => {
                            let _ = self.eval(e, &local_env);
                        }
                    }
                }
                self.eval(tail, &local_env)
            }
            ExprKind::Ignore(inner) => {
                let _ = self.eval(inner, env);
                EvalVal::Unit
            }
            ExprKind::Tuple(items) => {
                EvalVal::Tuple(items.iter().map(|e| self.eval(e, env)).collect())
            }
            ExprKind::Record(fields) => EvalVal::Record(
                fields
                    .iter()
                    .map(|(k, v)| (k.clone(), self.eval(v, env)))
                    .collect(),
            ),
            ExprKind::Match(scrut, arms) => {
                let val = self.eval(scrut, env);
                for arm in arms {
                    let mut arm_env = env.clone();
                    if Self::bind_pat(&arm.pat, val.clone(), &mut arm_env) {
                        return self.eval(&arm.body, &arm_env);
                    }
                }
                panic!("non-exhaustive match in trace eval");
            }
            ExprKind::Handle(handler) => {
                self.handlers.push(((**handler).clone(), env.clone()));
                let val = self.eval(&handler.body, env);
                self.handlers.pop();
                match &handler.ret {
                    Some(ret) => {
                        let f = self.eval(ret, env);
                        self.apply(f, val)
                    }
                    None => val,
                }
            }
            ExprKind::Lift(inner, _) => self.eval(inner, env),
            ExprKind::Storage(storage) => match &storage.op {
                StorageOp::Region { .. } | StorageOp::RegionParam { .. } | StorageOp::AtOnce => {
                    self.eval(&storage.operands[0], env)
                }
                StorageOp::Alloc { labels, .. } => {
                    let mut slots = BTreeMap::new();
                    for (label, operand) in labels.iter().zip(&storage.operands) {
                        let val = self.eval(operand, env);
                        slots.insert(label.clone(), val);
                    }
                    let id = self.heap.len();
                    self.heap.push(slots);
                    EvalVal::StorageHandle(id)
                }
                StorageOp::Load { field, .. } => {
                    let EvalVal::StorageHandle(id) = self.eval(&storage.operands[0], env) else {
                        panic!("expected storage handle");
                    };
                    self.heap[id][field].clone()
                }
                StorageOp::Store { field, .. } => {
                    let EvalVal::StorageHandle(id) = self.eval(&storage.operands[0], env) else {
                        panic!("expected storage handle");
                    };
                    let val = self.eval(&storage.operands[1], env);
                    self.heap[id].insert(field.clone(), val);
                    EvalVal::Unit
                }
                other => panic!("unsupported storage op in trace eval: {other:?}"),
            },
            other => panic!("unsupported expr in trace eval: {other:?}"),
        }
    }
}

#[test]
fn evaluation_order_swaps_produce_distinct_bodies_and_distinct_expected_traces() {
    let source = "\
module EvalOrder exposing (..)

effect Log =
  emit : String ->{} Int

bin_ab : Unit ->{Log} Int
let bin_ab () = Log.emit \"first\" + Log.emit \"second\"

bin_ba : Unit ->{Log} Int
let bin_ba () = Log.emit \"second\" + Log.emit \"first\"

make_fn : String ->{Log} (Int ->{} Int)
let make_fn tag =
  ignore (Log.emit tag)
  fun x -> x

pipe_arg_first : Unit ->{Log} Int
let pipe_arg_first () = Log.emit \"arg\" |> make_fn \"fn\"

call_func_first : Unit ->{Log} Int
let call_func_first () = (make_fn \"fn\") (Log.emit \"arg\")

rec_ab : Unit ->{Log} { a : Int; b : Int }
let rec_ab () = { a = Log.emit \"first\"; b = Log.emit \"second\" }

rec_ba : Unit ->{Log} { a : Int; b : Int }
let rec_ba () = { b = Log.emit \"second\"; a = Log.emit \"first\" }

mut_12 : Unit -> Int
let mut_12 () = mut r {
  let c : Local r { mut n : Int } = { n = 0 }
  c.n = 1
  c.n = 2
  c.n
}

mut_21 : Unit -> Int
let mut_21 () = mut r {
  let c : Local r { mut n : Int } = { n = 0 }
  c.n = 2
  c.n = 1
  c.n
}
";
    let module = lower_text("EvalOrder", source).expect("checked");
    validate_lowered(&module);
    let bodies = project_values("EvalOrder", source);

    assert_distinct_body(&bodies, "bin_ab", "bin_ba");
    let mut eval_ab = TraceEval::new(&module);
    assert_eq!(eval_ab.run_unit_fn("EvalOrder", "bin_ab"), EvalVal::Int(2));
    assert_eq!(eval_ab.trace, ["ambient:emit:first", "ambient:emit:second"]);
    let mut eval_ba = TraceEval::new(&module);
    assert_eq!(eval_ba.run_unit_fn("EvalOrder", "bin_ba"), EvalVal::Int(2));
    assert_eq!(eval_ba.trace, ["ambient:emit:second", "ambient:emit:first"]);
    assert_ne!(eval_ab.trace, eval_ba.trace);

    assert_distinct_body(&bodies, "pipe_arg_first", "call_func_first");
    let mut eval_pipe = TraceEval::new(&module);
    assert_eq!(
        eval_pipe.run_unit_fn("EvalOrder", "pipe_arg_first"),
        EvalVal::Int(1)
    );
    assert_eq!(eval_pipe.trace, ["ambient:emit:arg", "ambient:emit:fn"]);
    let mut eval_call = TraceEval::new(&module);
    assert_eq!(
        eval_call.run_unit_fn("EvalOrder", "call_func_first"),
        EvalVal::Int(1)
    );
    assert_eq!(eval_call.trace, ["ambient:emit:fn", "ambient:emit:arg"]);
    assert_ne!(eval_pipe.trace, eval_call.trace);

    assert_distinct_body(&bodies, "rec_ab", "rec_ba");
    let mut eval_rec_ab = TraceEval::new(&module);
    let _ = eval_rec_ab.run_unit_fn("EvalOrder", "rec_ab");
    assert_eq!(
        eval_rec_ab.trace,
        ["ambient:emit:first", "ambient:emit:second"]
    );
    let mut eval_rec_ba = TraceEval::new(&module);
    let _ = eval_rec_ba.run_unit_fn("EvalOrder", "rec_ba");
    assert_eq!(
        eval_rec_ba.trace,
        ["ambient:emit:second", "ambient:emit:first"]
    );
    assert_ne!(eval_rec_ab.trace, eval_rec_ba.trace);

    assert_distinct_body(&bodies, "mut_12", "mut_21");
    let mut eval_12 = TraceEval::new(&module);
    assert_eq!(eval_12.run_unit_fn("EvalOrder", "mut_12"), EvalVal::Int(2));
    let mut eval_21 = TraceEval::new(&module);
    assert_eq!(eval_21.run_unit_fn("EvalOrder", "mut_21"), EvalVal::Int(1));
}

#[test]
fn crossing_lazy_suspended_and_handler_boundaries_changes_body_and_expected_trace() {
    let source = "\
module Boundaries exposing (..)

effect Log =
  emit : String ->{} Int

effect Outer =
  record : String ->{} Int

inside_lazy : Unit ->{Alloc, Log} Int
let inside_lazy () =
  let _t = lazy {
    ignore (Log.emit \"work\")
    1
  }
  ignore (Log.emit \"after\")
  0

outside_lazy : Unit ->{Alloc, Log} Int
let outside_lazy () =
  ignore (Log.emit \"work\")
  let _t = lazy { 1 }
  ignore (Log.emit \"after\")
  0

discard_suspended : ~(Eff {Log} none Int)^{} ->{Log} Int
let discard_suspended _ = 0

discard_eager : Int ->{Log} Int
let discard_eager _ = 0

inside_tilde : Unit ->{Log} Int
let inside_tilde () = discard_suspended (Log.emit \"deferred\")

outside_tilde : Unit ->{Log} Int
let outside_tilde () =
  let v = Log.emit \"deferred\"
  discard_eager v

run_ping : Unit ->{Log} Int
let run_ping () =
  ignore (Log.emit \"ping\")
  1

inside_handle : Unit ->{Outer} Int
let inside_handle () =
  try run_ping () with
  | Log.emit msg -> Outer.record (\"handled:\" ++ msg)

outside_handle : Unit ->{Log, Outer} Int
let outside_handle () =
  ignore (Log.emit \"ping\")
  try 1 with
  | Log.emit msg -> Outer.record (\"handled:\" ++ msg)
";
    let module = lower_text("Boundaries", source).expect("checked");
    validate_lowered(&module);
    let bodies = project_values("Boundaries", source);

    assert_distinct_body(&bodies, "inside_lazy", "outside_lazy");
    let mut eval_in_lazy = TraceEval::new(&module);
    assert_eq!(
        eval_in_lazy.run_unit_fn("Boundaries", "inside_lazy"),
        EvalVal::Int(0)
    );
    assert_eq!(eval_in_lazy.trace, ["ambient:emit:after"]);
    let mut eval_out_lazy = TraceEval::new(&module);
    assert_eq!(
        eval_out_lazy.run_unit_fn("Boundaries", "outside_lazy"),
        EvalVal::Int(0)
    );
    assert_eq!(
        eval_out_lazy.trace,
        ["ambient:emit:work", "ambient:emit:after"]
    );
    assert_ne!(eval_in_lazy.trace, eval_out_lazy.trace);

    assert_distinct_body(&bodies, "inside_tilde", "outside_tilde");
    let mut eval_in_tilde = TraceEval::new(&module);
    assert_eq!(
        eval_in_tilde.run_unit_fn("Boundaries", "inside_tilde"),
        EvalVal::Int(0)
    );
    assert!(eval_in_tilde.trace.is_empty());
    let mut eval_out_tilde = TraceEval::new(&module);
    assert_eq!(
        eval_out_tilde.run_unit_fn("Boundaries", "outside_tilde"),
        EvalVal::Int(0)
    );
    assert_eq!(eval_out_tilde.trace, ["ambient:emit:deferred"]);
    assert_ne!(eval_in_tilde.trace, eval_out_tilde.trace);

    assert_distinct_body(&bodies, "inside_handle", "outside_handle");
    let mut eval_in_handle = TraceEval::new(&module);
    assert_eq!(
        eval_in_handle.run_unit_fn("Boundaries", "inside_handle"),
        EvalVal::Int(1)
    );
    assert_eq!(eval_in_handle.trace, ["ambient:record:handled:ping"]);
    let mut eval_out_handle = TraceEval::new(&module);
    assert_eq!(
        eval_out_handle.run_unit_fn("Boundaries", "outside_handle"),
        EvalVal::Int(1)
    );
    assert_eq!(eval_out_handle.trace, ["ambient:emit:ping"]);
    assert_ne!(eval_in_handle.trace, eval_out_handle.trace);
}
