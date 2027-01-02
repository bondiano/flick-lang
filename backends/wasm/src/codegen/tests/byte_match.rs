//! `match Bytes.get i bytes with` against the bytes as Rust reads them.

use flick_ir::{
    Adapter, Arm, Binding, Constructor, ConstructorDecl, Foreign, ForeignMode, Rep, Stmt, TypeDecl,
};
use wasmtime::TypedFunc;

use super::kernels::{buffer, named};
use super::*;

fn bytes() -> TypeRef {
    named("Example", "Bytes")
}

fn option() -> TypeRef {
    named("Example", "MaybeByte")
}

fn number(n: i32) -> Expr {
    expr(ExprKind::Lit(Lit::Int(n)), int())
}

fn data() -> Expr {
    expr(ExprKind::Local("data".into()), bytes())
}

fn fun(params: &[TypeRef], result: TypeRef) -> TypeRef {
    params.iter().rev().fold(result, |result, param| {
        TypeRef::new(IrType::Fun {
            param: param.clone(),
            result,
            stage: Stage::Pure,
        })
    })
}

/// `Bytes.get index data`, or `data |> Bytes.get index`.
fn get(index: Expr, data: Expr, piped: bool) -> Expr {
    let of = |rest: &[TypeRef]| fun(rest, option());
    let global = expr(
        ExprKind::Global {
            module: "Example".into(),
            name: "get".into(),
            type_args: vec![],
        },
        of(&[int(), bytes()]),
    );
    expr(
        ExprKind::App {
            func: Box::new(call(global, index, of(&[bytes()]))),
            arg: Box::new(data),
            stage: Stage::Pure,
            arg_first: piped,
        },
        option(),
    )
}

fn pattern(name: &str, items: Vec<Pat>) -> Pat {
    let constructor = Constructor {
        module: "Example".into(),
        ty: "MaybeByte".into(),
        name: name.into(),
        arity: items.len(),
        rep: Rep::Tagged,
        dicts: 0,
        fields: items.iter().map(|_| int()).collect(),
        type_args: vec![],
    };
    Pat::Con(constructor, items)
}

fn some(item: Pat) -> Pat {
    pattern("Some", vec![item])
}

fn none() -> Pat {
    pattern("None", vec![])
}

fn byte(n: i32) -> Pat {
    Pat::Lit(Lit::Int(n))
}

fn value() -> Pat {
    Pat::Bind("value".into())
}

fn arm(pat: Pat, body: Expr) -> Arm {
    let mut names = vec![];
    pat.binders(&mut names);
    let binder_types = (names.into_iter())
        .map(|name| (name.to_owned(), int()))
        .collect();
    Arm {
        pat,
        binder_types,
        guard: None,
        body,
    }
}

fn matched(read: Expr, arms: Vec<Arm>) -> Expr {
    expr(ExprKind::Match(Box::new(read), arms), int())
}

struct Guest {
    store: Store<()>,
    module: Instance,
    run: TypedFunc<(i32, u32), i32>,
}

impl Guest {
    /// `fun index data -> body`, where `get` reads a byte.
    fn new(body: Expr) -> Self {
        let params = vec![parameter("index", int()), parameter("data", bytes())];
        let mut ir = program(vec![("run", lambda(params, body))]);
        ir.modules[0].items.push(Item {
            kind: ItemKind::Foreign(Foreign {
                name: "get".into(),
                source_name: None,
                mode: ForeignMode::Pure,
                binding: Binding::Module {
                    from: "flick:rt".into(),
                    name: "bytesGet".into(),
                },
                stages: vec![false, false],
                dicts: 0,
                arity: 2,
                adapter: Adapter::default(),
                catch: None,
                type_params: vec![],
                ty: Some(fun(&[int(), bytes()], option())),
            }),
            span: span(),
        });
        for (role, name, namespace) in [
            ("bytes", "Bytes", Namespace::Type),
            ("some", "Some", Namespace::Constructor),
            ("none", "None", Namespace::Constructor),
        ] {
            ir.lang.push(LangItem {
                lang: role.into(),
                namespace,
                module: "Example".into(),
                name: name.into(),
                package: None,
            });
        }
        let constructor = |name: &str, fields| ConstructorDecl {
            name: name.into(),
            rep: Rep::Tagged,
            type_params: vec![],
            existentials: vec![],
            constraints: vec![],
            fields,
            record: None,
            record_written_order: None,
            result_args: None,
        };
        ir.modules[0].types.push(TypeDecl {
            name: "MaybeByte".into(),
            params: vec![],
            error: false,
            constructors: vec![
                constructor("None", vec![]),
                constructor("Some", vec![int()]),
            ],
            alias: None,
            foreign_forms: vec![],
        });
        let (mut store, module) = instance_of(&ir, &[("Example".into(), "run".into())]);
        let run = module
            .get_typed_func(&mut store, "Example.run")
            .expect("run");
        Self { store, module, run }
    }

    fn counter(&mut self, name: &str) -> i32 {
        (self.module)
            .get_typed_func::<(), i32>(&mut self.store, name)
            .expect("heap counter")
            .call(&mut self.store, ())
            .expect("count")
    }

    /// `data` without its first `skipped` bytes, still at their address.
    fn view(&mut self, data: &[u8], skipped: u32) -> u32 {
        let alloc = (self.module)
            .get_typed_func(&mut self.store, "cabi_realloc")
            .expect("realloc");
        let at = buffer(&mut self.store, &self.module, &alloc, data, 1);
        let length = u32::try_from(data.len()).expect("small input") - skipped;
        let view = [at + 8 + skipped, length].map(u32::to_le_bytes).concat();
        (self.module)
            .get_memory(&mut self.store, "memory")
            .expect("memory")
            .write(&mut self.store, at as usize, &view)
            .expect("write the view");
        at
    }

    /// The answer, and how many objects the call allocated. None may stay.
    fn run(&mut self, index: i32, data: u32) -> (i32, i32) {
        let live = self.counter("flick_heap_live_objects");
        let taken = self.counter("flick_heap_allocations");
        let answer = (self.run)
            .call(&mut self.store, (index, data))
            .expect("run");
        assert_eq!(self.counter("flick_heap_live_objects"), live, "a leak");
        (answer, self.counter("flick_heap_allocations") - taken)
    }
}

/// Calls `body` with every index around the ends of whole and shifted bytes.
/// `answer` tells the result from the byte Rust finds there; `built` whether
/// the read may allocate.
fn agrees(body: Expr, built: bool, answer: impl Fn(Option<i32>) -> i32) {
    let mut guest = Guest::new(body);
    let input = [13u8, 10, 0, 127, 128, 255];
    for (data, skipped) in [(&input[..], 0), (&input[..], 2), (&input[..], 6), (&[], 0)] {
        let at = guest.view(data, skipped);
        let seen = &data[skipped as usize..];
        for index in (-2..8).chain([i32::MIN, i32::MAX]) {
            let found = (usize::try_from(index).ok())
                .and_then(|i| seen.get(i))
                .map(|&b| i32::from(b));
            let (result, allocations) = guest.run(index, at);
            assert_eq!(result, answer(found), "byte {index} of {seen:?}");
            assert!(built || allocations == 0, "{allocations} for {index}");
            assert!(!built || found.is_none() || allocations > 0, "{index}");
        }
    }
}

#[test]
fn arms_that_take_the_byte_build_no_option() {
    let read = || get(local("index"), data(), false);
    let shown = |found: Option<i32>| found.unwrap_or(-1);
    let taken = || arm(some(value()), local("value"));
    agrees(
        matched(read(), vec![taken(), arm(none(), number(-1))]),
        false,
        shown,
    );
    agrees(
        matched(read(), vec![arm(none(), number(-1)), taken()]),
        false,
        shown,
    );
    agrees(
        matched(read(), vec![taken(), arm(Pat::Wild, number(-1))]),
        false,
        shown,
    );
}

#[test]
fn arms_are_tried_in_order_with_literals_alternatives_and_guards() {
    let large = expr(
        ExprKind::Binary(BinOp::Ge, Box::new(local("value")), Box::new(number(128))),
        named("Prelude", "Bool"),
    );
    let mut guarded = arm(some(value()), add(local("value"), number(1000)));
    guarded.guard = Some(large);
    let arms = vec![
        arm(Pat::Or(vec![some(byte(10)), some(byte(13))]), number(-10)),
        arm(some(Pat::Or(vec![byte(0), byte(1)])), number(-20)),
        guarded,
        arm(Pat::Or(vec![none(), some(byte(127))]), number(-30)),
        arm(some(value()), local("value")),
    ];
    agrees(
        matched(get(local("index"), data(), false), arms),
        false,
        |found| match found {
            Some(10 | 13) => -10,
            Some(0 | 1) => -20,
            Some(b) if b >= 128 => b + 1000,
            None | Some(127) => -30,
            Some(b) => b,
        },
    );
}

#[test]
fn an_arm_may_read_the_same_bytes_again() {
    let next = matched(
        get(add(local("index"), number(0)), data(), false),
        vec![
            arm(
                some(Pat::Bind("again".into())),
                add(local("value"), local("again")),
            ),
            arm(none(), number(-2)),
        ],
    );
    let arms = vec![arm(some(value()), next), arm(none(), number(-1))];
    agrees(
        matched(get(local("index"), data(), false), arms),
        false,
        |found| found.map_or(-1, |b| 2 * b),
    );
}

#[test]
fn an_option_an_arm_names_is_built() {
    let whole = Pat::As(Box::new(some(value())), "whole".into());
    let kept = Arm {
        binder_types: vec![("value".into(), int()), ("whole".into(), option())],
        ..arm(some(value()), number(0))
    };
    let again = matched(
        expr(ExprKind::Local("whole".into()), option()),
        vec![arm(some(value()), local("value")), arm(none(), number(-2))],
    );
    let arms = vec![
        Arm {
            pat: whole,
            body: again,
            ..kept
        },
        arm(none(), number(-1)),
    ];
    agrees(
        matched(get(local("index"), data(), false), arms),
        true,
        |found| found.unwrap_or(-1),
    );
}

/// `let mut at = index`, then a read whose index moves `at` one on, and whose
/// bytes move it ten on: the index tells which of the two ran first.
#[test]
fn the_arguments_run_in_the_order_they_are_written() {
    let at = || expr(ExprKind::Var("at".into()), int());
    let after = |step: i32, value: Expr| {
        let ty = value.ty.clone().expect("typed");
        let step = Stmt::Assign("at".into(), add(at(), number(step)));
        expr(ExprKind::Block(vec![step], Box::new(value)), ty)
    };
    for (piped, moved) in [(false, 1), (true, 11)] {
        let read = get(after(1, at()), after(10, data()), piped);
        let arms = vec![
            arm(some(value()), local("value")),
            arm(none(), add(at(), number(1000))),
        ];
        let start = Stmt::Var {
            name: "at".into(),
            ty: Some(int()),
            value: local("index"),
        };
        let body = expr(
            ExprKind::Block(vec![start], Box::new(matched(read, arms))),
            int(),
        );
        let mut guest = Guest::new(body);
        let input: Vec<u8> = (100..120).collect();
        let data = guest.view(&input, 0);
        assert_eq!(guest.run(3, data), (100 + 3 + moved, 0));
        assert_eq!(guest.run(30, data), (30 + 11 + 1000, 0));
    }
}
