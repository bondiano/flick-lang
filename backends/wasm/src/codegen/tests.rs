//! Exercise the machine code with independent runtime inputs.

use std::collections::BTreeMap;

use flick_ir::{
    Arith, BinOp, Exports, Expr, ExprKind, FileId, Initialization, IrType, Item, ItemKind,
    LangItem, Lit, Module, Namespace, Num, Param, Pat, Program, Span, Stage, TypeRef,
};
use wasmtime::{Engine, Instance, Store};

mod optimize;
mod ownership_evidence;

use super::emit;

fn span() -> Span {
    Span::new(FileId::new(0), 7, 18)
}

fn int() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Numbers".into(),
        name: "Signed".into(),
        args: vec![],
    })
}

fn expr(kind: ExprKind, ty: TypeRef) -> Expr {
    Expr::with_ty(kind, span(), Some(ty))
}

fn parameter(name: &str, ty: TypeRef) -> Param {
    Param {
        pat: Pat::Bind(name.into()),
        stage: Stage::Pure,
        ty: Some(ty.clone()),
        binder_types: vec![(name.into(), ty)],
    }
}

fn lambda(params: Vec<Param>, body: Expr) -> Expr {
    let ty = params.iter().rev().fold(
        body.ty.clone().expect("typed function result"),
        |result, p| {
            TypeRef::new(IrType::Fun {
                param: p.ty.clone().expect("typed parameter"),
                result,
                stage: Stage::Pure,
            })
        },
    );
    expr(
        ExprKind::Lambda {
            params,
            body: Box::new(body),
        },
        ty,
    )
}

fn local(name: &str) -> Expr {
    expr(ExprKind::Local(name.into()), int())
}

fn program(entries: Vec<(&str, Expr)>) -> Program {
    let module = Module {
        builtin: false,
        name: "Example".into(),
        items: entries
            .into_iter()
            .map(|(name, body)| Item {
                kind: ItemKind::Value {
                    name: name.into(),
                    dicts: vec![],
                    type_params: vec![],
                    dict_constraints: vec![],
                    ty: body.ty.clone(),
                    inline: None,
                    optimize: None,
                    body,
                },
                span: span(),
            })
            .collect(),
        types: vec![],
        preambles: vec![],
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
    };
    Program::new(
        "test",
        vec![module],
        vec![LangItem {
            lang: "int".into(),
            namespace: Namespace::Type,
            module: "Numbers".into(),
            name: "Signed".into(),
            package: None,
        }],
        &|_| "src/Example.fl".into(),
    )
}

fn instance(name: &str, body: Expr) -> (Store<()>, Instance) {
    let ir = program(vec![(name, body)]);
    instance_of(&ir, &[("Example".into(), name.into())])
}

fn instance_of(ir: &Program, roots: &[(String, String)]) -> (Store<()>, Instance) {
    let bytes = emit(ir, roots).expect("emit Wasm");
    let engine = Engine::default();
    let module = wasmtime::Module::new(&engine, bytes).expect("validate native Wasm code");
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &module, &[]).expect("instantiate without imports");
    (store, instance)
}

#[test]
fn runtime_inputs_follow_flick_integer_division() {
    let body = expr(
        ExprKind::Binary(
            BinOp::Arith(Arith::Div, Num::Int),
            Box::new(local("x")),
            Box::new(local("y")),
        ),
        int(),
    );
    let (mut store, module) = instance(
        "divide",
        lambda(vec![parameter("x", int()), parameter("y", int())], body),
    );
    let divide = module
        .get_typed_func::<(i32, i32), i32>(&mut store, "Example.divide")
        .expect("Wasm export with expected signature");
    for (x, y, expected) in [
        (31, 5, 6),
        (-31, 5, -6),
        (9, 0, 0),
        (i32::MIN, -1, i32::MIN),
    ] {
        assert_eq!(
            divide
                .call(&mut store, (x, y))
                .expect("call generated Wasm"),
            expected
        );
    }
}

#[test]
fn closed_records_use_resolved_offsets_and_keep_evaluation_order() {
    let ty = TypeRef::new(IrType::Record {
        fields: vec![("a".into(), int()), ("z".into(), int())],
        tail: None,
    });
    let record = expr(
        ExprKind::Record(vec![
            ("z".into(), local("x")),
            ("a".into(), expr(ExprKind::Lit(Lit::Int(17)), int())),
        ]),
        ty,
    );
    let z = record.read_field("z".into(), span());
    let (mut store, module) = instance("z", lambda(vec![parameter("x", int())], z));
    let read = module
        .get_typed_func::<i32, i32>(&mut store, "Example.z")
        .expect("Wasm export with expected signature");
    for x in [9, -4, i32::MAX] {
        assert_eq!(read.call(&mut store, x).expect("call generated Wasm"), x);
    }
}

fn call(function: Expr, argument: Expr, result: TypeRef) -> Expr {
    expr(
        ExprKind::App {
            func: Box::new(function),
            arg: Box::new(argument),
            stage: Stage::Pure,
            arg_first: false,
        },
        result,
    )
}

fn add(a: Expr, b: Expr) -> Expr {
    expr(
        ExprKind::Binary(BinOp::Arith(Arith::Add, Num::Int), Box::new(a), Box::new(b)),
        int(),
    )
}

#[test]
fn a_curried_closure_captures_the_runtime_argument() {
    let capture = lambda(vec![parameter("y", int())], add(local("x"), local("y")));
    let add_seven = call(capture, expr(ExprKind::Lit(Lit::Int(7)), int()), int());
    let (mut store, module) = instance("add_seven", lambda(vec![parameter("x", int())], add_seven));
    let f = module
        .get_typed_func::<i32, i32>(&mut store, "Example.add_seven")
        .expect("Wasm export with expected signature");
    let mark = module
        .get_typed_func::<(), i32>(&mut store, "flick_arena_mark")
        .expect("Wasm export with expected signature");
    let first = mark.call(&mut store, ()).expect("call generated Wasm");
    for x in [-12, 42, i32::MAX] {
        assert_eq!(
            f.call(&mut store, x).expect("call generated Wasm"),
            x.wrapping_add(7)
        );
        assert_eq!(
            mark.call(&mut store, ()).expect("call generated Wasm"),
            first
        );
    }
}

#[test]
fn matching_a_list_checks_length_before_reading_and_returns_the_head() {
    use flick_ir::Arm;
    let list = TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "List".into(),
        args: vec![int()],
    });
    let xs = expr(ExprKind::Local("xs".into()), list.clone());
    let head = expr(
        ExprKind::Match(
            Box::new(xs),
            vec![
                Arm {
                    pat: Pat::List(vec![Pat::Bind("head".into())], Some(Box::new(Pat::Wild))),
                    binder_types: vec![("head".into(), int())],
                    guard: None,
                    body: local("head"),
                },
                Arm {
                    pat: Pat::Wild,
                    binder_types: vec![],
                    guard: None,
                    body: expr(ExprKind::Lit(Lit::Int(-1)), int()),
                },
            ],
        ),
        int(),
    );
    let (mut store, module) = instance("head", lambda(vec![parameter("xs", list)], head));
    let f = module
        .get_typed_func::<i32, i32>(&mut store, "Example.head")
        .expect("Wasm export with expected signature");
    let alloc = module
        .get_typed_func::<(i32, i32, i32, i32), i32>(&mut store, "cabi_realloc")
        .expect("Wasm export with expected signature");
    let memory = module
        .get_memory(&mut store, "memory")
        .expect("Wasm export with expected signature");
    let ptr = alloc
        .call(&mut store, (0, 0, 4, 12))
        .expect("call generated Wasm");
    let desc = usize::try_from(ptr).expect("call generated Wasm");
    memory
        .write(&mut store, desc, &(ptr + 8).to_le_bytes())
        .expect("guest memory write");
    memory
        .write(&mut store, desc + 4, &0i32.to_le_bytes())
        .expect("guest memory write");
    assert_eq!(f.call(&mut store, ptr).expect("call generated Wasm"), -1);
    memory
        .write(&mut store, desc + 4, &1i32.to_le_bytes())
        .expect("guest memory write");
    memory
        .write(&mut store, desc + 8, &(-123i32).to_le_bytes())
        .expect("guest memory write");
    assert_eq!(f.call(&mut store, ptr).expect("call generated Wasm"), -123);
}

#[test]
fn one_million_saturated_tail_calls_preserve_the_stack_and_arena() {
    let literal = |n| expr(ExprKind::Lit(Lit::Int(n)), int());
    let function_type = lambda(vec![parameter("n", int())], literal(0))
        .into_parts()
        .2
        .expect("typed lambda");
    let target = expr(
        ExprKind::Global {
            module: "Example".into(),
            name: "countdown".into(),
            type_args: vec![],
        },
        function_type,
    );
    let next = add(local("n"), literal(-1));
    let finished = expr(
        ExprKind::Binary(BinOp::Eq, Box::new(local("n")), Box::new(literal(0))),
        TypeRef::new(IrType::Named {
            module: "Prelude".into(),
            name: "Bool".into(),
            args: vec![],
        }),
    );
    let body = expr(
        ExprKind::If(
            Box::new(finished),
            Box::new(literal(77)),
            Box::new(call(target, next, int())),
        ),
        int(),
    );
    let (mut store, module) = instance("countdown", lambda(vec![parameter("n", int())], body));
    let countdown = module
        .get_typed_func::<i32, i32>(&mut store, "Example.countdown")
        .expect("countdown export");
    let mark = module
        .get_typed_func::<(), i32>(&mut store, "flick_arena_mark")
        .expect("arena mark");
    let before = mark.call(&mut store, ()).expect("initial arena mark");
    assert_eq!(
        countdown
            .call(&mut store, 1_000_000)
            .expect("tail calls complete"),
        77
    );
    assert_eq!(mark.call(&mut store, ()).expect("final arena mark"), before);
}

#[test]
fn unused_builtin_storage_does_not_change_the_wasm_profile() {
    let one = expr(ExprKind::Lit(Lit::Int(1)), int());
    let mut source = program(vec![("entry", one.clone())]);
    let region = expr(
        ExprKind::Storage(Box::new(flick_ir::StorageExpr {
            evidence: None,
            op: flick_ir::StorageOp::Region { region: "s".into() },
            operands: vec![one],
        })),
        int(),
    );
    let mut unused = program(vec![("unused", region)]).modules.remove(0);
    unused.name = "Unused".into();
    unused.builtin = true;
    source.modules.push(unused);
    assert!(source.storage_requirements().is_empty());
    let roots = [("Example".into(), "entry".into())];
    super::check(&source, &roots).expect("pure check");
    emit(&source, &roots).expect("pure emission");
}

#[test]
fn unsupported_task_and_storage_report_the_same_span_in_check_and_emission() {
    let value = expr(ExprKind::Lit(Lit::Int(1)), int());
    let task = ExprKind::Task(Box::new(value.clone()));
    let storage = |op| {
        ExprKind::Storage(Box::new(flick_ir::StorageExpr {
            evidence: None,
            op,
            operands: vec![value.clone()],
        }))
    };
    let transfer = storage(flick_ir::StorageOp::Transfer);
    let atomic = storage(flick_ir::StorageOp::Atomic {
        owner: flick_ir::StorageOwner::Local("s".into()),
        field: "n".into(),
        access: flick_ir::AtomicAccess::Load(flick_ir::StorageOrder::Relaxed),
    });
    let roots = [("Example".into(), "entry".into())];
    for (kind, name) in [(task, "task"), (transfer, "storage"), (atomic, "storage")] {
        let source = program(vec![("entry", expr(kind, int()))]);
        let expected = super::CodegenError {
            code: "P012",
            span: Some(span()),
            message: format!("unsupported Wasm seed expression: {name}"),
        };
        assert_eq!(super::check(&source, &roots), Err(expected.clone()));
        assert_eq!(emit(&source, &roots), Err(expected));
    }
}

#[test]
fn a_pool_slot_is_refused_by_name_in_check_and_emission() {
    let slot = ExprKind::Storage(Box::new(flick_ir::StorageExpr {
        evidence: None,
        op: flick_ir::StorageOp::SlotLength,
        operands: vec![expr(ExprKind::Lit(Lit::Int(1)), int())],
    }));
    let source = program(vec![("entry", expr(slot, int()))]);
    let roots = [("Example".into(), "entry".into())];
    let expected = super::CodegenError {
        code: "P012",
        span: Some(span()),
        message: "direct Wasm does not support arenas or buffer pools: a pool slot needs the vm, \
                  js or go target"
            .into(),
    };
    assert_eq!(super::check(&source, &roots), Err(expected.clone()));
    assert_eq!(emit(&source, &roots), Err(expected));
}

#[test]
fn independently_allocated_records_compare_by_contents() {
    let ty = TypeRef::new(IrType::Record {
        fields: vec![("field".into(), int())],
        tail: None,
    });
    let record = |x| {
        expr(
            ExprKind::Record(vec![("field".into(), local(x))]),
            ty.clone(),
        )
    };
    let bool_ty = TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Bool".into(),
        args: vec![],
    });
    let same = expr(
        ExprKind::Binary(BinOp::Eq, Box::new(record("a")), Box::new(record("b"))),
        bool_ty,
    );
    let (mut store, module) = instance(
        "same",
        lambda(vec![parameter("a", int()), parameter("b", int())], same),
    );
    let f = module
        .get_typed_func::<(i32, i32), i32>(&mut store, "Example.same")
        .expect("comparison");
    assert_eq!(f.call(&mut store, (-17, -17)).expect("equal"), 1);
    assert_eq!(f.call(&mut store, (-17, 5)).expect("unequal"), 0);
}

mod byte_match;
mod heap;
mod kernels;
mod managed_values;
mod no_alloc;

#[test]
fn empty_list_in_a_generalized_record_survives_a_concrete_use() {
    let list = |element| {
        TypeRef::new(IrType::Named {
            module: "Prelude".into(),
            name: "List".into(),
            args: vec![element],
        })
    };
    let row = |ty| {
        TypeRef::new(IrType::Record {
            fields: vec![("headers".into(), ty)],
            tail: None,
        })
    };
    let abstract_list = list(TypeRef::new(IrType::Var("a".into())));
    let value = expr(
        ExprKind::Record(vec![(
            "headers".into(),
            expr(ExprKind::List(vec![]), abstract_list.clone()),
        )]),
        row(abstract_list),
    );
    let concrete = list(int());
    let fields = expr(ExprKind::Local("request".into()), row(concrete.clone()))
        .read_field("headers".into(), span());
    let block = expr(
        ExprKind::Block(
            vec![flick_ir::Stmt::let_bind(Pat::Bind("request".into()), value)],
            Box::new(fields),
        ),
        concrete,
    );
    let (mut store, module) = instance("headers", block);
    let ptr = module
        .get_typed_func::<(), u32>(&mut store, "Example.headers")
        .expect("headers export")
        .call(&mut store, ())
        .expect("read closed record") as usize;
    let mem = module
        .get_memory(&mut store, "memory")
        .expect("linear memory")
        .data(&store);
    assert_eq!(
        u32::from_le_bytes(mem[ptr + 4..ptr + 8].try_into().expect("list length")),
        0
    );
}

mod operator_section;
mod variants;

#[test]
fn direct_emission_cannot_skip_a_mandatory_request_on_a_builtin_root() {
    use flick_ir::{MemoryEvidence, MemoryProperty, StorageExpr, StorageOp, StorageOwner};
    let op = StorageOp::ArrayLoad {
        owner: StorageOwner::Local("s".into()),
    };
    let mut request = MemoryEvidence::access(&op).expect("reader");
    request.required.push(MemoryProperty::Alignment(32));
    let local = ExprKind::Storage(Box::new(StorageExpr {
        evidence: Some(Box::new(request)),
        op,
        operands: vec![
            expr(ExprKind::Lit(Lit::Int(1)), int()),
            expr(ExprKind::Lit(Lit::Int(0)), int()),
        ],
    }));
    let mut source = program(vec![("entry", expr(local, int()))]);
    source.modules[0].builtin = true;
    let roots = [("Example".into(), "entry".into())];
    let error = super::check(&source, &roots).expect_err("missing alignment");
    assert_eq!(error.span, Some(span()));
    assert!(error.message.contains("memory.alignment"), "{error:?}");
    assert_eq!(emit(&source, &roots), Err(error));
}

#[test]
fn only_unused_unconstrained_sync_binders_are_erased_for_wasm_layout() {
    use flick_ir::{Constraint, TypeInterner};

    let mut types = TypeInterner::new();
    let bound = types.var("s");
    let writer = |param, stage, constraints| {
        TypeRef::new(IrType::Forall {
            vars: vec!["s".into()],
            constraints,
            body: TypeRef::new(IrType::Fun {
                param,
                stage,
                result: int(),
            }),
        })
    };
    let dictionary = Constraint {
        module: "Example".into(),
        class: "Write".into(),
        args: vec![bound.clone()],
        quantified: None,
    };
    let open = TypeRef::new(IrType::Record {
        fields: vec![],
        tail: Some("s".into()),
    });
    let element = types.named("Example", "Slot", vec![bound]);
    for param in [
        writer(int(), Stage::Pure, vec![]),
        writer(int(), Stage::Sync, vec![dictionary]),
        writer(element, Stage::Sync, vec![]),
        writer(open, Stage::Sync, vec![]),
    ] {
        let ty = types.fun(param, Stage::Pure, int());
        assert_eq!(super::storage::signature(&ty, &mut types), ty);
    }
    let param = writer(int(), Stage::Sync, vec![]);
    let ty = types.fun(param, Stage::Pure, int());
    let erased = types.fun(int(), Stage::Sync, int());
    let expected = types.fun(erased, Stage::Pure, int());
    assert_eq!(super::storage::signature(&ty, &mut types), expected);
}
