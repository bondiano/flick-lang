//! Parts whose terms are right and whose types are not, and forms that no evidence
//! is about. Each is refused, whatever its evidence says.

use flick_ir::{
    Arith, Arm, BinOp, Expr, ExprKind, Handled, Handler, IrType, Lit, Num, OpArm, OpClass, Param,
    Pat, Program, Stage, Stmt, StorageExpr, StorageOp, TypeInterner, TypeRef,
};

use super::{BUILT, FALLS, arm, block, light, light_type, number, offered, part, refused, typed};
use crate::ir::region::certified::{Denied, Offered};
use crate::ir::region::part_mut;

fn with(kind: ExprKind, like: &Expr) -> Expr {
    Expr::with_ty(kind, like.span, like.ty.clone())
}

fn of(ty: TypeRef, kind: ExprKind) -> Expr {
    Expr::with_ty(kind, light("Red").span, Some(ty))
}

fn float(n: f64) -> Expr {
    with(ExprKind::Lit(Lit::Float(n)), &part("zero", &[0, 2]))
}

fn truth() -> Expr {
    with(ExprKind::Lit(Lit::Bool(true)), &part("said", &[0]))
}

fn ty(e: &Expr) -> TypeRef {
    e.ty.clone().expect("a type")
}

fn binary(op: BinOp, left: Expr, right: Expr, like: &Expr) -> Expr {
    with(ExprKind::Binary(op, Box::new(left), Box::new(right)), like)
}

/// What the host says to `let seen = value` before `Red`.
fn said(value: Expr) -> String {
    let after = block(&[("seen", value)], light("Red"));
    refused(offered(FALLS, after, Offered::EveryCase))
}

#[test]
fn an_operator_has_the_types_of_its_kind() {
    let div = |num| BinOp::Arith(Arith::Div, num);
    let (seven, two) = (|| float(7.0), || float(2.0));
    let why = said(binary(div(Num::Int), seven(), two(), &seven()));
    assert_eq!(
        why,
        "a side of `/` has the type `Prelude.Float`, and not Int"
    );
    let pair = || part("pair", &[0]);
    let wrong = [
        binary(div(Num::Float), number(7), two(), &seven()),
        binary(div(Num::Int), number(7), number(2), &seven()),
        binary(BinOp::Lt, number(7), two(), &truth()),
        binary(BinOp::Lt, pair(), pair(), &truth()),
        binary(BinOp::Lt, number(7), number(2), &number(1)),
        binary(BinOp::Eq, number(7), two(), &truth()),
        // two pairs are equal, and never the same in JavaScript
        binary(BinOp::Same, pair(), pair(), &truth()),
        binary(BinOp::NotSame, seven(), two(), &truth()),
        binary(BinOp::And, number(7), truth(), &truth()),
        binary(BinOp::Concat, number(7), number(2), &number(1)),
        binary(BinOp::ListConcat, number(7), number(7), &number(1)),
        with(ExprKind::Neg(Num::Int, Box::new(seven())), &seven()),
        with(ExprKind::Not(Box::new(number(1))), &truth()),
        with(ExprKind::Ignore(Box::new(number(1))), &number(1)),
    ];
    for e in wrong {
        said(e);
    }
}

#[test]
fn a_record_and_a_list_have_the_types_of_their_parts() {
    let lamp = part("lamp", &[0]);
    let field = |label: &str, like: &Expr| {
        with(ExprKind::Field(Box::new(lamp.clone()), label.into()), like)
    };
    assert!(said(field("dim", &light("Red"))).ends_with("has no field `dim`"));
    said(field("near", &number(1)));
    let update = |label: &str, value| {
        let fields = vec![(label.to_owned(), value)];
        with(ExprKind::Update(Box::new(lamp.clone()), fields), &lamp)
    };
    said(update("dim", light("Red")));
    said(update("near", number(1)));
    let record = |fields: [&str; 2]| {
        let fields = fields.map(|label| (label.to_owned(), light("Red")));
        with(ExprKind::Record(fields.to_vec()), &lamp)
    };
    said(record(["near", "near"]));
    said(with(ExprKind::Record(Vec::new()), &number(1)));
    said(with(ExprKind::List(vec![number(1)]), &number(1)));
    let any = Pat::List(Vec::new(), None);
    let arms = vec![arm(any, light("Red")), arm(Pat::Wild, light("Red"))];
    said(typed(ExprKind::Match(Box::new(number(1)), arms)));
}

/// A backend chooses by them how a value is kept.
#[test]
fn the_types_given_to_a_constructor_and_to_a_function_are_those_around_it() {
    let whole = part("boxed", &[0]);
    let lied = |lie: &dyn Fn(&mut ExprKind)| {
        let mut call = whole.clone();
        let ExprKind::App { func, .. } = &mut call.kind else {
            panic!("{call:?}");
        };
        lie(&mut func.kind);
        let after = block(&[("seen", call)], light("Red"));
        offered(FALLS, after, Offered::EveryCase)
    };
    assert_eq!(lied(&|_| ()).map(|claims| claims.len()), Ok(1));
    let int = || ty(&number(1));
    let why = refused(lied(&|kind| {
        if let ExprKind::Con(own) = kind {
            own.type_args = vec![int()];
        }
    }));
    assert!(why.contains("Lights.Box"), "{why}");
    refused(lied(&|kind| {
        if let ExprKind::Con(own) = kind {
            (own.type_args, own.fields) = (Vec::new(), Vec::new());
        }
    }));

    let arrow = |ty: &TypeRef| TypeInterner::new().fun(ty.clone(), Stage::Pure, ty.clone());
    let keep = |type_args| {
        let keep = ExprKind::Global {
            module: "Lights".into(),
            name: "keep".into(),
            type_args,
        };
        let app = ExprKind::App {
            func: Box::new(of(arrow(&light_type()), keep)),
            arg: Box::new(light("Red")),
            stage: Stage::Pure,
            arg_first: false,
        };
        offered(FALLS, typed(app), Offered::EveryCase)
    };
    assert!(keep(vec![light_type()]).is_ok());
    refused(keep(vec![int()]));
    refused(keep(Vec::new()));
}

/// A function of `Int` is none of any type.
#[test]
fn a_function_of_one_type_is_not_taken_for_one_of_any() {
    let mut types = TypeInterner::new();
    let any = types.var("any");
    let any = types.fun(any.clone(), Stage::Pure, any);
    let any = TypeRef::new(IrType::Forall {
        vars: vec!["any".into()],
        constraints: Vec::new(),
        body: any,
    });
    let param = |name: &str, ty: TypeRef| Param {
        pat: Pat::Bind(name.into()),
        stage: Stage::Pure,
        ty: Some(ty),
        binder_types: Vec::new(),
    };
    let int = ty(&number(1));
    let negated = ExprKind::Neg(
        Num::Int,
        Box::new(with(ExprKind::Local("n".into()), &number(1))),
    );
    let one = ExprKind::Lambda {
        params: vec![param("n", int.clone())],
        body: Box::new(with(negated, &number(1))),
    };
    let one = of(types.fun(int.clone(), Stage::Pure, int), one);
    let all = ExprKind::Lambda {
        params: vec![param("f", any.clone())],
        body: Box::new(light("Red")),
    };
    let app = ExprKind::App {
        func: Box::new(of(types.fun(any, Stage::Pure, light_type()), all)),
        arg: Box::new(one),
        stage: Stage::Pure,
        arg_first: false,
    };
    let why = refused(offered(FALLS, typed(app), Offered::EveryCase));
    assert!(why.contains("call argument"), "{why}");
}

/// Also where no run gets to it: a backend writes code for it.
#[test]
fn a_form_that_no_evidence_reads_is_refused() {
    let unit = || with(ExprKind::Lit(Lit::Unit), &light("Red"));
    let boxed = || Box::new(light("Red"));
    let forms = [
        (ExprKind::Yield(boxed()), "sequence"),
        (
            ExprKind::Generate {
                body: boxed(),
                strict: true,
                sync: false,
                limit: None,
            },
            "sequence",
        ),
        (ExprKind::Unwrap(boxed()), "way out of its function"),
        (
            ExprKind::Storage(Box::new(StorageExpr {
                evidence: None,
                op: StorageOp::AtOnce,
                operands: vec![light("Red")],
            })),
            "memory that it writes to",
        ),
        (
            ExprKind::WithOwnerEvidence(Box::new(unit()), boxed()),
            "owner evidence",
        ),
        (ExprKind::ReadOwnerEvidence, "task and no owner"),
        (ExprKind::Await(boxed()), "task and no owner"),
        (
            ExprKind::Loop {
                condition: Box::new(truth()),
                body: boxed(),
            },
            "loop",
        ),
        (
            ExprKind::Dicts(boxed(), Vec::new()),
            "dictionary, service or label",
        ),
        (
            ExprKind::ServiceTag("Lights.S".into()),
            "dictionary, service or label",
        ),
    ];
    for (kind, name) in forms {
        let dead = ExprKind::If(Box::new(truth()), boxed(), Box::new(typed(kind)));
        let why = refused(offered(FALLS, typed(dead), Offered::EveryCase));
        assert!(why.contains(name), "{name}: {why}");
    }
    let variable = Stmt::Var {
        name: "seen".into(),
        ty: None,
        value: light("Red"),
    };
    let variable = ExprKind::Block(vec![variable], boxed());
    let why = refused(offered(FALLS, typed(variable), Offered::EveryCase));
    assert_eq!(why, "a new part has no variable");
}

/// The arms of an operation are code that the compiler makes up, without types. In
/// a new part two of them could answer one operation, and who reads them takes
/// the first where a backend takes the last.
#[test]
fn a_new_part_handles_no_operation() {
    let answer = |arity| OpArm {
        name: "ask".into(),
        class: OpClass::Tail,
        dicts: 0,
        arity,
        covers: true,
        function: light("Red"),
    };
    let handled = |operations| {
        typed(ExprKind::Handle(Box::new(Handler {
            effects: vec![Handled {
                record: false,
                effect: "Lights.Ask".into(),
                operations,
            }],
            body: light("Red"),
            ret: None,
            errors: Vec::new(),
        })))
    };
    for operations in [vec![answer(1)], vec![answer(1), answer(1)], vec![answer(3)]] {
        let after = handled(operations);
        let why = refused(offered(FALLS, after, Offered::EveryCase));
        assert_eq!(why, "a new part has no handler of operations");
    }
}

/// The IR has no declaration of them to compare with.
#[test]
fn an_operation_and_a_method_are_used_as_before() {
    let ask = ExprKind::Perform {
        effect: "Lights.Ask".into(),
        op: "ask".into(),
        stages: vec![Stage::Pure],
    };
    let why = said(typed(ask));
    assert_eq!(why, "the program has no `Lights.Ask.ask` of this type");
}

/// `NaN` is not equal to itself, so this is `Green` in every program.
#[test]
fn no_value_matches_a_pattern_of_nan() {
    let nan = |sign: f64| Lit::Float(f64::NAN.copysign(sign));
    for sign in [1.0, -1.0] {
        let arms: Vec<Arm> = vec![
            arm(Pat::Lit(nan(sign)), light("Red")),
            arm(Pat::Wild, light("Green")),
        ];
        let value = with(ExprKind::Lit(nan(1.0)), &float(0.0));
        let after = typed(ExprKind::Match(Box::new(value), arms));
        let why = refused(offered(FALLS, after, Offered::EveryCase));
        assert_eq!(why, "no value matches `NaN`");
    }
}

#[test]
fn a_big_integer_has_an_end() {
    let digits = |digits: String| {
        let literal = ExprKind::Lit(Lit::BigInt(digits));
        with(literal, &part("spelled", &[0, 0]))
    };
    let long = format!("0x{}", "f".repeat(100_000));
    assert_eq!(said(digits(long)), "an integer has more than 1000 digits");
    assert_eq!(said(digits("010".into())), "`010` is no integer");
    // and `010` for `10n` itself
    let after = digits("010".into());
    let why = refused(offered(("spelled", &[0, 0]), after, Offered::EveryCase));
    assert_eq!(why, "`010` is no integer");
    let after = block(&[("seen", digits("0xff".into()))], light("Red"));
    assert!(offered(FALLS, after, Offered::EveryCase).is_ok());
}

/// Forty entries of the table of types are enough for one with 2^40 parts, and
/// whoever reads it does not come to an end.
#[test]
fn a_type_has_an_end() {
    let with = |around: usize, parts: usize| {
        let twice = |ty: TypeRef, _| TypeRef::new(IrType::Tuple(vec![ty; parts]));
        let mut program = BUILT.program.clone();
        let lights = (program.modules.iter_mut()).find(|ir| ir.name == "Lights");
        let falls = part_mut(lights.expect("the module"), "falls", &[0]).expect("a part");
        falls.ty = Some((0..around).fold(light_type(), twice));
        Program::from_cbor(&program.to_cbor()).map_err(|why| why.to_string())
    };
    assert!(with(12, 2).is_ok());
    assert!(with(1_000, 1).is_ok());
    for (around, parts) in [(40, 2), (1_100, 1)] {
        let why = with(around, parts).expect_err("too large");
        assert!(why.contains("has more than 131072 parts, or"), "{why}");
    }
}

/// The types of a part are read too: a few functions may take large values.
#[test]
fn the_types_of_a_part_are_work() {
    let twice = |ty: TypeRef, _| TypeRef::new(IrType::Tuple(vec![ty; 2]));
    let large = (0..15).fold(light_type(), twice);
    let result = TypeRef::new(IrType::Fun {
        param: large.clone(),
        stage: Stage::Pure,
        result: light_type(),
    });
    let with = |functions: usize| {
        let param = Param {
            pat: Pat::Wild,
            stage: Stage::Pure,
            ty: Some(large.clone()),
            binder_types: Vec::new(),
        };
        let body = Box::new(light("Red"));
        let params = vec![param];
        let function = of(result.clone(), ExprKind::Lambda { params, body });
        let lets = (0..functions).map(|_| Stmt::Let {
            pat: Pat::Wild,
            binder_types: Vec::new(),
            value: function.clone(),
        });
        let value = Box::new(light("Red"));
        offered(
            FALLS,
            typed(ExprKind::Block(lets.collect(), value)),
            Offered::EveryCase,
        )
    };
    let work = Denied::Work {
        function: "Lights.falls".into(),
    };
    assert_ne!(with(10), Err(work.clone()));
    assert_eq!(with(1_600), Err(work));
}
