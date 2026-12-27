//! Positive unit tests for `#2561` extended pipeline fusion (`Bytes`,
//! `OwnedArray`/`Slice`, `List.take_while`, and `Seq` iterators).

use super::tests::{
    app, bool_ty, global, has_global, has_loop, int_lit, int_ty, lam1, lam2, list_int_ty, local,
    span,
};
use super::{FuseMode, FusedLoopKind, FusionReport, fuse_with_report};
use crate::Known;
use crate::ir::{Arith, BinOp, Expr, ExprKind, IrType, LangItem, Namespace, Num, Stage, TypeRef};

pub(super) fn extended_lang_table() -> Vec<LangItem> {
    let mut table = super::tests::lang_table();
    let val = |lang: &str, module: &str, name: &str| LangItem {
        lang: lang.to_owned(),
        module: module.to_owned(),
        namespace: Namespace::Value,
        name: name.to_owned(),
        package: Some("std".to_owned()),
    };
    let ty = |lang: &str, module: &str, name: &str| LangItem {
        lang: lang.to_owned(),
        module: module.to_owned(),
        namespace: Namespace::Type,
        name: name.to_owned(),
        package: Some("std".to_owned()),
    };
    let con = |lang: &str, module: &str, name: &str| LangItem {
        lang: lang.to_owned(),
        module: module.to_owned(),
        namespace: Namespace::Constructor,
        name: name.to_owned(),
        package: None,
    };
    table.extend([
        con("none", "Prelude", "None"),
        ty("bytes", "Bytes", "Bytes"),
        val("bytes_length", "Bytes", "length"),
        val("bytes_get_proven", "Bytes", "get_proven"),
        ty("seq", "Seq", "Seq"),
        val("seq_from", "Seq", "from"),
        val("seq_range", "Seq", "range"),
        val("seq_range_to", "Seq", "range_to"),
        val("seq_map", "Seq", "map"),
        val("seq_filter", "Seq", "filter"),
        val("seq_take", "Seq", "take"),
        val("seq_collect", "Seq", "to_list"),
    ]);
    table
}

pub(super) fn named_ty(module: &str, name: &str, args: Vec<TypeRef>) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: module.to_owned(),
        name: name.to_owned(),
        args,
    })
}

pub(super) fn bytes_ty() -> TypeRef {
    named_ty("Bytes", "Bytes", Vec::new())
}

pub(super) fn seq_int_ty() -> TypeRef {
    named_ty("Seq", "Seq", vec![int_ty()])
}

pub(super) fn opt_int_ty() -> TypeRef {
    named_ty("Prelude", "Option", vec![int_ty()])
}

pub(super) fn slice_int_ty() -> TypeRef {
    named_ty(
        "OwnedArray.Core",
        "Slice",
        vec![named_ty("$r", "s", Vec::new()), int_ty()],
    )
}

pub(super) fn owned_array_int_ty() -> TypeRef {
    named_ty("OwnedArray.Core", "OwnedArray", vec![int_ty()])
}

pub(super) fn sync_app(func: Expr, arg: Expr, ty: Option<TypeRef>) -> Expr {
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Sync,
            arg_first: false,
        },
        span(),
        ty,
    )
}

pub(super) fn bin_i(op: BinOp, l: Expr, r: Expr, ty: Option<TypeRef>) -> Expr {
    Expr::with_ty(ExprKind::Binary(op, Box::new(l), Box::new(r)), span(), ty)
}

pub(super) fn add_lam() -> Expr {
    lam2(
        "a",
        "x",
        bin_i(
            BinOp::Arith(Arith::Add, Num::Int),
            local("a", Some(int_ty())),
            local("x", Some(int_ty())),
            Some(int_ty()),
        ),
    )
}

pub(super) fn mul2_lam() -> Expr {
    lam1(
        "x",
        bin_i(
            BinOp::Arith(Arith::Mul, Num::Int),
            local("x", Some(int_ty())),
            int_lit(2),
            Some(int_ty()),
        ),
    )
}

pub(super) fn lt_lam(bound: i32) -> Expr {
    lam1(
        "x",
        bin_i(
            BinOp::Lt,
            local("x", Some(int_ty())),
            int_lit(bound),
            Some(bool_ty()),
        ),
    )
}

#[test]
fn fuses_bytes_to_list_and_bytes_to_seq_into_allocation_free_byte_loops() {
    let table = extended_lang_table();
    let known = Known::of(&table);

    let to_list = app(
        global("Bytes", "to_list"),
        local("bs", Some(bytes_ty())),
        Some(list_int_ty()),
    );
    let mapped = app(
        app(global("List", "map"), mul2_lam(), None),
        to_list,
        Some(list_int_ty()),
    );
    let mut expr = app(
        app(
            app(global("List.Core", "fold_left"), add_lam(), None),
            int_lit(0),
            None,
        ),
        mapped,
        Some(int_ty()),
    );
    let mut fresh = 0;
    let mut report = FusionReport::default();
    assert!(fuse_with_report(
        &mut expr,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut report)
    ));
    assert!(has_loop(&expr));
    assert!(!has_global(&expr, "Bytes", "to_list"));
    assert!(has_global(&expr, "Bytes", "length"));
    assert!(has_global(&expr, "Bytes", "get_proven"));
    assert_eq!(report.fused_count, 1);
    assert_eq!(report.loop_count(FusedLoopKind::BytesScalarLoop), 1);

    let to_seq = app(
        global("Bytes", "bytes_to_seq"),
        local("bs", Some(bytes_ty())),
        Some(seq_int_ty()),
    );
    let tw = app(
        app(global("Seq", "take_while"), lt_lam(100), None),
        to_seq,
        Some(seq_int_ty()),
    );
    let mut seq_expr = app(
        app(global("Seq", "any"), lt_lam(5), None),
        tw,
        Some(bool_ty()),
    );
    let mut seq_report = FusionReport::default();
    assert!(fuse_with_report(
        &mut seq_expr,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut seq_report)
    ));
    assert!(!has_global(&seq_expr, "Bytes", "bytes_to_seq"));
    assert!(!has_global(&seq_expr, "Seq", "take_while"));
    assert!(has_global(&seq_expr, "Bytes", "get_proven"));
    assert_eq!(seq_report.loop_count(FusedLoopKind::BytesScalarLoop), 1);
}

#[test]
fn fuses_owned_array_and_slice_pipelines_into_indexed_scalar_loops() {
    let table = extended_lang_table();
    let known = Known::of(&table);

    let slice_list = sync_app(
        global("OwnedArray", "slice_to_list"),
        local("sl", Some(slice_int_ty())),
        Some(list_int_ty()),
    );
    let taken = app(
        app(global("List.Slice", "take_while"), lt_lam(50), None),
        slice_list,
        Some(list_int_ty()),
    );
    let mut sl_expr = app(
        app(
            app(global("List.Core", "fold_left"), add_lam(), None),
            int_lit(0),
            None,
        ),
        taken,
        Some(int_ty()),
    );
    let mut fresh = 0;
    let mut report = FusionReport::default();
    assert!(fuse_with_report(
        &mut sl_expr,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut report)
    ));
    assert!(has_loop(&sl_expr));
    assert!(!has_global(&sl_expr, "OwnedArray", "slice_to_list"));
    assert!(has_global(&sl_expr, "OwnedArray.Core", "raw_slice_length"));
    assert!(has_global(&sl_expr, "OwnedArray.Core", "raw_slice_get"));
    assert_eq!(report.loop_count(FusedLoopKind::OwnedArrayScalarLoop), 1);

    let owned_list = sync_app(
        global("OwnedArray", "into_list"),
        local("arr", Some(owned_array_int_ty())),
        Some(list_int_ty()),
    );
    let mut oa_expr = app(
        app(
            app(global("List.Core", "fold_left"), add_lam(), None),
            int_lit(0),
            None,
        ),
        owned_list,
        Some(int_ty()),
    );
    assert!(fuse_with_report(
        &mut oa_expr,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut report)
    ));
    assert!(!has_global(&oa_expr, "OwnedArray", "into_list"));
    assert!(has_global(&oa_expr, "OwnedArray.Core", "raw_as_slice"));
    assert!(has_global(&oa_expr, "OwnedArray.Core", "raw_slice_get"));
    assert_eq!(report.loop_count(FusedLoopKind::OwnedArrayScalarLoop), 2);
}

#[test]
fn fuses_seq_range_to_from_unfold_singleton_empty_and_seq_to_list_bridge() {
    let table = extended_lang_table();
    let known = Known::of(&table);
    let mut fresh = 0;
    let mut report = FusionReport::default();

    let rto = app(
        app(global("Seq", "range_to"), int_lit(1), None),
        local("n", Some(int_ty())),
        Some(seq_int_ty()),
    );
    let mut e1 = app(
        app(
            app(global("Seq", "fold_pure"), add_lam(), None),
            int_lit(0),
            None,
        ),
        rto,
        Some(int_ty()),
    );
    assert!(fuse_with_report(
        &mut e1,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut report)
    ));
    assert!(!has_global(&e1, "Seq", "range_to"));
    assert_eq!(report.loop_count(FusedLoopKind::ScalarIndexLoop), 1);

    let from = app(global("Seq", "from"), int_lit(10), Some(seq_int_ty()));
    let tk = app(
        app(global("Seq", "take"), int_lit(5), None),
        from,
        Some(seq_int_ty()),
    );
    let mut e2 = app(
        app(global("Seq", "find"), lt_lam(12), None),
        tk,
        Some(opt_int_ty()),
    );
    assert!(fuse_with_report(
        &mut e2,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut report)
    ));
    assert!(!has_global(&e2, "Seq", "from"));
    assert!(!has_global(&e2, "Seq", "find"));
    assert_eq!(report.loop_count(FusedLoopKind::IteratorStateLoop), 1);

    let unfold = app(
        app(global("Seq", "unfold"), local("step", None), None),
        int_lit(0),
        Some(seq_int_ty()),
    );
    let mut e3 = app(global("Seq", "first"), unfold, Some(opt_int_ty()));
    assert!(fuse_with_report(
        &mut e3,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut report)
    ));
    assert!(!has_global(&e3, "Seq", "unfold"));
    assert!(!has_global(&e3, "Seq", "first"));
    assert_eq!(report.loop_count(FusedLoopKind::IteratorStateLoop), 2);

    let srange = app(
        app(global("Seq", "range"), int_lit(0), None),
        local("n", Some(int_ty())),
        Some(seq_int_ty()),
    );
    let smap = app(
        app(global("Seq", "map"), mul2_lam(), None),
        srange,
        Some(seq_int_ty()),
    );
    let slist = app(global("Seq", "to_list"), smap, Some(list_int_ty()));
    let mut e4 = app(
        app(
            app(global("List.Core", "fold_left"), add_lam(), None),
            int_lit(0),
            None,
        ),
        slist,
        Some(int_ty()),
    );
    assert!(fuse_with_report(
        &mut e4,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut report)
    ));
    assert!(!has_global(&e4, "Seq", "to_list"));
    assert!(!has_global(&e4, "Seq", "range"));
    assert_eq!(report.loop_count(FusedLoopKind::ScalarIndexLoop), 2);
}
