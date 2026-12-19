//! Recognition and pair-destructuring callbacks for `List.zip` and
//! `List.zip_with` pipelines (`#2120`).

use super::recognize::{Function2, is_named_lang, list_elem_ty, two_param_irrefutable};
use crate::Known;
use crate::ir::{Expr, ExprKind, IrType, Lang, Lit, Param, Pat, Span, Stage, Stmt, TypeRef};
use crate::opt::fuse::Function;
use crate::opt::inline::exits;
use crate::opt::walk::droppable;

/// Matched `List.zip xs ys` producer.
pub(super) struct ZipMatch {
    pub(super) left: Expr,
    pub(super) right: Expr,
    pub(super) arg_first: bool,
    pub(super) left_elem_ty: Option<TypeRef>,
    pub(super) right_elem_ty: Option<TypeRef>,
    pub(super) out_ty: Option<TypeRef>,
    pub(super) span: Span,
}

/// Matched `List.zip_with ys f xs` producer.
pub(super) struct ZipWithMatch {
    pub(super) left: Expr,
    pub(super) right: Expr,
    pub(super) func: Expr,
    pub(super) af_f: bool,
    pub(super) af_xs: bool,
    pub(super) left_elem_ty: Option<TypeRef>,
    pub(super) right_elem_ty: Option<TypeRef>,
    pub(super) out_elem_ty: Option<TypeRef>,
    pub(super) out_ty: Option<TypeRef>,
    pub(super) span: Span,
}

/// A 1-argument lambda destructuring a 2-tuple directly (`fun (pa, pb) -> body`).
pub(super) struct PairLambda1 {
    pat_a: Pat,
    bt_a: Vec<(String, TypeRef)>,
    pat_b: Pat,
    bt_b: Vec<(String, TypeRef)>,
    body: Expr,
}

/// A 2-argument lambda whose second parameter destructures a 2-tuple
/// (`fun acc (pa, pb) -> body`).
pub(super) struct PairLambda2 {
    pat_acc: Pat,
    bt_acc: Vec<(String, TypeRef)>,
    pat_a: Pat,
    bt_a: Vec<(String, TypeRef)>,
    pat_b: Pat,
    bt_b: Vec<(String, TypeRef)>,
    body: Expr,
}

/// Prepared unary step callback: either a pair-destructuring lambda (avoiding
/// tuple construction) or a standard unary [`Function`].
pub(super) enum StepFn1 {
    Unary(Function),
    Pair(Box<PairLambda1>),
}

/// Prepared binary step callback for `fold_left`.
pub(super) enum StepFn2 {
    Binary(Function2),
    Pair(Box<PairLambda2>),
}

impl StepFn1 {
    pub(super) fn of(
        f: Expr,
        in_place: bool,
        allow_pair: bool,
        fresh: &mut usize,
        hoisted: &mut Vec<Stmt>,
    ) -> Self {
        if in_place
            && allow_pair
            && let Some(pl) = pair_lambda1(&f)
        {
            return Self::Pair(Box::new(pl));
        }
        Self::Unary(Function::of(f, in_place, fresh, hoisted))
    }

    pub(super) fn apply(&self, arg: Expr) -> Expr {
        match self {
            Self::Unary(f) => f.apply(arg),
            Self::Pair(pl) => pl.apply_tuple(arg),
        }
    }
}

impl StepFn2 {
    pub(super) fn of(
        f: Expr,
        in_place: bool,
        allow_pair: bool,
        fresh: &mut usize,
        hoisted: &mut Vec<Stmt>,
    ) -> Self {
        if in_place
            && allow_pair
            && let Some(pl) = pair_lambda2(&f)
        {
            return Self::Pair(Box::new(pl));
        }
        Self::Binary(Function2::of(f, in_place, fresh, hoisted))
    }

    pub(super) fn apply(&self, acc: Expr, elem: Expr) -> Expr {
        match self {
            Self::Binary(f) => f.apply(acc, elem),
            Self::Pair(pl) => pl.apply_tuple(acc, elem),
        }
    }
}

fn filter_binder_types(pat: &Pat, param: &Param) -> Vec<(String, TypeRef)> {
    let mut names = Vec::new();
    pat.binders(&mut names);
    param
        .binder_types
        .iter()
        .filter(|(n, _)| names.contains(&n.as_str()))
        .cloned()
        .collect()
}

fn bind_pat_stmt(pat: &Pat, bt: &[(String, TypeRef)], val: Expr) -> Option<Stmt> {
    match pat {
        Pat::Wild | Pat::Lit(Lit::Unit) => (!droppable(&val)).then_some(Stmt::Expr(val)),
        Pat::Bind(n) => {
            let bts = if bt.is_empty() {
                val.ty.clone().map_or_default(|t| vec![(n.clone(), t)])
            } else {
                bt.to_vec()
            };
            Some(Stmt::let_typed(Pat::Bind(n.clone()), bts, val))
        }
        _ => Some(Stmt::let_typed(pat.clone(), bt.to_vec(), val)),
    }
}

impl PairLambda1 {
    pub(super) fn apply_pair(&self, x: Expr, y: Expr) -> Expr {
        let span = x.span;
        let mut stmts = Vec::with_capacity(2);
        if let Some(s) = bind_pat_stmt(&self.pat_a, &self.bt_a, x) {
            stmts.push(s);
        }
        if let Some(s) = bind_pat_stmt(&self.pat_b, &self.bt_b, y) {
            stmts.push(s);
        }
        let res_ty = self.body.ty.clone();
        if stmts.is_empty() {
            self.body.clone()
        } else {
            Expr::with_ty(
                ExprKind::Block(stmts, Box::new(self.body.clone())),
                span,
                res_ty,
            )
        }
    }

    fn apply_tuple(&self, tup: Expr) -> Expr {
        let span = tup.span;
        let mut bt = self.bt_a.clone();
        bt.extend(self.bt_b.iter().cloned());
        let pat = Pat::Tuple(vec![self.pat_a.clone(), self.pat_b.clone()]);
        let res_ty = self.body.ty.clone();
        Expr::with_ty(
            ExprKind::Block(
                vec![Stmt::let_typed(pat, bt, tup)],
                Box::new(self.body.clone()),
            ),
            span,
            res_ty,
        )
    }
}

impl PairLambda2 {
    pub(super) fn apply_pair(&self, acc: Expr, x: Expr, y: Expr) -> Expr {
        let span = x.span;
        let mut stmts = Vec::with_capacity(3);
        if let Some(s) = bind_pat_stmt(&self.pat_acc, &self.bt_acc, acc) {
            stmts.push(s);
        }
        if let Some(s) = bind_pat_stmt(&self.pat_a, &self.bt_a, x) {
            stmts.push(s);
        }
        if let Some(s) = bind_pat_stmt(&self.pat_b, &self.bt_b, y) {
            stmts.push(s);
        }
        let res_ty = self.body.ty.clone();
        if stmts.is_empty() {
            self.body.clone()
        } else {
            Expr::with_ty(
                ExprKind::Block(stmts, Box::new(self.body.clone())),
                span,
                res_ty,
            )
        }
    }

    fn apply_tuple(&self, acc: Expr, tup: Expr) -> Expr {
        let span = tup.span;
        let mut stmts = Vec::with_capacity(2);
        if let Some(s) = bind_pat_stmt(&self.pat_acc, &self.bt_acc, acc) {
            stmts.push(s);
        }
        let mut bt = self.bt_a.clone();
        bt.extend(self.bt_b.iter().cloned());
        let pat = Pat::Tuple(vec![self.pat_a.clone(), self.pat_b.clone()]);
        stmts.push(Stmt::let_typed(pat, bt, tup));
        let res_ty = self.body.ty.clone();
        Expr::with_ty(
            ExprKind::Block(stmts, Box::new(self.body.clone())),
            span,
            res_ty,
        )
    }
}

pub(super) fn has_pair_lambda1(f: &Expr) -> bool {
    pair_lambda1(f).is_some()
}

fn pair_lambda1(f: &Expr) -> Option<PairLambda1> {
    let ExprKind::Lambda { params, body } = &f.kind else {
        return None;
    };
    let [p] = &params[..] else {
        return None;
    };
    if p.stage != Stage::Pure || exits(body) {
        return None;
    }
    let Pat::Tuple(pats) = &p.pat else {
        return None;
    };
    let [pa, pb] = &pats[..] else {
        return None;
    };
    if !pa.irrefutable() || !pb.irrefutable() {
        return None;
    }
    Some(PairLambda1 {
        pat_a: pa.clone(),
        bt_a: filter_binder_types(pa, p),
        pat_b: pb.clone(),
        bt_b: filter_binder_types(pb, p),
        body: (**body).clone(),
    })
}

fn pair_lambda2(f: &Expr) -> Option<PairLambda2> {
    let (p1, p2, body) = two_param_irrefutable(f)?;
    let Pat::Tuple(pats) = &p2.pat else {
        return None;
    };
    let [pa, pb] = &pats[..] else {
        return None;
    };
    if !pa.irrefutable() || !pb.irrefutable() {
        return None;
    }
    Some(PairLambda2 {
        pat_acc: p1.pat.clone(),
        bt_acc: filter_binder_types(&p1.pat, p1),
        pat_a: pa.clone(),
        bt_a: filter_binder_types(pa, p2),
        pat_b: pb.clone(),
        bt_b: filter_binder_types(pb, p2),
        body: body.clone(),
    })
}

pub(super) fn zip_lang_ready(lang: &Known<'_>) -> bool {
    lang.get(Lang::ListLength).is_some()
        && lang.get(Lang::ListGet).is_some()
        && lang.get(Lang::Option).is_some()
        && lang.get(Lang::Some).is_some()
}

pub(super) fn match_zip(e: &Expr, lang: &Known<'_>) -> Option<ZipMatch> {
    if !zip_lang_ready(lang) {
        return None;
    }
    let ExprKind::App {
        func: inner,
        arg: right,
        stage: Stage::Pure,
        arg_first,
    } = &e.kind
    else {
        return None;
    };
    let ExprKind::App {
        func: head,
        arg: left,
        stage: Stage::Pure,
        ..
    } = &inner.kind
    else {
        return None;
    };
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if !lang.is(Lang::ListZip, module, name) {
        return None;
    }
    let left_elem_ty = list_elem_ty(left.ty.as_ref(), lang);
    let right_elem_ty = list_elem_ty(right.ty.as_ref(), lang);
    Some(ZipMatch {
        left: (**left).clone(),
        right: (**right).clone(),
        arg_first: *arg_first,
        left_elem_ty,
        right_elem_ty,
        out_ty: e.ty.clone(),
        span: e.span,
    })
}

pub(super) fn match_zip_with(e: &Expr, lang: &Known<'_>) -> Option<ZipWithMatch> {
    if !zip_lang_ready(lang) {
        return None;
    }
    let ExprKind::App {
        func: mid,
        arg: left,
        stage: Stage::Pure,
        arg_first: af_xs,
    } = &e.kind
    else {
        return None;
    };
    let ExprKind::App {
        func: inner,
        arg: func,
        stage: Stage::Pure,
        arg_first: af_f,
    } = &mid.kind
    else {
        return None;
    };
    let ExprKind::App {
        func: head,
        arg: right,
        stage: Stage::Pure,
        ..
    } = &inner.kind
    else {
        return None;
    };
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if !lang.is(Lang::ListZipWith, module, name) {
        return None;
    }
    let left_elem_ty = list_elem_ty(left.ty.as_ref(), lang);
    let right_elem_ty = list_elem_ty(right.ty.as_ref(), lang);
    let out_elem_ty = list_elem_ty(e.ty.as_ref(), lang);
    Some(ZipWithMatch {
        left: (**left).clone(),
        right: (**right).clone(),
        func: (**func).clone(),
        af_f: *af_f,
        af_xs: *af_xs,
        left_elem_ty,
        right_elem_ty,
        out_elem_ty,
        out_ty: e.ty.clone(),
        span: e.span,
    })
}

/// Recognizes canonical total 2-argument standard library functions (such as
/// `Int.bit_and`, `Int.bit_or`, `Int.bit_xor`, `Int.min`, `Int.max`) so
/// `List.fold_left Int.bit_or 0 (List.zip_with b Int.bit_xor a)` fuses cleanly.
pub(super) fn is_total_binary_global(e: &Expr, lang: &Known<'_>) -> bool {
    let ExprKind::Global { module, name, .. } = &e.kind else {
        return false;
    };
    if module == "Int"
        && lang.builtin("Int")
        && matches!(
            name.as_str(),
            "bit_and" | "bit_or" | "bit_xor" | "min" | "max"
        )
    {
        return true;
    }
    if let Some(ty) = e.ty.as_ref()
        && let IrType::Fun { param, .. } = &**ty
        && is_named_lang(param, Lang::Int, lang)
    {
        return lang.is(Lang::Add, module, name)
            || lang.is(Lang::Sub, module, name)
            || lang.is(Lang::Mul, module, name);
    }
    false
}

pub(super) fn rewrap_zip(z: ZipMatch, lang: &Known<'_>) -> Expr {
    let (m, n) = lang.get(Lang::ListZip).expect("matched zip");
    let global = Expr::new(
        ExprKind::Global {
            module: m.to_owned(),
            name: n.to_owned(),
            type_args: Vec::new(),
        },
        z.span,
    );
    let app1 = Expr::new(
        ExprKind::App {
            func: Box::new(global),
            arg: Box::new(z.left),
            stage: Stage::Pure,
            arg_first: false,
        },
        z.span,
    );
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(app1),
            arg: Box::new(z.right),
            stage: Stage::Pure,
            arg_first: z.arg_first,
        },
        z.span,
        z.out_ty,
    )
}

pub(super) fn rewrap_zip_with(zw: ZipWithMatch, lang: &Known<'_>) -> Expr {
    let (m, n) = lang.get(Lang::ListZipWith).expect("matched zip_with");
    let global = Expr::new(
        ExprKind::Global {
            module: m.to_owned(),
            name: n.to_owned(),
            type_args: Vec::new(),
        },
        zw.span,
    );
    let app1 = Expr::new(
        ExprKind::App {
            func: Box::new(global),
            arg: Box::new(zw.right),
            stage: Stage::Pure,
            arg_first: false,
        },
        zw.span,
    );
    let app2 = Expr::new(
        ExprKind::App {
            func: Box::new(app1),
            arg: Box::new(zw.func),
            stage: Stage::Pure,
            arg_first: zw.af_f,
        },
        zw.span,
    );
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(app2),
            arg: Box::new(zw.left),
            stage: Stage::Pure,
            arg_first: zw.af_xs,
        },
        zw.span,
        zw.out_ty,
    )
}
