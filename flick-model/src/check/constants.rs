//! The constants of Γ₀ (`docs/formal/core.md` §1.5) and the operators.

use std::rc::Rc;
use std::slice;

use flick_core::numeric::{Num, NumLang};
use flick_ir::StorageFieldMode;

use super::expr::{list, mono, option, prelude, runtime, scheme, seq, var};
use super::generalize::{params, substitute};
use super::{Check, Checker, error};
use crate::syntax::{Const, Path, Prim, Term};
use crate::translate::types::Types;
use crate::types::{Caps, Kind, Row, Scheme, Stage, Type, Var};

impl Checker<'_> {
    fn row_field_const(&mut self, mode: StorageFieldMode) -> Check<Type> {
        let class = match mode {
            StorageFieldMode::Plain => "HasField",
            StorageFieldMode::Mutable => "HasMutableField",
            StorageFieldMode::Atomic => "HasAtomicField",
            StorageFieldMode::Publication => {
                return error("RowField", "publication slot has no row relation");
            }
        };
        let (l, r, a) = (self.fresh(), self.fresh(), self.fresh());
        let d = Type::Dict(Path::new("Record", class), Rc::from([l, r, a]));
        self.row_fields.push((mode, d.clone()));
        Ok(d)
    }

    /// The constants of Γ₀ (§1.5) and the operators.
    #[allow(clippy::too_many_lines)]
    pub(super) fn constant(&mut self, c: &Const) -> Check<Type> {
        let none = Row::none;
        let a = || var("a");
        let s = match c {
            Const::Storage(_) => return error("Storage", "missing operands"),
            Const::Label(name) => {
                return Ok(Type::app(Type::con("Record", "Label"), Types::symbol(name)));
            }
            Const::RowField(mode) => return self.row_field_const(*mode),
            Const::RowPrimitive(prim) => return Ok(self.row_primitive_const(*prim)),
            Const::RefMake | Const::RefGet | Const::RefSet => {
                ref_constant(c, Row::alloc(), Row::state())
            }
            Const::CellMake | Const::CellGet | Const::CellSet => ref_constant(c, none(), none()),
            Const::Raise => {
                let e = Row::var(Var::Named("e".into()));
                scheme(
                    &[("e", Kind::Errors), ("a", Kind::Type)],
                    Type::fun(Type::Errors(e.clone()), runtime(none(), e), a()),
                )
            }
            Const::SeqIter
            | Const::SeqThunk
            | Const::SeqNext
            | Const::SeqSync
            | Const::SeqFlatMapSync => seq_constant(c),
            // `∀p̄. Unit →R⟨S p̄⟩ S.Impl p̄`, and so the layers of `S`
            Const::Ask(s) => {
                let (vars, sp) = self.service_row(s);
                Scheme::new(
                    vars,
                    Type::fun(
                        prelude("Unit"),
                        runtime(sp.clone(), none()),
                        Type::Impl(none(), sp),
                    ),
                )
            }
            Const::LayerSucceed(s) => {
                let (mut vars, sp) = self.service_row(s);
                let ri = Row::var(Var::Named("%ri".into()));
                vars.push(("%ri".into(), Kind::Services));
                let s = self.live_scheme(&Scheme::new(
                    vars,
                    Type::fun(
                        Type::Impl(ri.clone(), sp.clone()),
                        Stage::Pure,
                        Type::Layer(ri, none(), sp),
                    ),
                ));
                let inst = self.instance_of(s);
                if let Type::Fun(arg, _, _) = &inst
                    && let Type::Impl(ri_meta, _) = &**arg
                {
                    self.within(ri_meta, &Row::io())?;
                }
                return Ok(inst);
            }
            Const::LayerEffect(s) => {
                // named apart from the service's parameters
                let (mut vars, sp) = self.service_row(s);
                let (r, ri2, e) = (
                    Row::var(Var::Named("%r".into())),
                    Row::var(Var::Named("%ri2".into())),
                    Row::var(Var::Named("%e".into())),
                );
                vars.extend([
                    ("%r".into(), Kind::Services),
                    ("%ri2".into(), Kind::Services),
                    ("%e".into(), Kind::Errors),
                ]);
                let combined = r.sum(&ri2).expect("distinct row vars");
                let s = self.live_scheme(&Scheme::new(
                    vars,
                    Type::fun(
                        Type::Eff(
                            r.clone(),
                            e.clone(),
                            Rc::new(Type::Impl(ri2.clone(), sp.clone())),
                        ),
                        Stage::Pure,
                        Type::Layer(combined, e, sp),
                    ),
                ));
                let inst = self.instance_of(s);
                if let Type::Fun(arg, _, _) = &inst
                    && let Type::Eff(_, _, body) = &**arg
                    && let Type::Impl(ri2_meta, _) = &**body
                {
                    self.within(ri2_meta, &Row::io())?;
                }
                return Ok(inst);
            }
            Const::Prim(p @ (Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge)) => {
                let t = self.instance_of(prim(*p));
                if let Type::Fun(operand, ..) = &t {
                    self.ordered.push((**operand).clone());
                }
                return Ok(t);
            }
            Const::Prim(p) => prim(*p),
            // Like Ref's primitives, Arena implements its declarations,
            // not recursive source references to them. Take a fresh full
            // scheme: pinning only its capture variables to `own` would
            // lose the bound on a freshly instantiated `a`.
            Const::Region(p, op) if op.is_arena() => return self.declared_global(p),
            // Preserve the existing region-binding rule, including its
            // owner/callback row matching. Normalizing all foreign schemes
            // independently still needs a general row-instantiation rule.
            Const::Region(p, _) => return self.global(p),
            // a storage primitive of the core, trusted at its signature
            Const::LocalArray(p, _) => return self.declared_global(p),
            other => {
                return error(
                    "Var",
                    format!("the constant {other:?} has no type in the model"),
                );
            }
        };
        let s = self.live_scheme(&s);
        Ok(self.instance_of(s))
    }
}

/// The scheme of a sequence primitive constant (`SeqIter`, `SeqThunk`, `SeqNext`,
/// `SeqSync`, `SeqFlatMapSync`).
fn seq_constant(c: &Const) -> Scheme {
    let a = || var("a");
    let cap = |n: &str| Caps::var(Var::Named(n.into()));
    let cap_seq = |elem: Type, q: Caps| Type::Captured(Rc::new(seq(elem)), q);
    let r_stage = || runtime(Row::var(Var::Named("r".into())), Row::none());
    match c {
        Const::SeqIter => {
            let s = cap_seq(a(), cap("d"));
            scheme(
                &[("d", Kind::Captures), ("a", Kind::Type)],
                Type::fun(s.clone(), Stage::Pure, s),
            )
        }
        Const::SeqThunk => {
            let d = cap("d");
            let s = cap_seq(a(), d.clone());
            let step = Type::Captured(
                Rc::new(Type::fun(
                    prelude("Unit"),
                    Stage::Pure,
                    option(Type::Tuple(Rc::from([a(), s.clone()]))),
                )),
                d,
            );
            scheme(
                &[("d", Kind::Captures), ("a", Kind::Type)],
                Type::fun(step, Stage::Pure, s),
            )
        }
        Const::SeqNext => {
            let s = cap_seq(a(), cap("d"));
            let step = option(Type::Tuple(Rc::from([a(), s.clone()])));
            scheme(
                &[("d", Kind::Captures), ("a", Kind::Type)],
                Type::fun(s, Stage::Pure, step),
            )
        }
        Const::SeqSync => {
            let (c, d, stage) = (cap("c"), cap("d"), r_stage());
            let thunk = Type::Captured(
                Rc::new(Type::fun(
                    prelude("Unit"),
                    stage.clone(),
                    cap_seq(a(), d.clone()),
                )),
                c.clone(),
            );
            scheme(
                &[
                    ("c", Kind::Captures),
                    ("d", Kind::Captures),
                    ("r", Kind::Services),
                    ("a", Kind::Type),
                ],
                Type::fun(thunk, stage, cap_seq(a(), c.union(&d))),
            )
        }
        Const::SeqFlatMapSync => {
            let (c, d, e, stage) = (cap("c"), cap("d"), cap("e"), r_stage());
            let all = c.union(&d).union(&e);
            let f = Type::Captured(
                Rc::new(Type::fun(a(), stage.clone(), cap_seq(var("b"), e))),
                c,
            );
            scheme(
                &[
                    ("c", Kind::Captures),
                    ("d", Kind::Captures),
                    ("e", Kind::Captures),
                    ("r", Kind::Services),
                    ("a", Kind::Type),
                    ("b", Kind::Type),
                ],
                Type::fun(
                    f,
                    Stage::Pure,
                    Type::fun(cap_seq(a(), d), stage, cap_seq(var("b"), all)),
                ),
            )
        }
        _ => unreachable!("non-sequence constant passed to `seq_constant`"),
    }
}

/// Ref primitives with the capacity `c` of `regions.md` §1.5 inside the
/// invariant argument of `Ref`; `make` takes the row `alloc`, `get` and
/// `set` the row `state`.
fn ref_constant(c: &Const, alloc: Row, state: Row) -> Scheme {
    let none = Row::none;
    let a = || var("a");
    match c {
        Const::RefMake | Const::CellMake => scheme(
            &[("c", Kind::Captures), ("a", Kind::Type)],
            Type::fun(
                bounded(a()),
                runtime(alloc, none()),
                Type::Ref(Rc::new(bounded(a()))),
            ),
        ),
        Const::RefGet | Const::CellGet => scheme(
            &[("c", Kind::Captures), ("a", Kind::Type)],
            Type::fun(
                captured(Type::Ref(Rc::new(a()))),
                runtime(state, none()),
                bounded(a()),
            ),
        ),
        Const::RefSet | Const::CellSet => scheme(
            &[("c", Kind::Captures), ("a", Kind::Type)],
            Type::fun(
                captured(Type::Ref(Rc::new(a()))),
                Stage::Pure,
                captured(Type::fun(
                    bounded(a()),
                    runtime(state, none()),
                    prelude("Unit"),
                )),
            ),
        ),
        _ => unreachable!("non-ref constant passed to `ref_constant`"),
    }
}

/// The scheme of an operator, a global of a certificate (`crate::cert`).
pub(crate) fn prim_scheme(p: Prim) -> Scheme {
    prim(p)
}

/// `τ^c`, `c` the capacity of a cell.
fn captured(t: Type) -> Type {
    Type::Captured(Rc::new(t), Caps::var(Var::Named("c".into())))
}

/// `a^c` as a value bound.
fn bounded(t: Type) -> Type {
    Type::Bounded(Rc::new(t), Caps::var(Var::Named("c".into())))
}

fn num(n: Num) -> Type {
    prelude(n.name())
}

/// The types `<`, `<=`, `>`, `>=` order (§1.5).
const ORDERED: [&str; 12] = [
    "Int", "Int8", "Int16", "Int64", "UInt8", "UInt16", "UInt32", "UInt64", "Float", "Float32",
    "BigInt", "String",
];

impl Checker<'_> {
    /// An operand of an ordering comparison, as flick-core's
    /// `settle_operator`: `Int` when nothing chose it, else a type with `Ord`.
    pub(super) fn ordered_operand(&mut self, t: &Type) -> Check<()> {
        match self.zonk(&self.resolve(t)) {
            Type::Var(Var::Meta(_)) => self.unify(t, &prelude("Int")),
            other if self.ordered(&other) => Ok(()),
            other => error(
                "Prim",
                format!("a comparison works on a type with `Ord`, not on `{other}`"),
            ),
        }
    }

    /// `Ord t`: one of `ORDERED`, a closed record or a tuple whose fields
    /// have it (the compiler's own instance), or an instance of the
    /// declarations whose context holds.
    // shortcut: a rigid variable is rejected even under a given `Ord`, which flick-core accepts; the generator makes no such program, check its givens when it does
    fn ordered(&mut self, t: &Type) -> bool {
        match self.zonk(&self.resolve(t)) {
            Type::Con(p) if &*p.module == "Prelude" && ORDERED.contains(&&*p.name) => true,
            Type::Record(f) if f.tail.is_none() => {
                let fields: Vec<Type> = f.fields.into_values().collect();
                fields.iter().all(|t| self.ordered(t))
            }
            Type::Tuple(ts) => ts.iter().all(|t| self.ordered(t)),
            // an unknown inside is no instance to choose: flick-core's FLICK-C002
            Type::Var(_) => false,
            other => {
                let ord = Path::new("Prelude", "Ord");
                // instances are coherent: at most one matches a known type
                let heads: Vec<&Scheme> = (self.decls.instances.values())
                    .filter(|s| matches!(result(&s.body), Type::Dict(c, _) if *c == ord))
                    .collect();
                heads.into_iter().any(|s| {
                    let mut c = self.clone();
                    let mut body = c.instantiate(s);
                    let mut context = Vec::new();
                    while let Type::Fun(premise, _, rest) = body {
                        context.push(premise);
                        body = (*rest).clone();
                    }
                    let Type::Dict(_, args) = body else {
                        return false;
                    };
                    let holds = args.len() == 1
                        && c.unify(&args[0], &other).is_ok()
                        && context.iter().all(|p| match c.zonk(p) {
                            Type::Dict(class, a) if class == ord && a.len() == 1 => {
                                c.ordered(&a[0])
                            }
                            _ => false,
                        });
                    if holds {
                        *self = c;
                    }
                    holds
                })
            }
        }
    }

    /// Checks `SeqIter source`: accepts `List a`, `Seq a`, or `f a` with an
    /// `Iterable f` given in scope (deferring if the source type is still a
    /// meta), and reports any other collection source as a `(Translation)` gap.
    pub(super) fn seq_iter(&mut self, source: &Term) -> Check<Type> {
        let src_ty = self.infer(source)?;
        let givens = self.iterable_givens();
        if let Some(elem) = self.iterable_element(&src_ty, &givens, false)? {
            return Ok(self.rewrap_qualifiers(&src_ty, seq(elem)));
        }
        let elem = self.fresh();
        self.iterables.push((src_ty.clone(), elem.clone(), givens));
        let q = self.fresh_caps();
        let out = seq(elem);
        self.hold(&[src_ty], slice::from_ref(&out), &q, "SeqIter");
        Ok(Type::Captured(Rc::new(out), q))
    }

    /// Type constructors `f` for which an `Iterable f` dictionary is in scope,
    /// directly or as a superclass of a dictionary parameter in `self.locals`.
    fn iterable_givens(&self) -> Vec<Type> {
        let iterable = Path::new("Prelude", "Iterable");
        let mut out = Vec::new();
        let mut work: Vec<Type> = self
            .locals
            .iter()
            .filter(|(_, s)| s.vars.is_empty())
            .map(|(_, s)| self.resolve(&s.body))
            .collect();
        let mut seen = Vec::new();
        while let Some(t) = work.pop() {
            let Type::Dict(class, args) = t else {
                continue;
            };
            let key = (class.clone(), args.clone());
            if seen.contains(&key) {
                continue;
            }
            seen.push(key);
            if class == iterable && args.len() == 1 {
                out.push(self.zonk(&args[0]));
            }
            if let Some(def) = self.decls.classes.get(&class) {
                let map = params(&def.params, &args);
                for sup in &def.supers {
                    work.push(self.resolve(&substitute(sup, &map)));
                }
            }
        }
        out
    }

    /// Extracts the element type of a supported `for` source (`List a`, `Seq a`,
    /// or `f a` with `Iterable f` in `givens`). Returns `Ok(None)` when the
    /// container is still an unsolved meta and `final_check` is false; reports
    /// a `(Translation)` gap for any other collection source.
    pub(super) fn iterable_element(
        &mut self,
        src_ty: &Type,
        givens: &[Type],
        final_check: bool,
    ) -> Check<Option<Type>> {
        let bare = self.resolve(src_ty);
        match &bare {
            Type::Var(Var::Meta(_)) => {
                if final_check {
                    error(
                        "Translation",
                        format!("a `for` over `{}` has no λFlick form", self.zonk(src_ty)),
                    )
                } else {
                    Ok(None)
                }
            }
            Type::App(head, elem) => {
                let head_res = self.resolve(head);
                if head_res == prelude("List") || head_res == prelude("Seq") {
                    return Ok(Some((**elem).clone()));
                }
                if matches!(head_res, Type::Var(Var::Meta(_))) {
                    return if final_check {
                        error(
                            "Translation",
                            format!("a `for` over `{}` has no λFlick form", self.zonk(src_ty)),
                        )
                    } else {
                        Ok(None)
                    };
                }
                let head_zonked = self.zonk(&head_res);
                if givens
                    .iter()
                    .any(|g| self.zonk(&self.resolve(g)) == head_zonked)
                {
                    return Ok(Some((**elem).clone()));
                }
                error(
                    "Translation",
                    format!("a `for` over `{}` has no λFlick form", self.zonk(&bare)),
                )
            }
            _ => error(
                "Translation",
                format!("a `for` over `{}` has no λFlick form", self.zonk(&bare)),
            ),
        }
    }
}

/// The operators: arithmetic on its type, equality on any, ordering on
/// the types of `ORDERED`.
fn prim(p: Prim) -> Scheme {
    let binary = |t: Type, r: Type| Type::fun(t.clone(), Stage::Pure, Type::fun(t, Stage::Pure, r));
    let a = var("a");
    let any = |body| scheme(&[("a", Kind::Type)], body);
    match p {
        Prim::Arith(_, n) => mono(binary(num(n), num(n))),
        Prim::Neg(n) => mono(Type::fun(num(n), Stage::Pure, num(n))),
        Prim::Eq
        | Prim::NotEq
        | Prim::Same
        | Prim::NotSame
        | Prim::Lt
        | Prim::Le
        | Prim::Gt
        | Prim::Ge => any(binary(a, prelude("Bool"))),
        Prim::Not => mono(Type::fun(prelude("Bool"), Stage::Pure, prelude("Bool"))),
        Prim::Concat => mono(binary(prelude("String"), prelude("String"))),
        Prim::ListConcat => any(binary(list(a.clone()), list(a))),
        Prim::TagOf => any(Type::fun(a, Stage::Pure, prelude("String"))),
        Prim::Atom => mono(Type::fun(prelude("String"), Stage::Pure, prelude("String"))),
    }
}

/// What a dictionary's scheme returns after its context.
fn result(t: &Type) -> &Type {
    match t {
        Type::Fun(_, _, rest) => result(rest),
        t => t,
    }
}
