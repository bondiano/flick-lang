//! Place and test lowering for the Go `match` decision-graph emitter.

use flick_backend_support::decision::{Place, Step, Test};
use flick_ir::{JsClass, Lit, Rep};
use flick_pretty::{Document, Documentable, docvec};

use super::arith::Native;
use super::decide::Walk;
use super::expr::enum_literal;
use super::go_type::{GoType, OptCon};
use super::layout::call;
use super::{Gen, own};

impl<'a> Gen<'a> {
    /// The typed Go representation of `place`, if it is not erased `flickrt.Value`.
    pub(super) fn place_type(&self, w: &Walk<'_, 'a>, place: Place) -> Option<GoType> {
        let Some((from, step)) = &w.graph.places[place] else {
            return w.scrutinee_ty.clone();
        };
        match step {
            Step::Field(c, i) => {
                match self.place_type(w, *from) {
                    Some(GoType::Opt(repr)) => {
                        return (self.opt_con(c) == Some(OptCon::Some) && *i == 0)
                            .then(|| repr.payload_go_type())
                            .flatten();
                    }
                    Some(GoType::Adt(shape)) => {
                        return shape
                            .variant_index(c)
                            .and_then(|vi| shape.field_go_type(vi, *i));
                    }
                    _ => {}
                }
                let held = self.own_held(c)?;
                match held {
                    own::Held::Record(shape) if *i == 0 => Some(GoType::Record(shape)),
                    own::Held::Fields(_) if held.has_scalars() => {
                        held.field_native(*i).map(GoType::Scalar)
                    }
                    _ => None,
                }
            }
            Step::Label(label) => match self.place_type(w, *from) {
                Some(GoType::Record(shape)) => {
                    shape.index_of(label).and_then(|i| shape.field_go_type(i))
                }
                _ => None,
            },
            Step::Item(i) => match self.place_type(w, *from) {
                Some(GoType::Tuple(shape)) => shape.field_go_type(*i),
                Some(GoType::List(elem)) => Some(*elem),
                _ => None,
            },
            Step::Rest(_) => match self.place_type(w, *from) {
                Some(gt @ GoType::List(_)) => Some(gt),
                _ => None,
            },
        }
    }

    /// The Go of the value at `place`.
    pub(super) fn place(&mut self, w: &mut Walk<'_, 'a>, place: Place) -> Document<'a> {
        if let Some(go) = w.places[place] {
            return go;
        }
        let a = self.a;
        let (from, step) = w.graph.places[place].expect("a part of the scrutinee");
        let go = match &step {
            Step::Field(c, i) => {
                let of = self.place(w, from);
                if let Some(GoType::Opt(repr)) = self.place_type(w, from)
                    && self.opt_con(c) == Some(OptCon::Some)
                    && *i == 0
                {
                    repr.unwrap_doc(a, of)
                } else if let Some(GoType::Adt(shape)) = self.place_type(w, from)
                    && let Some(vi) = shape.variant_index(c)
                {
                    self.register_adt(&shape);
                    match shape.slot_index(vi, *i) {
                        Some(pool) => docvec![a, of, ".f", pool],
                        None => self.unit().doc,
                    }
                } else if self.opt_con(c) == Some(OptCon::Some) && *i == 0 {
                    call(a, "flickrt.UnwrapSome", [of])
                } else {
                    match self.own_type(c) {
                        Some((ty, held)) => {
                            if let Some(bind) = w
                                .type_switch_binds
                                .iter_mut()
                                .rev()
                                .find(|b| b.place == from && b.ctor_ty == ty)
                            {
                                bind.used = true;
                                let var = bind.var;
                                match held {
                                    own::Held::Zero => {
                                        unreachable!("a zero-size constructor has no fields")
                                    }
                                    own::Held::Record(shape) => {
                                        self.register_shape(&shape);
                                        docvec![a, var, ".rec"]
                                    }
                                    own::Held::Fields(ref slots)
                                        if slots.iter().any(Option::is_some) =>
                                    {
                                        docvec![a, var, ".f", *i]
                                    }
                                    own::Held::Fields(_) => docvec![a, var, ".f[", *i, "]"],
                                }
                            } else {
                                let ty = a.alloc_str(&ty);
                                match held {
                                    own::Held::Zero => {
                                        unreachable!("a zero-size constructor has no fields")
                                    }
                                    own::Held::Record(shape) => {
                                        self.register_shape(&shape);
                                        docvec![a, of, ".(*", ty, ").rec"]
                                    }
                                    own::Held::Fields(ref slots)
                                        if slots.iter().any(Option::is_some) =>
                                    {
                                        docvec![a, of, ".(*", ty, ").f", *i]
                                    }
                                    own::Held::Fields(_) => {
                                        docvec![a, of, ".(*", ty, ").f[", *i, "]"]
                                    }
                                }
                            }
                        }
                        None => call(a, "flickrt.Get", [of, i.to_doc(a)]),
                    }
                }
            }
            Step::Item(i) => {
                let of = self.place(w, from);
                match self.place_type(w, from) {
                    Some(GoType::Tuple(shape)) => {
                        self.register_tuple(&shape);
                        docvec![a, of, ".f", *i]
                    }
                    Some(GoType::List(elem)) => {
                        self.register_go_type(&elem);
                        docvec![a, of, "[", *i, "]"]
                    }
                    _ => call(a, "flickrt.At", [of, i.to_doc(a)]),
                }
            }
            Step::Rest(n) => {
                let of = self.place(w, from);
                if matches!(self.place_type(w, from), Some(GoType::List(_))) {
                    docvec![a, of, "[", *n, ":]"]
                } else {
                    call(a, "flickrt.Rest", [of, n.to_doc(a)])
                }
            }
            Step::Label(label) => self.label(w, from, label),
        };
        w.places[place] = Some(go);
        go
    }

    /// The Go of the field `label` of the record at `record`: a direct field
    /// read when `record` has a closed record Go struct type.
    fn label(&mut self, w: &mut Walk<'_, 'a>, record: Place, label: &str) -> Document<'a> {
        let a = self.a;
        let of = self.place(w, record);
        if let Some(GoType::Record(shape)) = self.place_type(w, record)
            && let Some(at) = shape.index_of(label)
        {
            self.register_shape(&shape);
            return docvec![a, of, ".f", at];
        }
        call(a, "flickrt.Field", [of, self.string(label)])
    }

    /// The Go condition of `test` of the value at `place`.
    pub(super) fn condition(
        &mut self,
        w: &mut Walk<'_, 'a>,
        place: Place,
        test: &Test,
    ) -> Document<'a> {
        let a = self.a;
        let subject = self.place(w, place);
        match test {
            Test::Tag(c) => {
                if matches!(self.place_type(w, place), Some(GoType::Ordering)) {
                    let oc = self
                        .ord_con(c)
                        .expect("Ordering value tested with Ordering constructor");
                    return docvec![a, "(", subject, " == ", oc.go_lit(), ")"];
                }
                if let Some(GoType::Opt(repr)) = self.place_type(w, place) {
                    return match self.opt_con(c) {
                        Some(OptCon::Some) => repr.is_some_doc(a, subject),
                        Some(OptCon::None) => repr.is_none_doc(a, subject),
                        None => unreachable!("Option value tested with non-Option constructor"),
                    };
                }
                if let Some(GoType::Adt(shape)) = self.place_type(w, place)
                    && let Some(vi) = shape.variant_index(c)
                {
                    self.register_adt(&shape);
                    return shape
                        .variant_test_doc(a, subject, vi)
                        .unwrap_or_else(|| a.text("true"));
                }
                if let Some(opt_con) = self.opt_con(c) {
                    return match opt_con {
                        OptCon::Some => call(a, "flickrt.IsSome", [subject]),
                        OptCon::None => call(a, "flickrt.IsNone", [subject]),
                    };
                }
                if let Some((ty, _)) = self.own_type(c) {
                    // a Go type of its own, which is its tag
                    return call(a, a.alloc_str(&own::test(&ty)), [subject]);
                }
                let tag = self.string(&self.tag(c));
                // of a type whose other constructors may have Go types of their own
                let is = if own::is_owned_adt_type(
                    self.input.own_module(&c.module).is_some(),
                    &c.module,
                    &c.ty,
                ) {
                    "flickrt.IsData"
                } else {
                    "flickrt.IsTag"
                };
                call(a, is, [subject, tag])
            }
            Test::Class(c) => {
                let class = match c.rep {
                    Rep::Typeof(class) => class,
                    _ => JsClass::Array,
                };
                call(a, "flickrt.IsClass", [subject, self.string(class.name())])
            }
            Test::Enum(c) => {
                let Rep::Literal(l) = &c.rep else {
                    unreachable!("a constructor that is its literal")
                };
                let lit = a.text(a.alloc_str(&enum_literal(l)));
                call(a, "flickrt.Same", [subject, lit])
            }
            // a `BigInt` is equal by its number, any other literal as Go
            // compares a value with one: by its type, then by what it holds
            Test::Lit(lit @ Lit::BigInt(_)) => {
                let lit = self.literal(lit).to_doc(a);
                let f = if self.place_type(w, place) == Some(GoType::Scalar(Native::BigInt)) {
                    "flickrt.EqBigInt"
                } else {
                    "flickrt.Same"
                };
                call(a, f, [subject, lit])
            }
            Test::Lit(lit) => {
                let lit_doc =
                    self.pattern_lit(lit, self.place_type(w, place).and_then(|gt| gt.as_scalar()));
                docvec![a, "(", subject, " == ", lit_doc, ")"]
            }
            Test::Len { n, rest } => {
                let op = if *rest { " >= " } else { " == " };
                let len = if matches!(self.place_type(w, place), Some(GoType::List(_))) {
                    call(a, "len", [subject])
                } else {
                    call(a, "flickrt.Len", [subject])
                };
                docvec![a, len, op, *n]
            }
        }
    }
}
