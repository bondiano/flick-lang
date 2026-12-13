//! Top-level global value references and direct function call resolution,
//! including acyclic top-level function aliases.

use std::iter;

use flick_ir::Expr;

use super::closures::{Call, at_once, callee, curried, returning};
use super::go_type::{Typed, Want};
use super::layout::{Code, call, closure};
use super::shape::Types;
use super::{Gen, Shape, names};

/// Resolved direct-call target for a top-level function or acyclic alias.
pub(super) struct DirectTarget {
    pub(super) module: String,
    pub(super) name: String,
    pub(super) params: usize,
    pub(super) effects: u64,
    pub(super) types: Types,
}

impl<'a> Gen<'a> {
    pub(super) fn global_typed(
        &mut self,
        e: &Expr,
        module: &str,
        name: &str,
        want: Want<'_>,
    ) -> Typed<'a> {
        match self.shape_of(module, name) {
            Shape::Var(ty) => {
                self.reads(module);
                if let Some(ref gt) = ty {
                    self.register_go_type(gt);
                }
                Typed {
                    code: self.code(&names::var(module, name)),
                    ty,
                }
            }
            Shape::Func { .. } => {
                if self.specialized
                    && !matches!(want, Want::Value)
                    && let Some(t) = self.global_fun_typed(e, module, name, Vec::new(), want)
                {
                    return t;
                }
                Typed {
                    code: self.global_value(module, name, Vec::new()),
                    ty: None,
                }
            }
        }
    }

    /// A top-level value of `module` with `dicts` given: a function of
    /// parameters becomes a curried value; an acyclic alias wraps its target
    /// function directly on demand.
    pub(super) fn global_value(
        &mut self,
        module: &str,
        name: &str,
        dicts: Vec<Code<'a>>,
    ) -> Code<'a> {
        let a = self.a;
        let shape = self.shape_of(module, name);
        match shape {
            Shape::Var(None) => {
                self.reads(module);
                self.code(&names::var(module, name))
            }
            Shape::Var(Some(gt)) => {
                self.reads(module);
                self.register_go_type(&gt);
                self.record_boundary_conv(super::list_conv::ListConvDirection::Box, &gt);
                let v = self.code(&names::var(module, name));
                Code::from(gt.box_if_needed(a, v.doc))
            }
            Shape::Func {
                dicts: n,
                params,
                effects,
                types,
                alias_of,
            } if dicts.len() == n => {
                let (target_mod, target_name) = match &alias_of {
                    Some((tm, tn)) => (tm.as_str(), tn.as_str()),
                    None => (module, name),
                };
                self.reads(target_mod);
                self.register_types(&types);
                let f = names::func(target_mod, target_name);
                // a function of values is a value as it is; one that takes
                // or gives a Go type is wrapped in one that converts them
                let nullary = types.nullary;
                let plain = n == 0 && effects == 0 && !types.any();
                let direct_eff = n == 0 && !nullary && !types.any();
                match params {
                    0 => Code::call(call(
                        a,
                        f,
                        iter::once(self.context()).chain(dicts.into_iter().map(|d| d.doc)),
                    )),
                    1 if plain && nullary => {
                        call(a, "flickrt.Curry0", [a.text(a.alloc_str(&f))]).into()
                    }
                    1 if plain => self.code(&f),
                    1 if direct_eff && effects == 0b01 => {
                        call(a, "flickrt.DirectOp1", [a.text(a.alloc_str(&f))]).into()
                    }
                    2 if direct_eff && effects == 0b10 => {
                        call(a, "flickrt.DirectOp2", [a.text(a.alloc_str(&f))]).into()
                    }
                    // the Go function itself is the value: nothing wraps it
                    2 | 3 if plain => call(
                        a,
                        at_once(params, 0).expect("two or three"),
                        [a.text(a.alloc_str(&f))],
                    )
                    .into(),
                    _ => {
                        self.record_types_conv(&types, 0);
                        curried(
                            a,
                            &callee(a, &f, n, types),
                            dicts,
                            params,
                            effects,
                            nullary,
                            &mut || self.temp(),
                        )
                    }
                }
            }
            // a constrained value passed on before its dictionaries
            Shape::Func {
                dicts: n,
                params,
                effects,
                types,
                alias_of,
            } => self.poly_global_value(module, name, alias_of.as_ref(), n, params, effects, types),
        }
    }

    #[expect(clippy::too_many_arguments)]
    fn poly_global_value(
        &mut self,
        module: &str,
        name: &str,
        alias_of: Option<&(String, String)>,
        n: usize,
        params: usize,
        effects: u64,
        types: super::shape::Types,
    ) -> Code<'a> {
        let a = self.a;
        let (target_mod, target_name) = match alias_of {
            Some((tm, tn)) => (tm.as_str(), tn.as_str()),
            None => (module, name),
        };
        self.reads(target_mod);
        self.register_types(&types);
        let given: Vec<Code<'a>> = (0..n).map(|i| self.code(&format!("ds[{i}]"))).collect();
        let f = names::func(target_mod, target_name);
        let inner = if params == 0 {
            call(
                a,
                f,
                iter::once(a.text("fb")).chain(given.into_iter().map(|d| d.doc)),
            )
        } else {
            self.record_types_conv(&types, 0);
            let nullary = types.nullary;
            curried(
                a,
                &callee(a, &f, n, types),
                given,
                params,
                effects,
                nullary,
                &mut || self.temp(),
            )
            .doc
        };
        let f = closure(
            a,
            "func(fb *flickrt.Fiber, ds ...flickrt.Value) flickrt.Value",
            returning(a, inner),
        );
        call(a, "flickrt.Poly", [f]).into()
    }

    pub(super) fn direct_shape(
        &self,
        module: &str,
        name: &str,
        dicts: usize,
    ) -> Option<DirectTarget> {
        let shape = self.shape_of(module, name);
        let effectful = shape.effectful();
        match shape {
            Shape::Func {
                dicts: n,
                params,
                effects,
                types,
                alias_of,
            } if n == dicts && params > 0 && (self.fiber.is_some() || !effectful) => {
                let (target_mod, target_name) = match alias_of {
                    Some((tm, tn)) => (tm, tn),
                    None => (module.to_owned(), name.to_owned()),
                };
                Some(DirectTarget {
                    module: target_mod,
                    name: target_name,
                    params,
                    effects,
                    types,
                })
            }
            _ => None,
        }
    }

    pub(super) fn direct(
        &mut self,
        module: &str,
        name: &str,
        dicts: Vec<Code<'a>>,
    ) -> (Call<'a>, Vec<Code<'a>>, usize, u64) {
        if let Some(t) = self.direct_shape(module, name, dicts.len()) {
            self.reads(&t.module);
            self.register_types(&t.types);
            let f = names::func(&t.module, &t.name);
            let make = callee(self.a, &f, dicts.len(), t.types);
            (make, dicts, t.params, t.effects)
        } else {
            let f = self.global_value(module, name, dicts);
            (Box::new(move |_, _: &[Code<'a>]| f), Vec::new(), 0, 0)
        }
    }
}
