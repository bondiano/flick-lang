//! `Bytes` and lent elements at a foreign call: a host has them as a
//! `Uint8Array`, a copy of the first and the second in place.

use flick_ir::Shape;
use flick_pretty::docvec;

use super::Gen;
use super::bridge::Toward;
use super::doc::{After, Before, Js, array, call, object};
use crate::effects::owned;
use crate::ir::Foreign;

/// Whether `f` borrows elements: such a call needs no runtime, so what it
/// gives is its result and no effect.
pub(super) fn is_loan(f: &Foreign) -> bool {
    (f.adapter.shapes.iter()).any(|shape| matches!(shape, Shape::Lent { .. }))
}

/// Whether the arguments or the result of `f` have bytes to convert.
pub(super) fn converts_bytes(f: &Foreign) -> bool {
    f.adapter.shapes.iter().any(Shape::has_bytes) || f.adapter.result_shape.has_bytes()
}

impl<'d> Gen<'_, 'd> {
    /// `value` with its bytes as the other side has them.
    pub(super) fn host_bytes(&mut self, toward: Toward, shape: &Shape, value: Js<'d>) -> Js<'d> {
        if !shape.has_bytes() {
            return value;
        }
        if matches!(shape, Shape::Bytes) {
            let convert = self.rt(match toward {
                Toward::Host => "bytesToHost",
                Toward::Flick => "bytesFromHost",
            });
            return call(self.a, convert, &[value]);
        }
        let plan = self.plan(shape);
        let out = self.leaf(if toward == Toward::Host {
            "true"
        } else {
            "false"
        });
        let convert = self.rt("hostBytes");
        call(self.a, convert, &[plan, out, value])
    }

    /// The bytes of argument `i` in place, when it is a loan to a host. A
    /// writer is checked against every other loan of the call.
    pub(super) fn lent_bytes(
        &mut self,
        f: &Foreign,
        params: &[String],
        i: usize,
    ) -> Option<Js<'d>> {
        let shapes = &f.adapter.shapes;
        let Some(Shape::Lent { writes }) = shapes.get(i) else {
            return None;
        };
        // the runtime knows a loan as it is
        if f.binding.from().is_some_and(owned) {
            return Some(self.leaf(&params[i]));
        }
        let others = (shapes.iter().zip(params).enumerate())
            .filter(|(j, (shape, _))| *writes && *j != i && matches!(shape, Shape::Lent { .. }))
            .map(|(_, (_, param))| param);
        let loans: Vec<Js<'d>> = [&params[i]]
            .into_iter()
            .chain(others)
            .map(|param| self.leaf(param))
            .collect();
        let lent = self.rt("lentBytes");
        Some(call(self.a, lent, &loans))
    }

    /// Where the bytes are in a value of `shape`, as `core/host_bytes.ts` reads it.
    fn plan(&mut self, shape: &Shape) -> Js<'d> {
        if !shape.has_bytes() {
            return self.leaf("0");
        }
        let parts = match shape {
            Shape::List(inner) => vec![self.string("list"), self.plan(inner)],
            Shape::Option(inner) => vec![self.string("option"), self.plan(inner)],
            Shape::Eff(inner) => vec![self.string("task"), self.plan(inner)],
            Shape::Result(error, value) => {
                vec![self.string("result"), self.plan(error), self.plan(value)]
            }
            Shape::Tuple(items) => {
                let items: Vec<_> = items.iter().map(|item| self.plan(item)).collect();
                vec![self.string("tuple"), array(self.a, &items)]
            }
            Shape::Record(fields) => {
                let fields: Vec<_> = (fields.iter())
                    .filter(|(_, field)| field.has_bytes())
                    .map(|(name, field)| (self.string(name), self.plan(field)))
                    .collect();
                let a = self.a;
                let entries: Vec<_> = (fields.iter())
                    .map(|(name, plan)| {
                        docvec![
                            a,
                            "[",
                            name.doc,
                            "]: ",
                            plan.at(a, Before::Delimiter, After::Delimiter)
                        ]
                    })
                    .collect();
                let plans: Vec<_> = fields.into_iter().map(|(_, plan)| plan).collect();
                vec![self.string("record"), object(a, &entries, &plans)]
            }
            Shape::Fun {
                args,
                result,
                runtime,
                sync,
            } => {
                let args: Vec<_> = args.iter().map(|arg| self.plan(arg)).collect();
                let runs = self.leaf(if *runtime && !*sync { "true" } else { "false" });
                vec![
                    self.string("function"),
                    array(self.a, &args),
                    self.plan(result),
                    runs,
                ]
            }
            // a loan is a parameter of its own
            _ => return self.leaf("1"),
        };
        array(self.a, &parts)
    }
}
