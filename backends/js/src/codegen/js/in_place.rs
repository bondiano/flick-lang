//! Accesses of local arrays and lent slots where the program makes them, in
//! release. The shared functions of their modules see the storage of every
//! element type of the program, and past four kinds V8 looks each one up; a
//! place of the program mostly sees one. An index outside an array still goes
//! to the shared function, which answers or fails.

use flick_ir::{Expr, ExprKind, Stage, StorageExpr, StorageOp};
use flick_pretty::docvec;

use super::Gen;
use super::doc::{After, Before, Head, Js, call};
use super::local_array::index;

#[derive(Clone, Copy)]
enum Access {
    /// `get` and `get_option` of an array and an index.
    Get { optional: bool },
    /// `set` and `try_set` of an array, an index and a value.
    Set { answers: bool },
    /// `read` of a checked index and a slot.
    Read,
    /// `write` of a checked index, a value and a slot.
    Write,
}

impl<'d> Gen<'_, 'd> {
    pub(super) fn in_place(&mut self, e: &Expr) -> Option<Js<'d>> {
        if !self.expand_loops() || self.options.typescript() || self.owner.is_some() {
            return None;
        }
        let (head, spine) = e.spine();
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if !self.options.lang.builtin(module) {
            return None;
        }
        let access = match (module.as_str(), name.as_str(), spine.len()) {
            ("Local.Array", "length", 1) => {
                let array = self.expr(spine[0].0);
                return Some(self.field(array, "length"));
            }
            ("Local.Array", "get", 2) => Access::Get { optional: false },
            ("Local.Array", "get_option", 2) => Access::Get { optional: true },
            ("Local.Array", "set", 3) => Access::Set { answers: false },
            ("Local.Array", "try_set", 3) => Access::Set { answers: true },
            ("BufferPool", "read", 2) => Access::Read,
            ("BufferPool", "write", 3) => Access::Write,
            _ => return None,
        };
        let shared = self.worker_call(e)?.callee;
        let stage = spine.last()?.1;
        let args: Vec<&Expr> = spine.iter().map(|(arg, _)| *arg).collect();
        let values: Vec<Js<'d>> = (self.ordered(&args).into_iter())
            .map(|js| self.spill(js))
            .collect();
        Some(match access {
            Access::Get { optional } => self.array_get(shared, stage, &values, optional),
            Access::Set { answers } => self.array_set(shared, stage, &values, answers),
            Access::Read => self.slot_read(values[1], values[0]),
            Access::Write => self.slot_write(values[2], values[0], values[1]),
        })
    }

    fn array_get(
        &mut self,
        shared: Js<'d>,
        stage: Stage,
        values: &[Js<'d>],
        optional: bool,
    ) -> Js<'d> {
        let a = self.a;
        let inside = self.inside(values);
        let mut item = index(self.a, values[0], values[1]);
        if optional {
            let doc = docvec![
                a,
                "{ _tag: \"Some\", value: ",
                item.at(a, Before::Delimiter, After::Delimiter),
                " }"
            ];
            item = Js::code(doc, Head::Brace, &[item]);
        }
        let other = self.shared(shared, stage, values);
        let doc = docvec![
            a,
            inside.at(a, Before::Delimiter, After::Other),
            " ? ",
            item.at(a, Before::Other, After::Other),
            " : ",
            other.at(a, Before::Delimiter, After::Delimiter)
        ];
        let read = Js::code(doc, Head::Other, &[inside, item, other]).in_parens();
        self.fresh(read)
    }

    fn array_set(
        &mut self,
        shared: Js<'d>,
        stage: Stage,
        values: &[Js<'d>],
        answers: bool,
    ) -> Js<'d> {
        let inside = self.inside(values);
        let store = self.store(index(self.a, values[0], values[1]), values[2]);
        if answers {
            let stored = self.temp();
            self.buf.push(self.constant(&stored, inside));
            let stored = self.leaf(&stored);
            let stmt = self.if_then(stored, &[store]);
            self.buf.push(stmt);
            return stored;
        }
        let other = self.shared(shared, stage, values);
        let other = self.expr_stmt(other);
        let stmt = self.if_else(inside, &[store], &[other]);
        self.buf.push(stmt);
        self.leaf("undefined")
    }

    /// Whether the index `values[1]` is one of the array `values[0]`.
    fn inside(&self, values: &[Js<'d>]) -> Js<'d> {
        let a = self.a;
        let i = values[1].at(a, Before::Other, After::Other);
        let array = values[0].at(a, Before::Other, After::Other);
        let doc = docvec![a, i, " >= 0 && ", i, " < ", array, ".length"];
        Js::code(doc, Head::Other, values).in_parens()
    }

    /// The call of the shared function, at its stage.
    fn shared(&mut self, shared: Js<'d>, stage: Stage, values: &[Js<'d>]) -> Js<'d> {
        let applied = call(self.a, shared, values);
        if stage == Stage::Runtime {
            self.run(None, applied)
        } else {
            applied
        }
    }

    /// An operation on a lent slot in release: no function of the runtime.
    pub(super) fn slot_in_place(&mut self, storage: &StorageExpr) -> Option<Js<'d>> {
        if !self.optimize_body() || self.options.typescript() {
            return None;
        }
        let operands: Vec<&Expr> = storage.operands.iter().collect();
        if matches!(storage.op, StorageOp::SlotToList { .. }) {
            return None;
        }
        let values = self.ordered(&operands);
        if matches!(storage.op, StorageOp::SlotLength) {
            return Some(self.field(values[0], "count"));
        }
        let values: Vec<Js<'d>> = values.into_iter().map(|js| self.spill(js)).collect();
        Some(match (&storage.op, &values[..]) {
            (StorageOp::SlotLoad { .. }, &[slot, at]) => self.slot_read(slot, at),
            (StorageOp::SlotStore { .. }, &[slot, at, value]) => self.slot_write(slot, at, value),
            _ => unreachable!("a slot operation"),
        })
    }

    /// The element `at` of the lent `slot`, both atomic.
    fn slot_read(&mut self, slot: Js<'d>, at: Js<'d>) -> Js<'d> {
        let item = self.slot_item(slot, at);
        self.fresh(item)
    }

    fn slot_write(&mut self, slot: Js<'d>, at: Js<'d>, value: Js<'d>) -> Js<'d> {
        let store = self.store(self.slot_item(slot, at), value);
        self.buf.push(store);
        self.leaf("undefined")
    }

    fn slot_item(&self, slot: Js<'d>, at: Js<'d>) -> Js<'d> {
        let a = self.a;
        let s = slot.at(a, Before::Other, After::Other);
        let i = at.at(a, Before::Other, After::Delimiter);
        Js::code(
            docvec![a, s, ".items[", s, ".first + ", i, "]"],
            Head::Other,
            &[slot, at],
        )
    }
}
