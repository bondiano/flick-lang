//! Local arrays are JS arrays, ordinary or typed (see [`super::layout`]): a
//! handle shares one, and a list made from it, or an array made from a list,
//! is a copy. A lent pool slot is the runtime's arena buffer, reached through
//! its element functions or, in release, in place (see [`super::in_place`]).

use flick_ir::{Expr, StorageExpr, StorageOp};
use flick_pretty::{DocumentArena, docvec};

use super::Gen;
use super::doc::{After, Before, Head, Js, Stmt, call};

impl<'d> Gen<'_, 'd> {
    pub(super) fn local_array(&mut self, e: &Expr, storage: &StorageExpr) -> Js<'d> {
        let a = self.a;
        let args = &storage.operands;
        match &storage.op {
            StorageOp::ArrayMake { .. } => self.new_array("localArrayMake", e, storage),
            StorageOp::ArrayFromList { .. } => self.new_array("localArrayFromList", e, storage),
            StorageOp::ArrayToList { .. } => {
                let array = self.expr(&args[0]);
                let list = self.rt("localArrayToList");
                self.fresh(call(a, list, &[array]))
            }
            StorageOp::ArrayLength => {
                let array = self.expr(&args[0]);
                self.field(array, "length")
            }
            StorageOp::ArrayLoad { .. } => {
                let values = self.ordered(&[&args[0], &args[1]]);
                self.fresh(index(a, values[0], values[1]))
            }
            StorageOp::ArrayStore { .. } => {
                let values = self.ordered(&[&args[0], &args[1], &args[2]]);
                let store = self.store(index(a, values[0], values[1]), values[2]);
                self.buf.push(store);
                self.leaf("undefined")
            }
            _ => unreachable!("an array operation"),
        }
    }

    /// `name` of the operands and, where it is known, the typed array for the
    /// elements of the array `e` makes.
    #[cfg_attr(not(feature = "release-opt"), allow(unused_mut, unused_variables))]
    fn new_array(&mut self, name: &str, e: &Expr, storage: &StorageExpr) -> Js<'d> {
        let operands = storage.operands.iter().collect::<Vec<_>>();
        let mut values = self.ordered(&operands);
        #[cfg(feature = "release-opt")]
        values.extend(self.made_layout(&storage.op, e.ty.as_deref()));
        let make = self.rt(name);
        self.fresh(call(self.a, make, &values))
    }

    /// `target = value;`.
    pub(super) fn store(&self, target: Js<'d>, value: Js<'d>) -> Stmt<'d> {
        let a = self.a;
        Stmt::new(
            docvec![
                a,
                target.at(a, Before::Statement, After::Other),
                " = ",
                value.at(a, Before::Assign, After::Semicolon),
                ";"
            ],
            target.flags | value.flags,
        )
    }

    pub(super) fn slot(&mut self, storage: &StorageExpr) -> Js<'d> {
        let a = self.a;
        let args = &storage.operands;
        #[cfg(feature = "release-opt")]
        if let Some(js) = self.slot_in_place(storage) {
            return js;
        }
        let (name, arity) = match &storage.op {
            StorageOp::SlotLength => ("arenaCapacity", 1),
            StorageOp::SlotLoad { .. } => ("arenaRead", 2),
            StorageOp::SlotStore { .. } => ("arenaWrite", 3),
            StorageOp::SlotToList { .. } => ("arenaElements", 1),
            _ => unreachable!("a slot operation"),
        };
        let operands = args[..arity].iter().collect::<Vec<_>>();
        let values = self.ordered(&operands);
        let f = self.rt(name);
        let js = call(a, f, &values);
        if matches!(storage.op, StorageOp::SlotStore { .. }) {
            let stmt = self.expr_stmt(js);
            self.buf.push(stmt);
            self.leaf("undefined")
        } else {
            self.fresh(js)
        }
    }

    /// `js`, which makes or reads storage, run here, before any later write.
    pub(super) fn fresh(&mut self, js: Js<'d>) -> Js<'d> {
        let name = self.temp();
        self.buf.push(self.constant(&name, js));
        self.leaf(&name)
    }
}

/// `array[index]`.
pub(super) fn index<'d>(a: &'d DocumentArena<'d>, array: Js<'d>, at: Js<'d>) -> Js<'d> {
    let doc = docvec![
        a,
        array.at(a, Before::Other, After::Other),
        "[",
        at.at(a, Before::Delimiter, After::Delimiter),
        "]"
    ];
    Js::code(doc, Head::Other, &[array, at])
}
