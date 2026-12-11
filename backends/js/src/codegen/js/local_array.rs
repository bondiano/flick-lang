//! Local arrays are JS arrays: a handle shares one, and a list made from it,
//! or an array made from a list, is a copy.

use flick_ir::{StorageExpr, StorageOp};
use flick_pretty::{DocumentArena, docvec};

use super::Gen;
use super::doc::{After, Before, Head, Js, Stmt, call};

impl<'d> Gen<'_, 'd> {
    pub(super) fn local_array(&mut self, storage: &StorageExpr) -> Js<'d> {
        let a = self.a;
        let args = &storage.operands;
        match &storage.op {
            StorageOp::ArrayMake { .. } => {
                // n slots of one value, which is evaluated once
                let values = self.ordered(&[&args[0], &args[1]]);
                let (n, x) = (values[0], self.spill(values[1]));
                let doc = docvec![
                    a,
                    "Array.from({ length: ",
                    n.at(a, Before::Delimiter, After::Delimiter),
                    " }, () => ",
                    x.at(a, Before::Delimiter, After::Delimiter),
                    ")"
                ];
                self.fresh(Js::code(doc, Head::Ident, &[n, x]))
            }
            StorageOp::ArrayFromList { .. } | StorageOp::ArrayToList { .. } => {
                // an array and a list are JS arrays: each side gets its own copy
                let source = self.expr(&args[0]);
                let slice = self.field(source, "slice");
                self.fresh(call(a, slice, &[]))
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
                let target = index(a, values[0], values[1]);
                let value = values[2];
                self.buf.push(Stmt::new(
                    docvec![
                        a,
                        target.at(a, Before::Statement, After::Other),
                        " = ",
                        value.at(a, Before::Assign, After::Semicolon),
                        ";"
                    ],
                    target.flags | value.flags,
                ));
                self.leaf("undefined")
            }
            _ => unreachable!("an array operation"),
        }
    }

    /// `js`, which makes or reads storage, run here, before any later write.
    fn fresh(&mut self, js: Js<'d>) -> Js<'d> {
        let name = self.temp();
        self.buf.push(self.constant(&name, js));
        self.leaf(&name)
    }
}

/// `array[index]`.
fn index<'d>(a: &'d DocumentArena<'d>, array: Js<'d>, at: Js<'d>) -> Js<'d> {
    let doc = docvec![
        a,
        array.at(a, Before::Other, After::Other),
        "[",
        at.at(a, Before::Delimiter, After::Delimiter),
        "]"
    ];
    Js::code(doc, Head::Other, &[array, at])
}
