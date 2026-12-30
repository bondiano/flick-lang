//! Typed storage of local arrays in release. JS cannot tell the numbers of
//! an array apart, so the worker of a function that makes one of elements of
//! its own type parameter takes one parameter more: the typed array for them.
//! A caller that knows the type gives it; any other call leaves it out and
//! the elements stay in an ordinary array.

use std::collections::HashMap;
use std::slice;

use flick_ir::{Expr, ExprKind, IrType, Item, ItemKind, Lang, Module, Stmt, StorageOp, TypeRef};

use super::Gen;
use super::doc::Js;
use crate::codegen::{Known, Options};

/// The parameter of a worker for the typed array.
pub(super) const LAYOUT: &str = "$layout";

/// Which type parameter of a function is that of the arrays it makes.
type Layouts = HashMap<String, usize>;

/// The functions of a module that make arrays of elements of one of their
/// type parameters, themselves or through a function of `imported`.
fn layouts(
    module: &str,
    items: &[Item],
    imported: &dyn Fn(&str, &str) -> Option<usize>,
) -> Layouts {
    let mut found = Layouts::new();
    loop {
        let before = found.len();
        for item in items {
            if let ItemKind::Value {
                name,
                type_params,
                body,
                ..
            } = &item.kind
                && !type_params.is_empty()
                && !found.contains_key(name)
                && matches!(body.kind, ExprKind::Lambda { .. })
                && let Some(param) = made(body, type_params, &|m, n| {
                    if m == module {
                        found.get(n).copied()
                    } else {
                        imported(m, n)
                    }
                })
            {
                found.insert(name.clone(), param);
            }
        }
        if found.len() == before {
            return found;
        }
    }
}

/// [`layouts`] of `module`, with what its exported workers say they take:
/// callers go by that, also where the module is optimized since.
pub(super) fn of_module(module: &Module, options: &Options<'_>) -> Layouts {
    let layout = |module: &str, name: &str| options.worker(module, name)?.layout;
    let mut found = layouts(&module.name, &module.items, &layout);
    for item in &module.items {
        if let ItemKind::Value { name, .. } = &item.kind
            && let Some(param) = layout(&module.name, name)
        {
            found.insert(name.clone(), param);
        }
    }
    found
}

/// [`layouts`] of the functions of all `modules`, by module and name.
pub fn program_layouts(modules: &[&Module]) -> HashMap<(String, String), usize> {
    let mut found: HashMap<(String, String), usize> = HashMap::new();
    loop {
        let before = found.len();
        for m in modules {
            let of_module = layouts(&m.name, &m.items, &|module, name| {
                found.get(&(module.to_owned(), name.to_owned())).copied()
            });
            found.extend((of_module.into_iter()).map(|(name, i)| ((m.name.clone(), name), i)));
        }
        if found.len() == before {
            return found;
        }
    }
}

/// The first of `type_params` whose values `body` puts in an array it makes.
fn made(
    body: &Expr,
    type_params: &[String],
    callee: &dyn Fn(&str, &str) -> Option<usize>,
) -> Option<usize> {
    let mut stack = vec![body];
    while let Some(e) = stack.pop() {
        let elem = match &e.kind {
            ExprKind::Storage(storage) => made_elem(&storage.op, e.ty.as_deref()),
            ExprKind::Global {
                module,
                name,
                type_args,
            } if !type_args.is_empty() => callee(module, name).and_then(|i| type_args.get(i)),
            _ => None,
        };
        if let Some(IrType::Var(var)) = elem.map(|t| &**t)
            && let Some(param) = type_params.iter().position(|p| p == var)
        {
            return Some(param);
        }
        e.each_child(&mut |c| stack.push(c));
    }
    None
}

/// The element type of the array of type `ty` that `op` makes.
fn made_elem<'e>(op: &StorageOp, ty: Option<&'e IrType>) -> Option<&'e TypeRef> {
    let (
        StorageOp::ArrayMake { .. } | StorageOp::ArrayFromList { .. },
        Some(IrType::Named { args, .. }),
    ) = (op, ty)
    else {
        return None;
    };
    args.first()
}

/// The typed array that holds a `ty` in fewer bytes than an ordinary array.
/// A `Float` takes 8 bytes in both, and a read of an `Int64` or a `UInt64`
/// out of a typed array would make a new `bigint`.
fn typed_array(ty: &IrType, lang: &Known<'_>) -> Option<&'static str> {
    let IrType::Named { module, name, args } = ty else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    [
        (Lang::UInt8, "Uint8Array"),
        (Lang::UInt16, "Uint16Array"),
        (Lang::UInt32, "Uint32Array"),
        (Lang::Int8, "Int8Array"),
        (Lang::Int16, "Int16Array"),
        (Lang::Int, "Int32Array"),
        (Lang::Float32, "Float32Array"),
    ]
    .into_iter()
    .find_map(|(role, array)| lang.is(role, module, name).then_some(array))
}

/// Whether `var`, a type parameter of the function `name` of `module`, is one
/// type all through `body`: no local function has its own `var`, and no call
/// of `name` itself, which can be a jump, gives another type as the
/// parameter `i`.
pub(super) fn one_type(module: &str, name: &str, i: usize, var: &str, body: &Expr) -> bool {
    let mut stack = vec![body];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Global {
                module: m,
                name: n,
                type_args,
            } if m == module && n == name => {
                if !type_args
                    .get(i)
                    .is_some_and(|t| matches!(&**t, IrType::Var(v) if v == var))
                {
                    return false;
                }
            }
            ExprKind::Block(stmts, _) => {
                let shadows = |s: &Stmt| matches!(s, Stmt::Fun { type_params, .. } if type_params.iter().any(|p| p == var));
                if stmts.iter().any(shadows) {
                    return false;
                }
            }
            _ => {}
        }
        e.each_child(&mut |c| stack.push(c));
    }
    true
}

impl<'d> Gen<'_, 'd> {
    /// Which type parameter the worker of a function takes a typed array for.
    fn layout_param(&self, module: &str, name: &str) -> Option<usize> {
        if module == self.module {
            self.layouts.get(name).copied()
        } else {
            self.options.worker(module, name)?.layout
        }
    }

    /// Whether the code of `body` reads the typed array its worker takes.
    pub(super) fn reads_layout(&self, body: &Expr) -> bool {
        self.layout.as_ref().is_some_and(|var| {
            let var = slice::from_ref(var);
            made(body, var, &|m, n| self.layout_param(m, n)).is_some()
        })
    }

    /// The typed array for elements of type `ty` where the code around knows
    /// it, itself or from its caller.
    fn layout_of(&self, ty: &IrType) -> Option<Js<'d>> {
        if let IrType::Var(var) = ty {
            return (self.layout.as_ref() == Some(var)).then(|| self.leaf(LAYOUT));
        }
        let array = typed_array(ty, self.options.lang)?;
        Some(self.leaf(&self.js_global(array)))
    }

    /// The typed array for the array of type `ty` that `op` makes.
    pub(super) fn made_layout(&self, op: &StorageOp, ty: Option<&IrType>) -> Option<Js<'d>> {
        self.layout_of(made_elem(op, ty)?)
    }

    /// What the call `e` of a worker gives it after its arguments.
    pub(super) fn layout_arg(&self, e: &Expr) -> Option<Js<'d>> {
        let mut head = e;
        while let ExprKind::App { func, .. } = &head.kind {
            head = func;
        }
        if let ExprKind::Dicts(inner, _) = &head.kind {
            head = inner;
        }
        let ExprKind::Global {
            module,
            name,
            type_args,
        } = &head.kind
        else {
            return None;
        };
        self.layout_of(type_args.get(self.layout_param(module, name)?)?)
    }
}
