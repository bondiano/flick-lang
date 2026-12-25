//! Typed handles to the entries of a region module.

use wasmtime::{AsContextMut, Func, Instance, TypedFunc, Val};

/// An exported entry, called without boxing its arguments up to four of them.
pub(crate) enum EntryCall {
    A0(TypedFunc<(), i64>),
    A1(TypedFunc<i64, i64>),
    A2(TypedFunc<(i64, i64), i64>),
    A3(TypedFunc<(i64, i64, i64), i64>),
    A4(TypedFunc<(i64, i64, i64, i64), i64>),
    Dyn(Func),
}

impl EntryCall {
    /// The entry of `code`, which takes `params` values.
    pub(crate) fn new(
        mut store: impl AsContextMut,
        instance: &Instance,
        code: usize,
        params: usize,
    ) -> Option<Self> {
        let store = &mut store;
        let name = &format!("entry_{code}");
        let typed = match params {
            0 => instance.get_typed_func(&mut *store, name).map(Self::A0),
            1 => instance.get_typed_func(&mut *store, name).map(Self::A1),
            2 => instance.get_typed_func(&mut *store, name).map(Self::A2),
            3 => instance.get_typed_func(&mut *store, name).map(Self::A3),
            4 => instance.get_typed_func(&mut *store, name).map(Self::A4),
            _ => return instance.get_func(&mut *store, name).map(Self::Dyn),
        };
        typed.ok()
    }

    /// Calls the entry with `arg` of each of its `params`; `None` on a trap.
    pub(crate) fn call(
        &self,
        store: impl AsContextMut,
        params: usize,
        arg: impl Fn(usize) -> u64,
    ) -> Option<u64> {
        let arg = |at| arg(at).cast_signed();
        let result = match self {
            Self::A0(entry) => entry.call(store, ()),
            Self::A1(entry) => entry.call(store, arg(0)),
            Self::A2(entry) => entry.call(store, (arg(0), arg(1))),
            Self::A3(entry) => entry.call(store, (arg(0), arg(1), arg(2))),
            Self::A4(entry) => entry.call(store, (arg(0), arg(1), arg(2), arg(3))),
            Self::Dyn(entry) => {
                let args: Vec<Val> = (0..params).map(|at| Val::I64(arg(at))).collect();
                let mut results = [Val::I64(0)];
                entry
                    .call(store, &args, &mut results)
                    .map(|()| results[0].i64().unwrap_or(0))
            }
        };
        result.ok().map(i64::cast_unsigned)
    }
}
