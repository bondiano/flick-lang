//! Code of a loaded program under the ids it gets in the session.

use std::collections::BTreeMap;

use flick_core::ir::memory::{CodeId, Function, NoAllocCode};
use flick_core::opt::perceus::{code_mut, each_operation_mut};

pub(super) fn remap_sites<'a, T: Clone>(
    sites: &'a BTreeMap<(CodeId, usize), T>,
    map: &'a BTreeMap<CodeId, CodeId>,
) -> impl Iterator<Item = ((CodeId, usize), T)> + 'a {
    sites
        .iter()
        .filter_map(|(&(code, index), value)| Some(((*map.get(&code)?, index), value.clone())))
}

pub(super) fn remap_demands<'a>(
    demands: &'a [NoAllocCode],
    map: &'a BTreeMap<CodeId, CodeId>,
) -> impl Iterator<Item = NoAllocCode> + 'a {
    demands.iter().filter_map(|demand| {
        let code = *map.get(&demand.code)?;
        Some(NoAllocCode {
            code,
            ..demand.clone()
        })
    })
}

pub(super) fn remap_function(func: &Function, map: &BTreeMap<CodeId, CodeId>) -> Function {
    let mut func = func.clone();
    each_operation_mut(&mut func, |operation| {
        if let Some(code) = code_mut(operation)
            && let Some(&to) = map.get(code)
        {
            *code = to;
        }
    });
    func
}
