//! Static witnesses for potential defects, independent of the typed error row.
//! References include deferred code and aliases. They do not prove execution.

use std::collections::hash_map::Entry;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Write as _;

use flick_backend_support::reach;
use flick_core::source::SourceMap;
use flick_core::types::lang::{self, Lang};
use flick_ir::{Dict, ExprKind, Item};

use super::Checked;

pub(super) fn report(checked: &Checked, requested: &str) -> String {
    let modules: Vec<_> = checked
        .compilation
        .modules
        .iter()
        .map(|m| m.ir.as_ref())
        .collect();
    let own: HashSet<_> = modules.iter().map(|m| m.name.as_str()).collect();
    let index = reach::index(&modules);
    let mut callers = HashMap::<_, BTreeSet<_>>::new();
    let mut origins = Vec::new();
    let mut uses = Vec::new();
    for (key, &(m, i)) in &index {
        let item = &modules[m].items[i];
        reach::uses(item, &mut uses);
        let mut candidate = false;
        for used in uses.drain(..) {
            if let Some((callee, _)) = index.get_key_value(&used) {
                callers.entry(callee).or_default().insert(key);
            } else if !own.contains(used.0.as_str()) && source(&used.0, &used.1).is_some() {
                candidate = true;
            }
        }
        if candidate {
            let sites = locations(item, &key.0, &own, &checked.sources);
            origins.push((key, sites));
        }
    }

    let mut lines = BTreeSet::new();
    for (origin, sites) in origins {
        // Work backwards once per definition. Keeping the first successor
        // gives one shortest witness per caller, including through cycles.
        let mut next = HashMap::from([(origin, None)]);
        let mut queue = VecDeque::from([origin]);
        while let Some(key) = queue.pop_front() {
            if key.0 == requested {
                let mut path = String::new();
                let mut at = Some(key);
                while let Some(step) = at {
                    let _ = write!(path, "{}.{} -> ", step.0, step.1);
                    at = next[step];
                }
                lines.extend(sites.iter().map(|site| format!("{path}{site}")));
            }
            for &caller in callers.get(key).into_iter().flatten() {
                if let Entry::Vacant(slot) = next.entry(caller) {
                    slot.insert(Some(key));
                    queue.push_back(caller);
                }
            }
        }
    }

    let mut text = format!("Potential defects in {requested}\n");
    if lines.is_empty() {
        text.push_str("No known defect sources found.\n");
    }
    for line in lines {
        let _ = writeln!(text, "{line}");
    }
    text
}

/// Resolved builtin identities only. For example, `Exit.die` and `Cause.die`
/// construct data, while `Effect.die` actually raises a defect.
fn source(module: &str, name: &str) -> Option<String> {
    if lang::is(Lang::AssertAt, module, name) {
        return Some("let assert".into());
    }
    if lang::is(Lang::TodoAt, module, name) {
        return Some("todo".into());
    }
    match (module, name) {
        ("Effect.Core", "die") => Some("Effect.die".into()),
        ("Effect.Errors", "or_die") => Some("Effect.or_die".into()),
        ("Layer", "or_die") => Some("Layer.or_die".into()),
        ("Flick.Defect", "defect") => Some("Flick.Defect.defect".into()),
        (
            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32" | "UInt64",
            "unsafe_div" | "unsafe_rem",
        ) => Some(format!("{module}.{name}")),
        _ => None,
    }
}

fn locations(
    item: &Item,
    here: &str,
    own: &HashSet<&str>,
    sources: &SourceMap,
) -> BTreeSet<String> {
    let mut sites = BTreeSet::new();
    let mut stack = Vec::new();
    item.each_body(&mut |body| stack.push(body));
    while let Some(expr) = stack.pop() {
        // Lowering gives an assertion the whole block's span. Its CallSite
        // dictionary points to the keyword, unless the caller supplied it.
        let (head, dicts) = match &expr.kind {
            ExprKind::Dicts(inner, dicts) => (inner.as_ref(), dicts.as_slice()),
            _ => (expr, &[][..]),
        };
        if let ExprKind::Global { module, name, .. } = &head.kind
            && !own.contains(module.as_str())
            && let Some(label) = source(module, name)
        {
            let place =
                if lang::is(Lang::AssertAt, module, name) || lang::is(Lang::TodoAt, module, name) {
                    dicts
                        .iter()
                        .find_map(|d| match d {
                            Dict::Site { place, .. } => Some(place.clone()),
                            _ => None,
                        })
                        .unwrap_or_else(|| here.to_owned())
                } else {
                    let line = sources.get(head.span.file).line_col(head.span.start).0 + 1;
                    format!("{here}:{line}")
                };
            sites.insert(format!("{label} ({place})"));
            continue;
        }
        expr.each_child(&mut |child| stack.push(child));
    }
    sites
}
