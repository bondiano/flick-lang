//! Type substitution, monomorphicity, cache keying, and recursion-cycle detection for `UnboxedCatalog`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_ir::{IrType, Program, TypeDecl, TypeRef, cmp_utf16};

pub(crate) fn find_type_decl<'a>(
    program: &'a Program,
    module: &str,
    name: &str,
) -> Option<&'a TypeDecl> {
    program
        .modules
        .iter()
        .find(|m| m.name == module)
        .and_then(|m| m.types.iter().find(|t| t.name == name))
}

pub(crate) fn build_subst(params: &[String], args: &[TypeRef]) -> BTreeMap<String, TypeRef> {
    params
        .iter()
        .zip(args)
        .map(|(p, a)| (p.clone(), a.clone()))
        .collect()
}

pub(crate) fn substitute_type(ty: &TypeRef, subst: &BTreeMap<String, TypeRef>) -> TypeRef {
    if subst.is_empty() {
        return ty.clone();
    }
    match &**ty {
        IrType::Var(name) => subst.get(name).cloned().unwrap_or_else(|| ty.clone()),
        IrType::Named { module, name, args } => TypeRef::new(IrType::Named {
            module: module.clone(),
            name: name.clone(),
            args: args.iter().map(|a| substitute_type(a, subst)).collect(),
        }),
        IrType::Tuple(elems) => TypeRef::new(IrType::Tuple(
            elems.iter().map(|e| substitute_type(e, subst)).collect(),
        )),
        IrType::Record { fields, tail } => TypeRef::new(IrType::Record {
            fields: fields
                .iter()
                .map(|(l, t)| (l.clone(), substitute_type(t, subst)))
                .collect(),
            tail: tail.clone(),
        }),
        _ => ty.clone(),
    }
}

pub(super) fn is_monomorphic(ty: &TypeRef) -> bool {
    match &**ty {
        IrType::Named { args, .. } => args.iter().all(is_monomorphic),
        IrType::Tuple(elems) => elems.iter().all(is_monomorphic),
        IrType::Record { fields, tail } => {
            tail.is_none() && fields.iter().all(|(_, t)| is_monomorphic(t))
        }
        IrType::Fun { param, result, .. } => is_monomorphic(param) && is_monomorphic(result),
        IrType::Var(_) | IrType::App { .. } | IrType::Forall { .. } | IrType::Exists { .. } => {
            false
        }
    }
}

pub(super) fn type_cache_key(ty: &TypeRef) -> String {
    let mut out = String::new();
    write_type_key(ty, &mut out);
    out
}

fn write_type_key(ty: &TypeRef, out: &mut String) {
    match &**ty {
        IrType::Named { module, name, args } => {
            let _ = write!(out, "N({module}.{name}");
            for a in args {
                out.push(',');
                write_type_key(a, out);
            }
            out.push(')');
        }
        IrType::Tuple(elems) => {
            out.push_str("T(");
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_type_key(e, out);
            }
            out.push(')');
        }
        IrType::Record { fields, tail } => {
            out.push_str("R(");
            let mut sorted: Vec<(&String, &TypeRef)> = fields.iter().map(|(l, t)| (l, t)).collect();
            sorted.sort_by(|(a, _), (b, _)| cmp_utf16(a, b));
            for (i, (l, t)) in sorted.into_iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{l}:");
                write_type_key(t, out);
            }
            if tail.is_some() {
                out.push_str("|open");
            }
            out.push(')');
        }
        IrType::Var(v) => {
            let _ = write!(out, "V({v})");
        }
        IrType::Fun { .. } => out.push_str("Fun"),
        IrType::App { .. } => out.push_str("App"),
        IrType::Forall { .. } => out.push_str("Forall"),
        IrType::Exists { .. } => out.push_str("Exists"),
    }
}

/// Finds every nominal type declaration that can transitively reach itself through
/// constructor fields (direct or mutual recursion).
pub(super) fn find_recursive_nominal_types(program: &Program) -> BTreeSet<(String, String)> {
    let mut edges: BTreeMap<(String, String), BTreeSet<(String, String)>> = BTreeMap::new();
    for module in &program.modules {
        for decl in &module.types {
            let key = (module.name.clone(), decl.name.clone());
            let mut refs = BTreeSet::new();
            for ctor in &decl.constructors {
                for field in &ctor.fields {
                    collect_named_refs(field, &mut refs);
                }
            }
            if let Some(alias) = &decl.alias {
                collect_named_refs(alias, &mut refs);
            }
            edges.insert(key, refs);
        }
    }

    let mut recursive = BTreeSet::new();
    for start in edges.keys() {
        let mut visited = BTreeSet::new();
        let mut stack: Vec<(String, String)> = edges[start].iter().cloned().collect();
        while let Some(cur) = stack.pop() {
            if &cur == start {
                recursive.insert(start.clone());
                break;
            }
            if visited.insert(cur.clone())
                && let Some(nexts) = edges.get(&cur)
            {
                for n in nexts {
                    stack.push(n.clone());
                }
            }
        }
    }
    recursive
}

fn collect_named_refs(ty: &TypeRef, out: &mut BTreeSet<(String, String)>) {
    match &**ty {
        IrType::Named { module, name, args } => {
            out.insert((module.clone(), name.clone()));
            for a in args {
                collect_named_refs(a, out);
            }
        }
        IrType::Tuple(elems) => {
            for e in elems {
                collect_named_refs(e, out);
            }
        }
        IrType::Record { fields, .. } => {
            for (_, t) in fields {
                collect_named_refs(t, out);
            }
        }
        IrType::Fun { param, result, .. } => {
            collect_named_refs(param, out);
            collect_named_refs(result, out);
        }
        _ => {}
    }
}
