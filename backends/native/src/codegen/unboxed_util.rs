//! Type substitution, monomorphicity, cache keying, and recursion-cycle detection for `UnboxedCatalog`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_ir::{IrType, Lang, Program, TypeDecl, TypeRef, cmp_utf16};

use super::types::{LlvmType, lang_of};

pub(super) fn resolve_primitive_fast(program: &Program, ty: &TypeRef) -> Option<LlvmType> {
    match &**ty {
        IrType::Fun { .. }
        | IrType::Var(_)
        | IrType::App { .. }
        | IrType::Forall { .. }
        | IrType::Exists { .. } => Some(LlvmType::Ptr),
        IrType::Named { module, name, .. } => {
            let lang = lang_of(program, module, name)?;
            match lang {
                Lang::Bool => Some(LlvmType::I1),
                Lang::Int8 | Lang::UInt8 => Some(LlvmType::I8),
                Lang::Int16 | Lang::UInt16 => Some(LlvmType::I16),
                Lang::Int | Lang::UInt32 | Lang::Unit => Some(LlvmType::I32),
                Lang::Int64 | Lang::UInt64 => Some(LlvmType::I64),
                Lang::Float32 => Some(LlvmType::F32),
                Lang::Float => Some(LlvmType::F64),
                Lang::Option | Lang::Result => None,
                _ => Some(LlvmType::Ptr),
            }
        }
        _ => None,
    }
}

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

pub(super) fn normalize_type_app(ty: &TypeRef) -> TypeRef {
    match &**ty {
        IrType::App { head, args } => {
            let norm_head = normalize_type_app(head);
            let norm_args: Vec<TypeRef> = args.iter().map(normalize_type_app).collect();
            if let IrType::Named {
                module,
                name,
                args: hargs,
            } = &*norm_head
            {
                let mut combined = hargs.clone();
                combined.extend(norm_args);
                return TypeRef::new(IrType::Named {
                    module: module.clone(),
                    name: name.clone(),
                    args: combined,
                });
            }
            TypeRef::new(IrType::App {
                head: norm_head,
                args: norm_args,
            })
        }
        _ => ty.clone(),
    }
}

pub(super) fn subst_full(ty: &TypeRef, subst: &BTreeMap<String, TypeRef>) -> TypeRef {
    if subst.is_empty() {
        return normalize_type_app(ty);
    }
    let out = match &**ty {
        IrType::Var(name) => subst.get(name).cloned().unwrap_or_else(|| ty.clone()),
        IrType::Named { module, name, args } => TypeRef::new(IrType::Named {
            module: module.clone(),
            name: name.clone(),
            args: args.iter().map(|a| subst_full(a, subst)).collect(),
        }),
        IrType::App { head, args } => TypeRef::new(IrType::App {
            head: subst_full(head, subst),
            args: args.iter().map(|a| subst_full(a, subst)).collect(),
        }),
        IrType::Fun {
            param,
            stage,
            result,
        } => TypeRef::new(IrType::Fun {
            param: subst_full(param, subst),
            stage: *stage,
            result: subst_full(result, subst),
        }),
        IrType::Tuple(elems) => TypeRef::new(IrType::Tuple(
            elems.iter().map(|e| subst_full(e, subst)).collect(),
        )),
        IrType::Record { fields, tail } => TypeRef::new(IrType::Record {
            fields: fields
                .iter()
                .map(|(l, t)| (l.clone(), subst_full(t, subst)))
                .collect(),
            tail: tail.clone(),
        }),
        IrType::Forall {
            vars,
            constraints,
            body,
        } => {
            let mut inner_subst = subst.clone();
            for v in vars {
                inner_subst.remove(v);
            }
            TypeRef::new(IrType::Forall {
                vars: vars.clone(),
                constraints: constraints.clone(),
                body: subst_full(body, &inner_subst),
            })
        }
        IrType::Exists { .. } => ty.clone(),
    };
    normalize_type_app(&out)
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

/// Full structural type key including `Fun`, `Forall`, `App`, and `Exists` children
/// for deduplicating closure boundary adapters per `ModuleWriter`.
pub(super) fn full_type_key(ty: &TypeRef) -> String {
    let mut out = String::new();
    write_full_type_key(ty, &mut out);
    out
}

fn write_full_type_key(ty: &TypeRef, out: &mut String) {
    match &**ty {
        IrType::Named { module, name, args } => {
            let _ = write!(out, "N({module}.{name}");
            for a in args {
                out.push(',');
                write_full_type_key(a, out);
            }
            out.push(')');
        }
        IrType::Tuple(elems) => {
            out.push_str("T(");
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_full_type_key(e, out);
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
                write_full_type_key(t, out);
            }
            if tail.is_some() {
                out.push_str("|open");
            }
            out.push(')');
        }
        IrType::Var(v) => {
            let _ = write!(out, "V({v})");
        }
        IrType::Fun { param, result, .. } => {
            out.push_str("F(");
            write_full_type_key(param, out);
            out.push_str("->");
            write_full_type_key(result, out);
            out.push(')');
        }
        IrType::App { head, args } => {
            out.push_str("A(");
            write_full_type_key(head, out);
            for a in args {
                out.push(',');
                write_full_type_key(a, out);
            }
            out.push(')');
        }
        IrType::Forall {
            constraints, body, ..
        } => {
            let _ = write!(out, "Q({},", constraints.len());
            write_full_type_key(body, out);
            out.push(')');
        }
        IrType::Exists { body, .. } => {
            out.push_str("E(");
            write_full_type_key(body, out);
            out.push(')');
        }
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

impl super::unboxed::UnboxedCatalog {
    /// Resolves the LLVM representation of `Option T` from its payload LLVM type,
    /// matching `try_unbox_nominal` even when a schema AST node lacks a monomorphic `TypeRef`.
    pub fn resolve_option_layout(&mut self, payload_ty: LlvmType) -> LlvmType {
        let fields = vec![LlvmType::I1, payload_ty];
        let bytes = self.struct_byte_size(&fields);
        if bytes <= super::unboxed::MAX_UNBOXED_BYTES {
            let id = self.register(
                super::unboxed::AggKind::OptionTag {
                    nullary_tag: 0,
                    payload_tag: 1,
                    payload_ty,
                },
                fields,
                bytes,
            );
            LlvmType::Agg(id)
        } else {
            LlvmType::Ptr
        }
    }

    /// Resolves the LLVM representation of a closed record from its UTF-16-sorted
    /// labels and field LLVM types, matching `resolve_type_uncached` for `IrType::Record`.
    pub fn resolve_record_layout(
        &mut self,
        labels: Vec<String>,
        fields: Vec<LlvmType>,
    ) -> LlvmType {
        if fields.is_empty() || fields.len() > super::unboxed::MAX_UNBOXED_FIELDS {
            return LlvmType::Ptr;
        }
        self.try_register_product(fields, Some(labels))
            .unwrap_or(LlvmType::Ptr)
    }
}
