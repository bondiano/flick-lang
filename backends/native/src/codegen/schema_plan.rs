//! Compile-time static resolution of `Schema` and `Codec` expressions/types
//! into typed [`NativeSchemaPlan`] trees for `flick/native`.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend::sha256;
use flick_backend_support::specialize::{SpecExpr, SpecExprKind};
use flick_ir::{Lit, cmp_utf16};

use super::expr::FnLower;
use super::types::LlvmType;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct NativeAdtVariant {
    pub name: String,
    pub tag: u32,
    pub fields: Vec<(NativeSchemaPlan, LlvmType)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum NativeSchemaPlan {
    Unit,
    Bool,
    Int,
    Int8,
    Int16,
    Int64,
    UInt8,
    UInt16,
    UInt32,
    UInt64,
    Float,
    Float32,
    String,
    BigInt,
    Unknown,
    List {
        elem: Box<Self>,
        elem_ty: LlvmType,
        elem_storage: LlvmType,
        elem_size: u32,
        elem_kind: u32,
    },
    Option {
        inner: Box<Self>,
        inner_ty: LlvmType,
        opt_ty: LlvmType,
    },
    TaggedOption {
        inner: Box<Self>,
        inner_ty: LlvmType,
        opt_ty: LlvmType,
    },
    Result {
        err: Box<Self>,
        ok: Box<Self>,
        err_ty: LlvmType,
        ok_ty: LlvmType,
        res_ty: LlvmType,
    },
    Record {
        fields: Vec<(String, Self, LlvmType)>,
        rec_ty: LlvmType,
    },
    Tuple {
        items: Vec<(Self, LlvmType)>,
        tup_ty: LlvmType,
    },
    Adt {
        rec_key: Option<String>,
        variants: Vec<NativeAdtVariant>,
        adt_ty: LlvmType,
        is_enum: bool,
    },
    RecRef {
        key: String,
        llvm_ty: LlvmType,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum NativeCodecKind {
    Json(NativeSchemaPlan),
    Fln(NativeSchemaPlan),
}

impl NativeSchemaPlan {
    #[must_use]
    pub(super) fn llvm_type(&self) -> LlvmType {
        match self {
            Self::Unit | Self::Int | Self::UInt32 => LlvmType::I32,
            Self::Bool => LlvmType::I1,
            Self::Int8 | Self::UInt8 => LlvmType::I8,
            Self::Int16 | Self::UInt16 => LlvmType::I16,
            Self::Int64 | Self::UInt64 => LlvmType::I64,
            Self::Float => LlvmType::F64,
            Self::Float32 => LlvmType::F32,
            Self::String | Self::BigInt | Self::Unknown | Self::List { .. } => LlvmType::Ptr,
            Self::Option { opt_ty, .. } | Self::TaggedOption { opt_ty, .. } => *opt_ty,
            Self::Result { res_ty, .. } => *res_ty,
            Self::Record { rec_ty, .. } => *rec_ty,
            Self::Tuple { tup_ty, .. } => *tup_ty,
            Self::Adt { adt_ty, .. } => *adt_ty,
            Self::RecRef { llvm_ty, .. } => *llvm_ty,
        }
    }

    #[must_use]
    pub(super) fn short_hash(&self) -> String {
        let mut key = String::new();
        self.write_key(&mut key);
        sha256(key.as_bytes())[..16].to_owned()
    }

    fn write_key(&self, out: &mut String) {
        match self {
            Self::Unit => out.push('U'),
            Self::Bool => out.push('B'),
            Self::Int => out.push_str("i32"),
            Self::Int8 => out.push_str("i8"),
            Self::Int16 => out.push_str("i16"),
            Self::Int64 => out.push_str("i64"),
            Self::UInt8 => out.push_str("u8"),
            Self::UInt16 => out.push_str("u16"),
            Self::UInt32 => out.push_str("u32"),
            Self::UInt64 => out.push_str("u64"),
            Self::Float => out.push_str("f64"),
            Self::Float32 => out.push_str("f32"),
            Self::String => out.push('S'),
            Self::BigInt => out.push_str("BI"),
            Self::Unknown => out.push_str("Unk"),
            Self::List {
                elem,
                elem_ty,
                elem_kind,
                ..
            } => {
                let _ = write!(out, "L({},{elem_kind},", elem_ty.ir_name());
                elem.write_key(out);
                out.push(')');
            }
            Self::Option {
                inner,
                inner_ty,
                opt_ty,
            } => {
                let _ = write!(out, "O({},{},", opt_ty.ir_name(), inner_ty.ir_name());
                inner.write_key(out);
                out.push(')');
            }
            Self::TaggedOption {
                inner,
                inner_ty,
                opt_ty,
            } => {
                let _ = write!(out, "TO({},{},", opt_ty.ir_name(), inner_ty.ir_name());
                inner.write_key(out);
                out.push(')');
            }
            Self::Result {
                err, ok, res_ty, ..
            } => {
                let _ = write!(out, "Res({},", res_ty.ir_name());
                err.write_key(out);
                out.push(',');
                ok.write_key(out);
                out.push(')');
            }
            Self::Record { fields, rec_ty } => {
                let _ = write!(out, "R({},", rec_ty.ir_name());
                for (k, p, lt) in fields {
                    let _ = write!(out, "{k}:{}:", lt.ir_name());
                    p.write_key(out);
                    out.push(';');
                }
                out.push(')');
            }
            Self::Tuple { items, tup_ty } => {
                let _ = write!(out, "T({},", tup_ty.ir_name());
                for (p, lt) in items {
                    let _ = write!(out, "{}:", lt.ir_name());
                    p.write_key(out);
                    out.push(',');
                }
                out.push(')');
            }
            Self::Adt {
                rec_key,
                variants,
                adt_ty,
                is_enum,
            } => {
                let rk = rec_key.as_deref().unwrap_or("");
                let _ = write!(out, "A({rk},{},{is_enum},", adt_ty.ir_name());
                for v in variants {
                    let _ = write!(out, "{}#{}(", v.name, v.tag);
                    for (p, lt) in &v.fields {
                        let _ = write!(out, "{}:", lt.ir_name());
                        p.write_key(out);
                        out.push(',');
                    }
                    out.push(')');
                }
                out.push(')');
            }
            Self::RecRef { key, llvm_ty } => {
                let _ = write!(out, "Rec({key},{})", llvm_ty.ir_name());
            }
        }
    }
}

fn strip_expr(mut e: &SpecExpr) -> &SpecExpr {
    loop {
        match &e.kind {
            SpecExprKind::Box { expr, .. }
            | SpecExprKind::Unbox { expr, .. }
            | SpecExprKind::Lift(expr, _) => e = expr,
            SpecExprKind::Block(stmts, tail) if stmts.is_empty() => e = tail,
            SpecExprKind::Dicts(inner, ds) if ds.is_empty() => e = inner,
            _ => return e,
        }
    }
}

fn split_spine(expr: &SpecExpr) -> (&SpecExpr, Vec<&SpecExpr>) {
    let mut args = Vec::new();
    let mut head = strip_expr(expr);
    while let SpecExprKind::App { func, arg, .. } = &head.kind {
        args.push(arg.as_ref());
        head = strip_expr(func);
    }
    args.reverse();
    (head, args)
}

impl FnLower<'_> {
    pub(super) fn resolve_schema_structural(
        &mut self,
        expr: &SpecExpr,
    ) -> Option<NativeSchemaPlan> {
        let mut vis = BTreeSet::new();
        self.resolve_schema_rec(expr, 0, &mut vis)
    }

    pub(super) fn resolve_codec_structural(&mut self, expr: &SpecExpr) -> Option<NativeCodecKind> {
        let mut vis = BTreeSet::new();
        let top_val_ty = self.unwrap_codec_val_type(expr.ty.as_ref());
        self.resolve_codec_rec(expr, top_val_ty.as_ref(), 0, &mut vis)
    }

    pub(super) fn resolve_codec_plan(&mut self, expr: &SpecExpr) -> Option<NativeCodecKind> {
        if let Some(structural) = self.resolve_codec_structural(expr) {
            return Some(structural);
        }
        self.plan_from_codec_expr_ty(expr)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "structural codec plan resolution across combinators"
    )]
    fn resolve_codec_rec(
        &mut self,
        expr: &SpecExpr,
        expected_val_ty: Option<&flick_ir::TypeRef>,
        depth: usize,
        vis: &mut BTreeSet<String>,
    ) -> Option<NativeCodecKind> {
        if depth > 16 {
            return None;
        }
        let own_val_ty = self.unwrap_codec_val_type(expr.ty.as_ref());
        let eff_val_ty = own_val_ty.as_ref().or(expected_val_ty);
        let (head, args) = split_spine(expr);
        match &head.kind {
            SpecExprKind::Local(n) if args.is_empty() => self.local_codecs.get(n).cloned(),
            SpecExprKind::CallDirect { target, dicts } if dicts.is_empty() && args.is_empty() => {
                if !vis.insert(target.0.clone()) {
                    return None;
                }
                let out = self
                    .specialized
                    .definitions
                    .get(target)
                    .map(|d| &d.body)
                    .and_then(|b| self.resolve_codec_rec(b, eff_val_ty, depth + 1, vis));
                vis.remove(&target.0);
                out
            }
            SpecExprKind::CallForeign { module, name, .. } => {
                let b = self.lookup_foreign_binding(module, name);
                let fname = b.as_ref().map_or(name.as_str(), |(_, n)| n.as_str());
                match (fname, args.as_slice()) {
                    ("schemaJsonCodec" | "json", [s]) => {
                        let plan = self.resolve_schema_rec(s, depth + 1, vis).or_else(|| {
                            matches!(strip_expr(s).kind, SpecExprKind::Lit(_))
                                .then(|| self.plan_from_codec_expr_ty(expr))
                                .flatten()
                                .and_then(|k| match k {
                                    NativeCodecKind::Json(p) => Some(p),
                                    NativeCodecKind::Fln(_) => None,
                                })
                        })?;
                        Some(NativeCodecKind::Json(plan))
                    }
                    ("schemaFlnCodec" | "fln", [s]) => Some(NativeCodecKind::Fln(
                        self.resolve_schema_rec(s, depth + 1, vis)?,
                    )),
                    ("identity", [inner]) => {
                        self.resolve_codec_rec(inner, eff_val_ty, depth + 1, vis)
                    }
                    ("codecBool", []) => Some(NativeCodecKind::Json(NativeSchemaPlan::Bool)),
                    ("codecString", []) => Some(NativeCodecKind::Json(NativeSchemaPlan::String)),
                    ("codecInt", []) => Some(NativeCodecKind::Json(NativeSchemaPlan::Int)),
                    ("codecNumberFinite" | "codecNumberLossless", []) => {
                        Some(NativeCodecKind::Json(NativeSchemaPlan::Float))
                    }
                    ("codecList", [inner]) => {
                        let inner_expected = eff_val_ty.and_then(|t| match &*self.unfold_ty(t) {
                            flick_ir::IrType::Named { args, .. } if args.len() == 1 => {
                                Some(args[0].clone())
                            }
                            _ => None,
                        });
                        match self.resolve_codec_rec(
                            inner,
                            inner_expected.as_ref(),
                            depth + 1,
                            vis,
                        )? {
                            NativeCodecKind::Json(it) => {
                                Some(NativeCodecKind::Json(self.make_list_plan(it)))
                            }
                            NativeCodecKind::Fln(it) => {
                                Some(NativeCodecKind::Fln(self.make_list_plan(it)))
                            }
                        }
                    }
                    ("codecTaggedOption", [inner]) => {
                        let inner_expected = eff_val_ty.and_then(|t| match &*self.unfold_ty(t) {
                            flick_ir::IrType::Named { args, .. } if args.len() == 1 => {
                                Some(args[0].clone())
                            }
                            _ => None,
                        });
                        let NativeCodecKind::Json(inner_plan) =
                            self.resolve_codec_rec(inner, inner_expected.as_ref(), depth + 1, vis)?
                        else {
                            return None;
                        };
                        let inner_ty = inner_plan.llvm_type();
                        let opt_ty = eff_val_ty
                            .map(|t| self.catalog.resolve_type(self.program, t))
                            .filter(|ty| *ty != LlvmType::Ptr)
                            .unwrap_or_else(|| self.catalog.resolve_option_layout(inner_ty));
                        Some(NativeCodecKind::Json(NativeSchemaPlan::TaggedOption {
                            inner: Box::new(inner_plan),
                            inner_ty,
                            opt_ty,
                        }))
                    }
                    _ => None,
                }
            }
            SpecExprKind::CallDirect { target, dicts }
                if dicts.is_empty()
                    && (target.0 == "Fln.Codec.codec"
                        || target.0.starts_with("Fln.Codec.codec$"))
                    && args.len() == 1 =>
            {
                Some(NativeCodecKind::Fln(
                    self.resolve_schema_rec(args[0], depth + 1, vis)
                        .or_else(|| self.plan_from_schema_expr_ty(args[0]))?,
                ))
            }
            _ => None,
        }
    }

    fn resolve_schema_rec(
        &mut self,
        expr: &SpecExpr,
        depth: usize,
        vis: &mut BTreeSet<String>,
    ) -> Option<NativeSchemaPlan> {
        if depth > 16 {
            return None;
        }
        let (head, args) = split_spine(expr);
        match &head.kind {
            SpecExprKind::Local(n) if args.is_empty() => self.local_schemas.get(n).cloned(),
            SpecExprKind::CallDirect { target, dicts } if dicts.is_empty() && args.is_empty() => {
                if !vis.insert(target.0.clone()) {
                    return None;
                }
                let out = self
                    .specialized
                    .definitions
                    .get(target)
                    .map(|d| &d.body)
                    .and_then(|b| self.resolve_schema_rec(b, depth + 1, vis));
                vis.remove(&target.0);
                out
            }
            SpecExprKind::CallForeign { module, name, .. } => {
                let b = self.lookup_foreign_binding(module, name);
                let fname = b.as_ref().map_or(name.as_str(), |(_, n)| n.as_str());
                match (fname, args.as_slice()) {
                    ("schemaUnit", []) => Some(NativeSchemaPlan::Unit),
                    ("schemaBool", []) => Some(NativeSchemaPlan::Bool),
                    ("schemaInt", []) => Some(NativeSchemaPlan::Int),
                    ("schemaInt8", []) => Some(NativeSchemaPlan::Int8),
                    ("schemaInt16", []) => Some(NativeSchemaPlan::Int16),
                    ("schemaInt64", []) => Some(NativeSchemaPlan::Int64),
                    ("schemaUInt8", []) => Some(NativeSchemaPlan::UInt8),
                    ("schemaUInt16", []) => Some(NativeSchemaPlan::UInt16),
                    ("schemaUInt32", []) => Some(NativeSchemaPlan::UInt32),
                    ("schemaUInt64", []) => Some(NativeSchemaPlan::UInt64),
                    ("schemaNumber", []) => Some(NativeSchemaPlan::Float),
                    ("schemaFloat32", []) => Some(NativeSchemaPlan::Float32),
                    ("schemaString", []) => Some(NativeSchemaPlan::String),
                    ("schemaBigint", []) => Some(NativeSchemaPlan::BigInt),
                    ("schemaUnknown", []) => Some(NativeSchemaPlan::Unknown),
                    ("schemaList", [inner]) => {
                        let it = self.resolve_schema_rec(inner, depth + 1, vis)?;
                        Some(self.make_list_plan(it))
                    }
                    ("schemaOption", [inner]) => {
                        let it = self.resolve_schema_rec(inner, depth + 1, vis)?;
                        let inner_ty = it.llvm_type();
                        let opt_ty = expr
                            .ty
                            .as_ref()
                            .and_then(|t| self.unwrap_schema_type(t))
                            .map(|t| self.catalog.resolve_type(self.program, &t))
                            .filter(|ty| *ty != LlvmType::Ptr)
                            .unwrap_or_else(|| self.catalog.resolve_option_layout(inner_ty));
                        Some(NativeSchemaPlan::Option {
                            inner: Box::new(it),
                            inner_ty,
                            opt_ty,
                        })
                    }
                    ("schemaRecordOf", [fields_e]) => {
                        self.resolve_record_schema(expr, fields_e, depth, vis)
                    }
                    ("schemaLazyOf", [_, thunk]) => {
                        if let SpecExprKind::Lambda { body, .. } = &strip_expr(thunk).kind {
                            self.resolve_schema_rec(body, depth + 1, vis)
                        } else {
                            None
                        }
                    }
                    ("schemaUnboxed", [inner]) | ("schemaWithGenerator", [_, inner]) => {
                        self.resolve_schema_rec(inner, depth + 1, vis)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn resolve_record_schema(
        &mut self,
        whole: &SpecExpr,
        fields_e: &SpecExpr,
        depth: usize,
        vis: &mut BTreeSet<String>,
    ) -> Option<NativeSchemaPlan> {
        let SpecExprKind::List(items) = &strip_expr(fields_e).kind else {
            return None;
        };
        if items.len() > 64 {
            return None;
        }
        let mut parsed = Vec::with_capacity(items.len());
        for item in items {
            let (fh, fargs) = split_spine(item);
            let SpecExprKind::CallForeign { module, name, .. } = &fh.kind else {
                return None;
            };
            let b = self.lookup_foreign_binding(module, name);
            let fname = b.as_ref().map_or(name.as_str(), |(_, n)| n.as_str());
            if fname != "schemaField" || fargs.len() != 2 {
                return None;
            }
            let SpecExprKind::Lit(Lit::String(label)) = &strip_expr(fargs[0]).kind else {
                return None;
            };
            let fplan = self
                .resolve_schema_rec(fargs[1], depth + 1, vis)
                .or_else(|| self.plan_from_schema_expr_ty(fargs[1]))?;
            let flt = fplan.llvm_type();
            parsed.push((label.clone(), fplan, flt));
        }
        parsed.sort_by(|a, b| cmp_utf16(&a.0, &b.0));
        let rec_ty = whole
            .ty
            .as_ref()
            .and_then(|t| self.unwrap_schema_type(t))
            .map(|t| self.catalog.resolve_type(self.program, &t))
            .filter(|ty| *ty != LlvmType::Ptr)
            .unwrap_or_else(|| {
                let labels: Vec<String> = parsed.iter().map(|(l, _, _)| l.clone()).collect();
                let field_tys: Vec<LlvmType> = parsed.iter().map(|(_, _, lt)| *lt).collect();
                self.catalog.resolve_record_layout(labels, field_tys)
            });
        Some(NativeSchemaPlan::Record {
            fields: parsed,
            rec_ty,
        })
    }
}
