//! Compile-time static fast codecs for `Schema.unsafe_record` in release
//! `--runtime rt` builds (#1071).

use flick_pretty::docvec;

use super::call::pure_call_parts;
use super::doc::{After, Before, Js, Stmt, block_js, call};
use super::{Gen, names};
use crate::codegen::Known;
use crate::ir::{Expr, ExprKind, Lit};

impl<'d> Gen<'_, 'd> {
    /// Release (`--runtime rt`): compiles static `Schema.unsafe_record [Schema.field ...]`
    /// definitions into direct property-access fast codecs passed to `schemaRecordOf`.
    pub(super) fn emit_static_schema_record(&mut self, fields_expr: &Expr) -> Option<Js<'d>> {
        if !self.kernel || !self.options.release || self.options.typescript() {
            return None;
        }
        let ExprKind::List(items) = &fields_expr.kind else {
            return None;
        };
        if items.is_empty() {
            return None;
        }
        let mut parsed: Vec<(String, StaticSchema)> = Vec::with_capacity(items.len());
        for item in items {
            let (head, args, _) = pure_call_parts(item, self.options.lang)?;
            let (ExprKind::Global { module, name, .. }, [label_e, schema_e]) =
                (&head.kind, args.as_slice())
            else {
                return None;
            };
            if module != "Schema" || name != "field" {
                return None;
            }
            let ExprKind::Lit(Lit::String(label)) = &label_e.kind else {
                return None;
            };
            if !names::is_property(label) || is_object_proto_key(label) {
                return None;
            }
            if parsed.iter().any(|(existing, _)| existing == label) {
                return None;
            }
            let kind = classify_static_schema(schema_e, self.options.lang)?;
            parsed.push((label.clone(), kind));
        }
        // Canonical UTF-16 key order, matching `schemaRecordOf`.
        parsed.sort_by(|(a, _), (b, _)| a.encode_utf16().cmp(b.encode_utf16()));

        let fields_js = self.expr(fields_expr);
        let fast_fail = self.rt_only("FAST_FAIL");
        let needs_none = parsed
            .iter()
            .any(|(_, k)| matches!(k, StaticSchema::Option(_)));
        let none_ref = needs_none.then(|| self.rt("none"));
        let fast_dec = self.build_static_record_fn(&parsed, fast_fail, none_ref, true);
        let fast_enc = self.build_static_record_fn(&parsed, fast_fail, none_ref, false);
        let record_of = self.rt_only("schemaRecordOf");
        Some(call(self.a, record_of, &[fields_js, fast_dec, fast_enc]))
    }

    fn build_static_record_fn(
        &mut self,
        fields: &[(String, StaticSchema)],
        fast_fail: Js<'d>,
        none_ref: Option<Js<'d>>,
        decode: bool,
    ) -> Js<'d> {
        let a = self.a;
        let arr = self.js_global("Array");
        let obj = self.js_global("Object");
        let fail_doc = fast_fail.at(a, Before::Other, After::Semicolon);
        let mut stmts: Vec<Stmt<'d>> = Vec::new();
        stmts.push(Stmt::new(
            docvec![
                a,
                "if (typeof $v !== \"object\" || $v === null || ",
                a.alloc_str(&arr),
                ".isArray($v) || ",
                a.alloc_str(&obj),
                ".getPrototypeOf($v) !== ",
                a.alloc_str(&obj),
                ".prototype) return ",
                fail_doc,
                ";"
            ],
            fast_fail.flags,
        ));
        if decode {
            stmts.push(Stmt::new(
                docvec![
                    a,
                    "let $k = 0; for (const $_ in $v) $k++; if ($k !== ",
                    fields.len(),
                    ") return ",
                    fail_doc,
                    ";"
                ],
                fast_fail.flags,
            ));
        }
        let mut lit_entries = Vec::with_capacity(fields.len());
        for (i, (label, kind)) in fields.iter().enumerate() {
            let out_var = format!("$f{i}");
            stmts.push(self.emit_static_record_field(i, label, *kind, fast_fail, none_ref, decode));
            lit_entries.push(format!("{label}: {out_var}"));
        }
        stmts.push(Stmt::new(
            docvec![a, "return { ", a.alloc_str(&lit_entries.join(", ")), " };"],
            0,
        ));
        let body = block_js(a, &stmts);
        self.lambda_of("$v", body)
    }

    fn emit_static_record_field(
        &self,
        idx: usize,
        label: &str,
        kind: StaticSchema,
        fast_fail: Js<'d>,
        none_ref: Option<Js<'d>>,
        decode: bool,
    ) -> Stmt<'d> {
        let a = self.a;
        let num = self.js_global("Number");
        let arr = self.js_global("Array");
        let fail = fast_fail.atom().expect("rt binding is a leaf");
        let out = format!("$f{idx}");
        let raw = format!("$r{idx}");
        let (code, flags) = match kind {
            StaticSchema::Prim(prim) => {
                let check = prim_fail_cond(&out, prim, &num);
                (
                    format!("const {out} = $v.{label}; if ({check}) return {fail};"),
                    fast_fail.flags,
                )
            }
            StaticSchema::Option(prim) if decode => {
                let ok = prim_ok_cond(&raw, prim, &num);
                let none_js = none_ref.expect("option needs none");
                let none = none_js.atom().expect("rt none is a leaf");
                (
                    format!(
                        "const {raw} = $v.{label}; let {out}; if ({raw} === null) {out} = {none}; else if ({ok}) {out} = {{ _tag: \"Some\", value: {raw} }}; else return {fail};"
                    ),
                    fast_fail.flags | none_js.flags,
                )
            }
            StaticSchema::Option(prim) => {
                let val_expr = format!("{raw}.value");
                let ok = prim_ok_cond(&val_expr, prim, &num);
                (
                    format!(
                        "const {raw} = $v.{label}; if (typeof {raw} !== \"object\" || {raw} === null) return {fail}; let {out}; if ({raw}._tag === \"None\") {out} = null; else if ({raw}._tag === \"Some\" && {ok}) {out} = {raw}.value; else return {fail};"
                    ),
                    fast_fail.flags,
                )
            }
            StaticSchema::List(prim) => {
                let elem = format!("$x{idx}");
                let len = format!("$n{idx}");
                let iter = format!("$j{idx}");
                let fail_x = prim_fail_cond(&elem, prim, &num);
                (
                    format!(
                        "const {raw} = $v.{label}; if (!{arr}.isArray({raw})) return {fail}; const {len} = {raw}.length; const {out} = new {arr}({len}); for (let {iter} = 0; {iter} < {len}; {iter}++) {{ const {elem} = {raw}[{iter}]; if ({fail_x}) return {fail}; {out}[{iter}] = {elem}; }}"
                    ),
                    fast_fail.flags,
                )
            }
        };
        Stmt::new(docvec![a, a.alloc_str(&code)], flags)
    }
}

#[derive(Clone, Copy)]
enum PrimSchema {
    Bool,
    Int,
    Number,
    String,
}

#[derive(Clone, Copy)]
enum StaticSchema {
    Prim(PrimSchema),
    Option(PrimSchema),
    List(PrimSchema),
}

fn classify_prim_schema(e: &Expr) -> Option<PrimSchema> {
    let ExprKind::Global { module, name, .. } = &e.kind else {
        return None;
    };
    if module != "Schema" {
        return None;
    }
    match name.as_str() {
        "bool" => Some(PrimSchema::Bool),
        "int" => Some(PrimSchema::Int),
        "number" => Some(PrimSchema::Number),
        "string" => Some(PrimSchema::String),
        _ => None,
    }
}

fn classify_static_schema(e: &Expr, lang: &Known<'_>) -> Option<StaticSchema> {
    if let Some(p) = classify_prim_schema(e) {
        return Some(StaticSchema::Prim(p));
    }
    let (head, args, _) = pure_call_parts(e, lang)?;
    let (ExprKind::Global { module, name, .. }, [inner]) = (&head.kind, args.as_slice()) else {
        return None;
    };
    if module != "Schema" {
        return None;
    }
    match name.as_str() {
        "option" => Some(StaticSchema::Option(classify_prim_schema(inner)?)),
        "list" => Some(StaticSchema::List(classify_prim_schema(inner)?)),
        _ => None,
    }
}

fn prim_ok_cond(var: &str, p: PrimSchema, num: &str) -> String {
    match p {
        PrimSchema::Bool => format!("typeof {var} === \"boolean\""),
        PrimSchema::String => format!("typeof {var} === \"string\""),
        PrimSchema::Number => format!("typeof {var} === \"number\" && {num}.isFinite({var})"),
        PrimSchema::Int => format!(
            "typeof {var} === \"number\" && {num}.isInteger({var}) && {var} >= -2147483648 && {var} <= 2147483647"
        ),
    }
}

fn prim_fail_cond(var: &str, p: PrimSchema, num: &str) -> String {
    match p {
        PrimSchema::Bool => format!("typeof {var} !== \"boolean\""),
        PrimSchema::String => format!("typeof {var} !== \"string\""),
        PrimSchema::Number => format!("typeof {var} !== \"number\" || !{num}.isFinite({var})"),
        PrimSchema::Int => format!(
            "typeof {var} !== \"number\" || !{num}.isInteger({var}) || {var} < -2147483648 || {var} > 2147483647"
        ),
    }
}

fn is_object_proto_key(key: &str) -> bool {
    matches!(
        key,
        "__proto__"
            | "constructor"
            | "toString"
            | "valueOf"
            | "hasOwnProperty"
            | "isPrototypeOf"
            | "propertyIsEnumerable"
            | "toLocaleString"
            | "__defineGetter__"
            | "__defineSetter__"
            | "__lookupGetter__"
            | "__lookupSetter__"
    )
}
