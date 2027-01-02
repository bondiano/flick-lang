//! End-to-end execution regression test for tagged-ADT JSON `Codec.decode`
//! and `Codec.encode` round-tripping on `flick/native`.

use std::slice;

use flick_ir::{
    Arm, Constructor, ConstructorDecl, ExprKind, IrType, Lang, LangItem, Lit, Namespace, Pat, Rep,
    TypeDecl, TypeRef,
};

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_cps_fixtures::host_export;
use super::tests_fixtures::{
    app, expr, fun_ty, global, local, make_module, make_program, param, value_item,
};
use super::tests_http_streams::{compile_and_run_http, foreign_item, named_ty};
use super::{EmitOptions, emit_with_options};

fn ctor_decl(name: &str, fields: Vec<TypeRef>) -> ConstructorDecl {
    ConstructorDecl {
        name: name.into(),
        rep: Rep::Tagged,
        type_params: Vec::new(),
        existentials: Vec::new(),
        constraints: Vec::new(),
        fields,
        record: None,
        #[cfg(not(target_arch = "wasm32"))]
        record_written_order: None,
        result_args: None,
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "builds end-to-end tagged-ADT JSON Codec.decode + Codec.encode IR fixture"
)]
fn adt_json_codec_decode_and_encode_roundtrip_execute_natively() {
    let f = named_ty("Prelude", "Float", Vec::new());
    let s_ty = named_ty("Prelude", "String", Vec::new());
    let json_ty = named_ty("Json", "Json", Vec::new());
    let part_ty = named_ty("AdtJson", "Part", Vec::new());
    let codec_ty = named_ty("Prelude", "Codec", vec![json_ty.clone(), part_ty.clone()]);
    let err_ty = named_ty("Prelude", "SchemaError", Vec::new());
    let res_json = named_ty("Prelude", "Result", vec![err_ty.clone(), json_ty.clone()]);

    let prelude_mod = make_module(
        "Prelude",
        Vec::new(),
        vec![
            TypeDecl {
                name: "Result".into(),
                params: vec!["e".into(), "a".into()],
                error: false,
                constructors: vec![
                    ctor_decl("Err", vec![TypeRef::new(IrType::Var("e".into()))]),
                    ctor_decl("Ok", vec![TypeRef::new(IrType::Var("a".into()))]),
                ],
                alias: None,
                foreign_forms: Vec::new(),
            },
            TypeDecl {
                name: "SchemaError".into(),
                params: Vec::new(),
                error: true,
                constructors: vec![ctor_decl(
                    "SchemaError",
                    vec![named_ty("Prelude", "List", vec![s_ty.clone()])],
                )],
                alias: None,
                foreign_forms: Vec::new(),
            },
        ],
        Vec::new(),
    );
    let json_mod = make_module(
        "Json",
        vec![
            foreign_item(
                "parse",
                "flick:rt",
                "jsonParse",
                1,
                fun_ty(slice::from_ref(&s_ty), res_json.clone()),
            ),
            foreign_item(
                "stringify",
                "flick:rt",
                "jsonStringify",
                1,
                fun_ty(slice::from_ref(&json_ty), s_ty.clone()),
            ),
        ],
        Vec::new(),
        Vec::new(),
    );
    let codec_mod = make_module(
        "Codec",
        vec![
            foreign_item(
                "json",
                "flick:rt",
                "schemaJsonCodec",
                1,
                fun_ty(slice::from_ref(&s_ty), codec_ty.clone()),
            ),
            foreign_item(
                "decode",
                "flick:rt",
                "codecDecode",
                2,
                fun_ty(&[codec_ty.clone(), json_ty.clone()], part_ty.clone()),
            ),
            foreign_item(
                "encode",
                "flick:rt",
                "codecEncode",
                2,
                fun_ty(&[codec_ty.clone(), part_ty.clone()], json_ty.clone()),
            ),
        ],
        Vec::new(),
        Vec::new(),
    );

    let part_decl = TypeDecl {
        name: "Part".into(),
        params: Vec::new(),
        error: false,
        constructors: vec![
            ctor_decl("Bolt", vec![f.clone()]),
            ctor_decl("Panel", vec![f.clone(), f]),
        ],
        alias: None,
        foreign_forms: Vec::new(),
    };
    let ok_ctor = Constructor {
        module: "Prelude".into(),
        ty: "Result".into(),
        name: "Ok".into(),
        arity: 1,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![json_ty.clone()],
        type_args: vec![err_ty, json_ty.clone()],
    };
    let codec_expr = app(
        global(
            "Codec",
            "json",
            fun_ty(slice::from_ref(&s_ty), codec_ty.clone()),
        ),
        expr(ExprKind::Lit(Lit::String(String::new())), s_ty.clone()),
        codec_ty.clone(),
    );
    let parsed = app(
        global(
            "Json",
            "parse",
            fun_ty(slice::from_ref(&s_ty), res_json.clone()),
        ),
        local("raw", s_ty.clone()),
        res_json,
    );
    let roundtrip = expr(
        ExprKind::Match(
            Box::new(parsed),
            vec![
                Arm {
                    pat: Pat::Con(ok_ctor, vec![Pat::Bind("doc".into())]),
                    binder_types: vec![("doc".into(), json_ty.clone())],
                    guard: None,
                    body: app(
                        global(
                            "Json",
                            "stringify",
                            fun_ty(slice::from_ref(&json_ty), s_ty.clone()),
                        ),
                        app(
                            app(
                                global(
                                    "Codec",
                                    "encode",
                                    fun_ty(&[codec_ty.clone(), part_ty.clone()], json_ty.clone()),
                                ),
                                codec_expr.clone(),
                                json_ty.clone(),
                            ),
                            app(
                                app(
                                    global(
                                        "Codec",
                                        "decode",
                                        fun_ty(&[codec_ty, json_ty.clone()], part_ty.clone()),
                                    ),
                                    codec_expr,
                                    part_ty.clone(),
                                ),
                                local("doc", json_ty.clone()),
                                part_ty,
                            ),
                            json_ty,
                        ),
                        s_ty.clone(),
                    ),
                },
                Arm {
                    pat: Pat::Wild,
                    binder_types: Vec::new(),
                    guard: None,
                    body: expr(ExprKind::Lit(Lit::String("parse-err".into())), s_ty.clone()),
                },
            ],
        ),
        s_ty.clone(),
    );
    let main_mod = make_module(
        "AdtJson",
        vec![value_item(
            "roundtrip",
            fun_ty(slice::from_ref(&s_ty), s_ty.clone()),
            expr(
                ExprKind::Lambda {
                    params: vec![param("raw", s_ty.clone())],
                    body: Box::new(roundtrip),
                },
                fun_ty(slice::from_ref(&s_ty), s_ty.clone()),
            ),
        )],
        vec![part_decl],
        vec![host_export("roundtrip")],
    );
    let mut prog = make_program(vec![prelude_mod, json_mod, codec_mod, main_mod]);
    prog.lang.push(LangItem {
        lang: Lang::Float.name().into(),
        module: "Prelude".into(),
        namespace: Namespace::Type,
        name: "Float".into(),
        package: None,
    });
    prog.lang.push(LangItem {
        lang: Lang::Result.name().into(),
        module: "Prelude".into(),
        namespace: Namespace::Type,
        name: "Result".into(),
        package: None,
    });
    let emitted = emit_with_options(
        &prog,
        None,
        &[("AdtJson".into(), "roundtrip".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit");
    assert!(
        emitted.llvm_ir.contains("flick_json_obj_find_ascii"),
        "expected tagged-ADT JSON decoder in emitted IR"
    );
    let sym = &emitted.exports[0].llvm_symbol;
    let driver = format!(
        r#"
#include <stdio.h>
#include <string.h>
#include "flick_native.h"
extern flick_utf16_t *{sym}(flick_utf16_t *);
static int check(const char *in, const char *want) {{
    flick_utf16_t *arg = flick_utf16_from_ascii(in, (uint32_t)strlen(in));
    flick_utf16_t *res = {sym}(arg);
    flick_utf16_t *exp = flick_utf16_from_ascii(want, (uint32_t)strlen(want));
    bool ok = flick_utf16_eq(res, exp);
    flick_rc_release(&res->header);
    flick_rc_release(&exp->header);
    if (!ok) {{ fprintf(stderr, "mismatch for %s\n", in); return 1; }}
    return 0;
}}
int main(void) {{
    if (check("{{\"_tag\":\"Bolt\",\"_0\":3}}", "{{\"_tag\":\"Bolt\",\"_0\":3}}") != 0) return 1;
    if (check("{{\"_tag\":\"Panel\",\"_0\":2,\"_1\":4.5}}", "{{\"_tag\":\"Panel\",\"_0\":2,\"_1\":4.5}}") != 0) return 2;
    flick_rc_pool_drain();
    flick_alloc_stats_t st = flick_alloc_stats();
    if (st.live_allocations != 0u) {{
        fprintf(stderr, "leaked %llu allocs\n", (unsigned long long)st.live_allocations);
        return 3;
    }}
    return 0;
}}
"#
    );
    compile_and_run_http(&emitted, "adt-json", &driver);
}
