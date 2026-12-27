//! End-to-end tests for native lowering of `List`, `Bytes`, `Local.Array`,
//! and recursive local `fun`.

use std::path::Path;
use std::process::Command;
use std::{env, fs, process, slice};

use flick_ir::{
    Adapter, Arith, Arm, BinOp, Binding, Expr, ExprKind, Foreign, ForeignMode, HostExport, IrType,
    Item, ItemKind, LangItem, Lit, Namespace, Num, Pat, Stmt, StorageExpr, StorageOp, StorageOwner,
    TypeRef,
};

use super::emit;
use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_fixtures::{
    app, bin, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program, param, s,
    str_ty, value_item,
};

fn list_ty(elem: TypeRef) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "List".into(),
        name: "List".into(),
        args: vec![elem],
    })
}

fn bytes_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Bytes".into(),
        name: "Bytes".into(),
        args: Vec::new(),
    })
}

fn local_array_ty(elem: TypeRef) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Local.Array".into(),
        name: "Array".into(),
        args: vec![
            TypeRef::new(IrType::Named {
                module: "$native-region".into(),
                name: "r".into(),
                args: Vec::new(),
            }),
            elem,
        ],
    })
}

fn foreign_item(name: &str, fmod: &str, fname: &str, arity: usize, ty: TypeRef) -> Item {
    Item {
        kind: ItemKind::Foreign(Foreign {
            name: name.into(),
            source_name: None,
            mode: ForeignMode::Pure,
            binding: Binding::Module {
                from: fmod.into(),
                name: fname.into(),
            },
            stages: vec![false; arity],
            dicts: 0,
            arity,
            adapter: Adapter::default(),
            catch: None,
            type_params: Vec::new(),
            ty: Some(ty),
        }),
        span: s(),
    }
}

fn let_bind(name: &str, value: Expr, ty: TypeRef) -> Stmt {
    Stmt::Let {
        pat: Pat::Bind(name.into()),
        value,
        binder_types: vec![(name.into(), ty)],
    }
}

fn storage_call(op: StorageOp, operands: Vec<Expr>, ty: TypeRef) -> Expr {
    expr(
        ExprKind::Storage(Box::new(StorageExpr {
            op,
            operands,
            evidence: None,
        })),
        ty,
    )
}

fn add_i(a: Expr, b: Expr) -> Expr {
    bin(BinOp::Arith(Arith::Add, Num::Int), a, b, int_ty())
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end compile and execute test for List, Bytes, Local.Array, and recursive local fun"
)]
fn list_bytes_local_array_and_rec_fun_execute_with_zero_leaks() {
    let i = int_ty();
    let st = str_ty();
    let li = list_ty(i.clone());
    let bt = bytes_ty();
    let la = local_array_ty(i.clone());
    let list_to_int = fun_ty(slice::from_ref(&li), i.clone());
    let str_to_bytes = fun_ty(slice::from_ref(&st), bt.clone());
    let bytes_to_int = fun_ty(slice::from_ref(&bt), i.clone());
    let idx_bytes_to_int = fun_ty(&[i.clone(), bt.clone()], i.clone());
    let int_to_int = fun_ty(slice::from_ref(&i), i.clone());
    let loc_r = StorageOwner::Local("r".into());

    // 1. List concat + [hd, ...tl] match + rec local sum -> 1+2+3+4+5 = 15
    // 2. Bytes encode_utf8("ab") -> len=2, byte[0]=97, byte[1]=98 -> 197
    // 3. Local.Array make(3, 10), store(1, 25), load(0..2) -> 45
    // Total = 257 + n
    let sum_list_body = expr(
        ExprKind::Match(
            Box::new(local("cur", li.clone())),
            vec![
                Arm {
                    pat: Pat::List(vec![], None),
                    guard: None,
                    body: int_lit(0),
                    binder_types: Vec::new(),
                },
                Arm {
                    pat: Pat::List(
                        vec![Pat::Bind("hd".into())],
                        Some(Box::new(Pat::Bind("tl".into()))),
                    ),
                    guard: None,
                    body: add_i(
                        local("hd", i.clone()),
                        app(
                            local("sum_list", list_to_int.clone()),
                            local("tl", li.clone()),
                            i.clone(),
                        ),
                    ),
                    binder_types: vec![("hd".into(), i.clone()), ("tl".into(), li.clone())],
                },
            ],
        ),
        i.clone(),
    );

    let stmts = vec![
        let_bind(
            "xs",
            expr(
                ExprKind::Binary(
                    BinOp::ListConcat,
                    Box::new(expr(
                        ExprKind::List(vec![int_lit(1), int_lit(2)]),
                        li.clone(),
                    )),
                    Box::new(expr(
                        ExprKind::List(vec![int_lit(3), int_lit(4), int_lit(5)]),
                        li.clone(),
                    )),
                ),
                li.clone(),
            ),
            li.clone(),
        ),
        Stmt::Fun {
            name: "sum_list".into(),
            rec: true,
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: Some(list_to_int.clone()),
            value: expr(
                ExprKind::Lambda {
                    params: vec![param("cur", li.clone())],
                    body: Box::new(sum_list_body),
                },
                list_to_int.clone(),
            ),
        },
        let_bind(
            "s1",
            app(
                local("sum_list", list_to_int.clone()),
                local("xs", li),
                i.clone(),
            ),
            i.clone(),
        ),
        let_bind(
            "bs",
            app(
                global("Colls", "bytes_encode_utf8", str_to_bytes.clone()),
                expr(ExprKind::Lit(Lit::String("ab".into())), st),
                bt.clone(),
            ),
            bt.clone(),
        ),
        let_bind(
            "bl",
            app(
                global("Colls", "bytes_len", bytes_to_int.clone()),
                local("bs", bt.clone()),
                i.clone(),
            ),
            i.clone(),
        ),
        let_bind(
            "b0",
            app(
                app(
                    global("Colls", "bytes_at", idx_bytes_to_int.clone()),
                    int_lit(0),
                    bytes_to_int.clone(),
                ),
                local("bs", bt.clone()),
                i.clone(),
            ),
            i.clone(),
        ),
        let_bind(
            "b1",
            app(
                app(
                    global("Colls", "bytes_at", idx_bytes_to_int.clone()),
                    int_lit(1),
                    bytes_to_int.clone(),
                ),
                local("bs", bt),
                i.clone(),
            ),
            i.clone(),
        ),
        let_bind(
            "arr",
            storage_call(
                StorageOp::ArrayMake {
                    owner: loc_r.clone(),
                },
                vec![int_lit(3), int_lit(10)],
                la.clone(),
            ),
            la.clone(),
        ),
        Stmt::Expr(storage_call(
            StorageOp::ArrayStore {
                owner: loc_r.clone(),
            },
            vec![local("arr", la.clone()), int_lit(1), int_lit(25)],
            i.clone(),
        )),
        let_bind(
            "a0",
            storage_call(
                StorageOp::ArrayLoad {
                    owner: loc_r.clone(),
                },
                vec![local("arr", la.clone()), int_lit(0)],
                i.clone(),
            ),
            i.clone(),
        ),
        let_bind(
            "a1",
            storage_call(
                StorageOp::ArrayLoad {
                    owner: loc_r.clone(),
                },
                vec![local("arr", la.clone()), int_lit(1)],
                i.clone(),
            ),
            i.clone(),
        ),
        let_bind(
            "a2",
            storage_call(
                StorageOp::ArrayLoad { owner: loc_r },
                vec![local("arr", la), int_lit(2)],
                i.clone(),
            ),
            i.clone(),
        ),
    ];

    let total = add_i(
        add_i(
            add_i(
                local("s1", i.clone()),
                add_i(
                    local("bl", i.clone()),
                    add_i(local("b0", i.clone()), local("b1", i.clone())),
                ),
            ),
            add_i(
                local("a0", i.clone()),
                add_i(local("a1", i.clone()), local("a2", i.clone())),
            ),
        ),
        local("n", i.clone()),
    );

    let m = make_module(
        "Colls",
        vec![
            foreign_item(
                "bytes_encode_utf8",
                "flick:rt",
                "bytesEncodeUtf8",
                1,
                str_to_bytes,
            ),
            foreign_item("bytes_len", "flick:rt", "bytesLength", 1, bytes_to_int),
            foreign_item("bytes_at", "flick:rt", "bytesAt", 2, idx_bytes_to_int),
            foreign_item("list_len", "flick:rt", "listLength", 1, list_to_int),
            value_item(
                "test_all",
                int_to_int.clone(),
                expr(
                    ExprKind::Lambda {
                        params: vec![param("n", i.clone())],
                        body: Box::new(expr(ExprKind::Block(stmts, Box::new(total)), i)),
                    },
                    int_to_int,
                ),
            ),
        ],
        Vec::new(),
        vec![HostExport {
            name: "test_all".into(),
            export_name: "test_all".into(),
            span: s(),
        }],
    );
    let mut program = make_program(vec![m]);
    program.lang.push(LangItem {
        lang: "bytes".into(),
        module: "Bytes".into(),
        namespace: Namespace::Type,
        name: "Bytes".into(),
        package: None,
    });

    let emitted = emit(
        &program,
        &[("Colls".into(), "test_all".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        false,
    )
    .expect("emit collections module");
    assert!(emitted.runtime_usage.has_array());
    assert!(emitted.runtime_usage.has_bytes());

    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }

    let tmp = env::temp_dir().join(format!("flick-native-colls-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    for (rel, body) in emitted.runtime_usage.selected_files() {
        let p = tmp.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(p, body).expect("write rt");
    }
    let ll = tmp.join("colls.ll");
    let bc = tmp.join("colls.bc");
    let obj = tmp.join("colls.o");
    let driver = tmp.join("driver.c");
    let exe = tmp.join("colls.bin");
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");
    fs::write(
        &driver,
        "#include <stdint.h>\n\
         #include \"flick_native.h\"\n\
         extern int32_t test_all(int32_t);\n\
         int main(void) {\n\
           flick_alloc_stats_reset();\n\
           int32_t r = test_all(10);\n\
           flick_alloc_stats_t st = flick_alloc_stats();\n\
           if (r != 267) return 1;\n\
           if (st.live_allocations != 0) return 2;\n\
           return 0;\n\
         }\n",
    )
    .expect("write driver");

    assert!(
        Command::new("opt")
            .args([
                "-passes=verify,default<O2>",
                ll.to_str().expect("p"),
                "-o",
                bc.to_str().expect("p"),
            ])
            .status()
            .expect("opt")
            .success(),
        "LLVM IR verify failed:\n{}",
        emitted.llvm_ir
    );
    assert!(
        Command::new("llc")
            .args([
                "-mtriple=x86_64-unknown-linux-gnu",
                "-relocation-model=pic",
                "-filetype=obj",
                "-O2",
                bc.to_str().expect("p"),
                "-o",
                obj.to_str().expect("p"),
            ])
            .status()
            .expect("llc")
            .success()
    );
    let mut clang = Command::new("clang");
    clang.env("NIX_HARDENING_ENABLE", "").args([
        "-std=c99",
        "-O2",
        &format!("-I{}", tmp.join("runtime/include").display()),
        obj.to_str().expect("p"),
    ]);
    for (rel, _) in emitted.runtime_usage.selected_files() {
        if Path::new(rel)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("c"))
        {
            clang.arg(tmp.join(rel));
        }
    }
    clang.args([driver.to_str().expect("p"), "-o", exe.to_str().expect("p")]);
    assert!(clang.status().expect("clang").success());
    let run = Command::new(&exe).status().expect("run");
    assert!(
        run.success(),
        "collections binary exited with {:?}",
        run.code()
    );
    let _ = fs::remove_dir_all(&tmp);
}
