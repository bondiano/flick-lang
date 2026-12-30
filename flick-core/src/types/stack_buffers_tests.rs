//! Positive and negative compiler & IR tests for guaranteed host stack buffers
//! (`Buffer.Stack`, `FLICK-T150`) and bounded VM frame buffers (`Buffer.Frame`, `#2038`).

use crate::diagnostics::{Code, Diagnostic, Severity, codes};
use crate::ir::builtins::builtin_modules;
use crate::ir::lang_items;
use crate::ir::tests::lower_text;
use crate::source::SourceMap;
use flick_ir::{
    Expr, ExprKind, HOST_STACK_CAPABILITY, MemoryPlace, MemoryProperty, Program, StorageOp,
};

fn check_src(src: &str) -> (Vec<Diagnostic>, Option<Program>) {
    match lower_text("StackTest", src) {
        Ok(module) => {
            let mut modules = vec![module];
            modules.extend(builtin_modules().iter().cloned());
            let program = Program {
                ir_version: flick_ir::VERSION.to_owned(),
                compiler: "test".to_owned(),
                files: vec!["StackTest.fl".to_owned()],
                modules,
                lang: lang_items(),
            };
            (Vec::new(), Some(program))
        }
        Err(diags) => (diags, None),
    }
}

fn error_codes(diags: &[Diagnostic]) -> Vec<Code> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect()
}

#[test]
fn valid_host_stack_buffer_emits_verified_ir_and_capability() {
    let src = r"module StackTest exposing (main, exact_fit, nested_ok, with_ordinary)

import Arena
import Buffer exposing (Size)
import Buffer.Frame as Frame
import Buffer.Stack as Stack

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

// 4 * 4 = 16 -> aligned 32 payload + 16 align pad (32 - 16) + 16 desc + 4096 headroom = 4160 exact fit!
exact_fit : Unit -> Int
let exact_fit () =
  Stack.with_budget 4160 { element = Arena.i32; align = 32; capacity = four } 7 (fun buf ->
    let _ = Stack.set buf 0 40
    match (Stack.get buf 0, Stack.get buf 1) with
    | (Some a, Some b) -> a + b
    | _ -> 0
  )

inner_buf : Unit -> Int
let inner_buf () =
  Stack.with_buffer { element = Arena.i32; align = 16; capacity = four } 1 (fun buf ->
    Option.with_default 0 (Stack.get buf 0)
  )

nested_ok : Unit -> Int
let nested_ok () =
  Stack.with_buffer { element = Arena.i32; align = 16; capacity = four } 2 (fun buf ->
    Option.with_default 0 (Stack.get buf 0) + inner_buf ()
  )

with_ordinary : Unit -> Int
let with_ordinary () =
  let ord = Buffer.from_list four [1, 2, 3, 4]
  let frm = Frame.with_frame 4200 { element = Arena.i32; align = 16; capacity = four } 5 (fun fb ->
    Option.with_default 0 (Frame.get fb 0)
  )
  let stk = exact_fit ()
  match (ord, frm) with
  | (Some b, Ok f) -> Option.with_default 0 (Buffer.at 0 b) + f + stk
  | _ -> stk

main : Unit -> Int
let main () = with_ordinary () + nested_ok ()
";
    let (diags, program) = check_src(src);
    assert_eq!(error_codes(&diags), Vec::<Code>::new(), "{diags:?}");
    let program = program.expect("lowered program");
    let reqs = program.storage_requirements();
    assert!(
        reqs.contains(HOST_STACK_CAPABILITY),
        "expected {HOST_STACK_CAPABILITY} in {reqs:?}"
    );
    // Verify the lowered `exact_fit` body contains `StackBufferMake` with `HostStack` + `Alignment(32)` + `NoAlloc`.
    let m = &program.modules[0];
    let mut found_make = false;
    for item in &m.items {
        item.each_body(&mut |body| {
            fn walk(e: &Expr, found: &mut bool) {
                if let ExprKind::Storage(s) = &e.kind
                    && let StorageOp::StackBufferMake {
                        elem_width: 4,
                        align: 32,
                        count: 4,
                        ..
                    } = s.op
                {
                    let ev = s.evidence.as_ref().expect("memory evidence on stack make");
                    assert!(ev.validate(&s.op).is_ok());
                    assert!(
                        ev.required
                            .contains(&MemoryProperty::Location(MemoryPlace::HostStack))
                    );
                    assert!(ev.required.contains(&MemoryProperty::Alignment(32)));
                    assert!(ev.required.contains(&MemoryProperty::NoAlloc));
                    *found = true;
                }
                e.each_child(&mut |c| walk(c, found));
            }
            walk(body, &mut found_make);
        });
    }
    assert!(found_make, "expected lowered StackBufferMake in IR");
}

#[test]
fn rejects_budget_overflow_by_one_byte_and_nested_sum_overflow() {
    // 4160 is exact fit; 4159 overflows by 1 byte.
    let overflow_one = r"module StackTest exposing (bad)
import Arena
import Buffer exposing (Size)
import Buffer.Stack as Stack

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

bad : Unit -> Int
let bad () =
  Stack.with_budget 4159 { element = Arena.i32; align = 32; capacity = four } 0 (fun buf ->
    Stack.length buf
  )
";
    let (diags, _) = check_src(overflow_one);
    assert!(
        error_codes(&diags).contains(&codes::T150),
        "expected T150 on 1-byte overflow, got {diags:?}"
    );

    // Nested sum overflow: outer + inner + 4096 headroom > 4200 explicit budget.
    let nested_overflow = r"module StackTest exposing (outer)
import Arena
import Buffer exposing (Size)
import Buffer.Stack as Stack

sixteen : Size 16
let sixteen = Buffer.double (Buffer.double (Buffer.double (Buffer.double Buffer.one)))

inner : Unit -> Int
let inner () =
  Stack.with_buffer { element = Arena.i64; align = 16; capacity = sixteen } 0 (fun b -> Stack.length b)

outer : Unit -> Int
let outer () =
  Stack.with_budget 4300 { element = Arena.i64; align = 16; capacity = sixteen } 0 (fun b ->
    Stack.length b + inner ()
  )
";
    let (diags2, _) = check_src(nested_overflow);
    assert!(
        error_codes(&diags2).contains(&codes::T150),
        "expected T150 on nested stack sum overflow, got {diags2:?}"
    );
}

#[test]
fn rejects_dynamic_size_recursion_escapes_and_suspension() {
    let cases = [
        (
            "dynamic with_size",
            r"module StackTest exposing (f)
import Arena
import Buffer
import Buffer.Stack as Stack

f : Int -> Option Int
let f n =
  Buffer.with_size n (fun cap ->
    Stack.with_buffer { element = Arena.i32; align = 16; capacity = cap } 0 (fun b -> Stack.length b)
  )
",
        ),
        (
            "recursion cycle",
            r"module StackTest exposing (rec_stack)
import Arena
import Buffer exposing (Size)
import Buffer.Stack as Stack

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

rec_stack : Int -> Int
let rec_stack n =
  if n <= 0 then
    0
  else
    Stack.with_buffer { element = Arena.i32; align = 16; capacity = four } 1 (fun b ->
      Stack.length b + rec_stack (n - 1)
    )
",
        ),
        (
            "closure capture",
            r"module StackTest exposing (cap_escape)
import Arena
import Buffer exposing (Size)
import Buffer.Stack as Stack

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

cap_escape : Unit -> Int
let cap_escape () =
  Stack.with_buffer { element = Arena.i32; align = 16; capacity = four } 1 (fun b ->
    let thunk = fun () -> Option.with_default 0 (Stack.get b 0)
    thunk ()
  )
",
        ),
        (
            "non-power-of-two alignment",
            r"module StackTest exposing (bad_align)
import Arena
import Buffer exposing (Size)
import Buffer.Stack as Stack

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

bad_align : Unit -> Int
let bad_align () =
  Stack.with_buffer { element = Arena.i32; align = 6; capacity = four } 0 (fun b -> Stack.length b)
",
        ),
        (
            "task suspension crossing",
            r"module StackTest exposing (susp)
import Arena
import Buffer exposing (Size)
import Buffer.Stack as Stack

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

susp : Unit -> Int
let susp () =
  Stack.with_buffer { element = Arena.i32; align = 16; capacity = four } 0 (fun b ->
    let _ = task { 1 }
    Stack.length b
  )
",
        ),
    ];

    for (label, src) in cases {
        let (diags, _) = check_src(src);
        assert!(
            error_codes(&diags).contains(&codes::T150),
            "{label}: expected FLICK-T150, got {diags:?}"
        );
    }
}

#[test]
fn vm_frame_buffer_cannot_satisfy_host_stack_type() {
    let src = r"module StackTest exposing (mismatch)
import Arena
import Buffer exposing (Size)
import Buffer.Frame as Frame
import Buffer.Stack as Stack

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

need_stack : Stack.StackBuffer s 4 Int ->{mut s} Int
let need_stack b = Stack.length b

mismatch : Unit -> Result Arena.Failure Int
let mismatch () =
  Frame.with_frame 4200 { element = Arena.i32; align = 16; capacity = four } 0 (fun fb ->
    need_stack fb
  )
";
    let (diags, _) = check_src(src);
    assert!(
        error_codes(&diags).contains(&codes::T003),
        "expected FLICK-T003 separating VmFrame from HostStack, got {diags:?}"
    );
}

#[test]
fn long_operator_chains_check_with_and_without_a_stack_buffer() {
    let chain = " + 1".repeat(2500);
    let src = format!(
        r"module StackTest exposing (plain, buffered)

import Arena
import Buffer exposing (Size)
import Buffer.Stack as Stack

plain : Int
let plain = 1{chain}

buffered : Unit -> Int
let buffered () =
  Stack.with_buffer {{ element = Arena.i32; align = 16; capacity = Buffer.one }} 1 (fun buf ->
    Option.with_default 0 (Stack.get buf 0){chain}
  )
"
    );
    let mut sources = SourceMap::default();
    let file = sources.add("StackTest.fl", src.as_str());
    assert_eq!(
        error_codes(&crate::check(&sources, file)),
        Vec::<Code>::new()
    );
}
