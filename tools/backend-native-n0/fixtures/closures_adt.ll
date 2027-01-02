; N0 (#489) closures + niche-packed Option + tagged ADT switch fixture.

%Shape = type { i8, i64 }

declare ptr @flick_n0_alloc_box(i32, i32)
declare void @flick_n0_release(ptr)
declare i64 @flick_n0_box_get(ptr, i32)
declare void @flick_n0_box_set(ptr, i32, i64)

; Closure body: captures `x` in env->fields[1], computes x * 3 + arg
define internal i32 @clos_body(ptr %env, i32 %arg) {
entry:
  %cap64 = call i64 @flick_n0_box_get(ptr %env, i32 1)
  %cap32 = trunc i64 %cap64 to i32
  %mul = mul i32 %cap32, 3
  %sum = add i32 %mul, %arg
  ret i32 %sum
}

; Niche-packed Option<ptr>: NULL = None, non-NULL = Some(box)
define internal i32 @unwrap_option_or(ptr %opt, i32 %fallback) {
entry:
  %is_none = icmp eq ptr %opt, null
  br i1 %is_none, label %none, label %some

none:
  ret i32 %fallback

some:
  %v64 = call i64 @flick_n0_box_get(ptr %opt, i32 0)
  %v32 = trunc i64 %v64 to i32
  ret i32 %v32
}

; Tagged ADT match over unboxed aggregate %Shape = { i8 tag, i64 payload }
define internal i32 @eval_shape(%Shape %s) {
entry:
  %tag = extractvalue %Shape %s, 0
  %pay = extractvalue %Shape %s, 1
  %p32 = trunc i64 %pay to i32
  switch i8 %tag, label %empty [
    i8 1, label %scalar
    i8 2, label %double
  ]

empty:
  ret i32 0

scalar:
  ret i32 %p32

double:
  %d = mul i32 %p32, 2
  ret i32 %d
}

define dso_local i32 @flick_closure_and_adt_test(i32 %x) {
entry:
  ; Build flat closure env: field 0 = fn ptr, field 1 = capture x
  %env = call ptr @flick_n0_alloc_box(i32 10, i32 2)
  %fn_i64 = ptrtoint ptr @clos_body to i64
  %x64 = sext i32 %x to i64
  call void @flick_n0_box_set(ptr %env, i32 0, i64 %fn_i64)
  call void @flick_n0_box_set(ptr %env, i32 1, i64 %x64)

  ; Indirect closure call: clos(5) => 10 * 3 + 5 = 35
  %loaded_fn = call i64 @flick_n0_box_get(ptr %env, i32 0)
  %fp = inttoptr i64 %loaded_fn to ptr
  %c_res = call i32 %fp(ptr %env, i32 5)
  call void @flick_n0_release(ptr %env)

  ; Niche-packed Some(box(35)) and None
  %val_box = call ptr @flick_n0_alloc_box(i32 11, i32 1)
  %c64 = sext i32 %c_res to i64
  call void @flick_n0_box_set(ptr %val_box, i32 0, i64 %c64)
  %from_some = call i32 @unwrap_option_or(ptr %val_box, i32 999)
  %from_none = call i32 @unwrap_option_or(ptr null, i32 7)
  call void @flick_n0_release(ptr %val_box)

  ; Build unboxed ADT Shape::Double(35) => 70, + 7 = 77
  %s0 = insertvalue %Shape undef, i8 2, 0
  %fs64 = sext i32 %from_some to i64
  %s1 = insertvalue %Shape %s0, i64 %fs64, 1
  %adt_val = call i32 @eval_shape(%Shape %s1)
  %out = add i32 %adt_val, %from_none
  ret i32 %out
}
