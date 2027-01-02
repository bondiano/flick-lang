; N0 (#489) handlers & C-ABI foreign fixture:
; 1. #2530 Probe.score closed tail-resume scalar loop: score(1048576, 12345) == 15158
; 2. One-shot continuation frame with duplicate-resume rejection
; 3. C-ABI foreign call with retained callback and post-revoke refusal

declare i32 @flick_safe_srem_i32(i32, i32)
declare ptr @flick_n0_alloc_box(i32, i32)
declare void @flick_n0_release(ptr)
declare i64 @flick_n0_box_get(ptr, i32)
declare void @flick_n0_box_set(ptr, i32, i64)
declare ptr @flick_n0_cont_make(ptr, ptr)
declare i32 @flick_n0_cont_resume(ptr, i32, ptr)
declare void @flick_n0_cont_drop(ptr)
declare ptr @flick_n0_callback_make(ptr, ptr, ptr)
declare i32 @flick_n0_callback_call(ptr, i32, ptr)
declare void @flick_n0_callback_revoke(ptr)
declare void @flick_n0_callback_release(ptr)
declare i32 @flick_n0_foreign_c_add_and_invoke(i32, ptr)

define dso_local i32 @flick_score_direct(i32 %n, i32 %seed) {
entry:
  br label %loop

loop:
  %i = phi i32 [ 0, %entry ], [ %i_next, %body ]
  %x = phi i32 [ %seed, %entry ], [ %x_next, %body ]
  %cond = icmp slt i32 %i, %n
  br i1 %cond, label %body, label %done

body:
  %m = mul i32 %x, 173
  %a = add i32 %m, 13849
  %t = call i32 @flick_safe_srem_i32(i32 %a, i32 65521)
  %lt = icmp slt i32 %t, 16384
  %plus = add i32 %t, 23
  %minus = sub i32 %t, 7
  %x_next = select i1 %lt, i32 %plus, i32 %minus
  %i_next = add i32 %i, 1
  br label %loop

done:
  ret i32 %x
}

define internal i32 @oneshot_resume_body(i32 %val, ptr %env) {
entry:
  %r = add i32 %val, 10
  ret i32 %r
}

define internal i32 @ffi_callback_body(i32 %arg, ptr %env_box) {
entry:
  %c64 = call i64 @flick_n0_box_get(ptr %env_box, i32 0)
  %c32 = trunc i64 %c64 to i32
  %sum = add i32 %arg, %c32
  ret i32 %sum
}

define dso_local i32 @flick_handler_oneshot_and_ffi_test(i32 %x) {
entry:
  %r1 = alloca i32, align 4
  %r2 = alloca i32, align 4
  %r3 = alloca i32, align 4

  ; One-shot continuation: first resume succeeds (20+10=30), second is refused
  %k = call ptr @flick_n0_cont_make(ptr @oneshot_resume_body, ptr null)
  %ok1 = call i32 @flick_n0_cont_resume(ptr %k, i32 20, ptr %r1)
  %ok2 = call i32 @flick_n0_cont_resume(ptr %k, i32 99, ptr %r2)
  call void @flick_n0_cont_drop(ptr %k)

  ; Foreign C call with retained callback owning env_box(23)
  %env_box = call ptr @flick_n0_alloc_box(i32 20, i32 1)
  call void @flick_n0_box_set(ptr %env_box, i32 0, i64 23)
  %cb = call ptr @flick_n0_callback_make(ptr @ffi_callback_body, ptr %env_box, ptr @flick_n0_release)
  %foreign_out = call i32 @flick_n0_foreign_c_add_and_invoke(i32 %x, ptr %cb)

  ; Revoke and confirm late call is refused safely
  call void @flick_n0_callback_revoke(ptr %cb)
  %ok3 = call i32 @flick_n0_callback_call(ptr %cb, i32 1, ptr %r3)
  call void @flick_n0_callback_release(ptr %cb)

  %v1 = load i32, ptr %r1, align 4
  %first_ok = icmp eq i32 %ok1, 1
  %dup_refused = icmp eq i32 %ok2, 0
  %late_refused = icmp eq i32 %ok3, 0
  %p1 = and i1 %first_ok, %dup_refused
  %guards_ok = and i1 %p1, %late_refused
  br i1 %guards_ok, label %good, label %bad

good:
  %sum = add i32 %v1, %foreign_out
  ret i32 %sum

bad:
  ret i32 -1
}
