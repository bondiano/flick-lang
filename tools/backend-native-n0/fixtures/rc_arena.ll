; N0 (#489) Perceus RC, unique DropReuse, scoped LIFO arena, and zero-leak fixture.

declare ptr @flick_n0_alloc_box(i32, i32)
declare void @flick_n0_release(ptr)
declare ptr @flick_n0_drop_reuse(ptr, i32)
declare ptr @flick_n0_reuse_or_alloc(ptr, i32, i32)
declare i64 @flick_n0_box_get(ptr, i32)
declare void @flick_n0_box_set(ptr, i32, i64)
declare ptr @flick_n0_scope_enter(ptr)
declare ptr @flick_n0_arena_alloc(ptr, i32, i32)
declare void @flick_n0_scope_defer(ptr, ptr, ptr)
declare void @flick_n0_scope_close(ptr)
declare void @flick_n0_trace_finalizer(ptr)

define dso_local i64 @flick_rc_reuse_and_arena_test(i32 %iters) {
entry:
  %init_box = call ptr @flick_n0_alloc_box(i32 1, i32 1)
  call void @flick_n0_box_set(ptr %init_box, i32 0, i64 0)
  %scope = call ptr @flick_n0_scope_enter(ptr null)
  call void @flick_n0_scope_defer(ptr %scope, ptr @flick_n0_trace_finalizer, ptr inttoptr (i64 10 to ptr))
  call void @flick_n0_scope_defer(ptr %scope, ptr @flick_n0_trace_finalizer, ptr inttoptr (i64 20 to ptr))
  br label %loop

loop:
  %i = phi i32 [ 0, %entry ], [ %i_next, %body ]
  %box = phi ptr [ %init_box, %entry ], [ %box_next, %body ]
  %acc = phi i64 [ 0, %entry ], [ %acc_next, %body ]
  %cond = icmp slt i32 %i, %iters
  br i1 %cond, label %body, label %done

body:
  %cur = call i64 @flick_n0_box_get(ptr %box, i32 0)
  %tok = call ptr @flick_n0_drop_reuse(ptr %box, i32 1)
  %box_next = call ptr @flick_n0_reuse_or_alloc(ptr %tok, i32 1, i32 1)
  %cur_inc = add i64 %cur, 1
  call void @flick_n0_box_set(ptr %box_next, i32 0, i64 %cur_inc)

  %pair = call ptr @flick_n0_arena_alloc(ptr %scope, i32 2, i32 2)
  %i64 = sext i32 %i to i64
  call void @flick_n0_box_set(ptr %pair, i32 0, i64 %i64)
  call void @flick_n0_box_set(ptr %pair, i32 1, i64 500)
  %p0 = call i64 @flick_n0_box_get(ptr %pair, i32 0)
  %p1 = call i64 @flick_n0_box_get(ptr %pair, i32 1)
  %p_sum = add i64 %p0, %p1
  %acc_next = add i64 %acc, %p_sum
  %i_next = add i32 %i, 1
  br label %loop

done:
  %final_val = call i64 @flick_n0_box_get(ptr %box, i32 0)
  %total = add i64 %acc, %final_val
  call void @flick_n0_release(ptr %box)
  call void @flick_n0_scope_close(ptr %scope)
  ret i64 %total
}
