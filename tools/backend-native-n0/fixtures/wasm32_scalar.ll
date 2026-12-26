; N0 (#489/#2533) freestanding wasm32-unknown-unknown fixture:
; Zero imports; exercises numeric policy edges + #2530 score(1048576, 12345)=15158
; + 1,000,000 direct & mutual tail steps via explicit loop/trampoline lowering.

target triple = "wasm32-unknown-unknown"

define i32 @wrap_add_i32(i32 %a, i32 %b) {
entry:
  %r = add i32 %a, %b
  ret i32 %r
}

define i32 @safe_sdiv_i32(i32 %a, i32 %b) {
entry:
  %is_zero = icmp eq i32 %b, 0
  br i1 %is_zero, label %ret_zero, label %check_min

ret_zero:
  ret i32 0

check_min:
  %is_min = icmp eq i32 %a, -2147483648
  %is_neg1 = icmp eq i32 %b, -1
  %is_ovf = and i1 %is_min, %is_neg1
  br i1 %is_ovf, label %ret_min, label %do_div

ret_min:
  ret i32 -2147483648

do_div:
  %q = sdiv i32 %a, %b
  ret i32 %q
}

define i32 @safe_srem_i32(i32 %a, i32 %b) {
entry:
  %is_zero = icmp eq i32 %b, 0
  br i1 %is_zero, label %ret_zero, label %check_min

ret_zero:
  ret i32 0

check_min:
  %is_min = icmp eq i32 %a, -2147483648
  %is_neg1 = icmp eq i32 %b, -1
  %is_ovf = and i1 %is_min, %is_neg1
  br i1 %is_ovf, label %ret_zero, label %do_rem

do_rem:
  %r = srem i32 %a, %b
  ret i32 %r
}

define i32 @score_direct(i32 %n, i32 %seed) {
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
  %t = call i32 @safe_srem_i32(i32 %a, i32 65521)
  %lt = icmp slt i32 %t, 16384
  %plus = add i32 %t, 23
  %minus = sub i32 %t, 7
  %x_next = select i1 %lt, i32 %plus, i32 %minus
  %i_next = add i32 %i, 1
  br label %loop

done:
  ret i32 %x
}

; Direct tail recursion lowered to a bounded-stack loop (wasm32 MVP compatible)
define i32 @tail_direct_sum(i32 %n) {
entry:
  br label %loop

loop:
  %cur = phi i32 [ %n, %entry ], [ %cur_next, %step ]
  %acc = phi i32 [ 0, %entry ], [ %acc_next, %step ]
  %done = icmp sle i32 %cur, 0
  br i1 %done, label %exit, label %step

step:
  %cur_next = sub i32 %cur, 1
  %acc_next = add i32 %acc, 1
  br label %loop

exit:
  ret i32 %acc
}

; Mutual tail recursion lowered to an explicit state-machine trampoline (state 0=even, 1=odd)
define i32 @tail_mutual_is_even(i32 %n) {
entry:
  br label %dispatch

dispatch:
  %state = phi i32 [ 0, %entry ], [ %next_state, %step_even ], [ %next_state_odd, %step_odd ]
  %cur = phi i32 [ %n, %entry ], [ %cur_e, %step_even ], [ %cur_o, %step_odd ]
  %is_even_state = icmp eq i32 %state, 0
  br i1 %is_even_state, label %in_even, label %in_odd

in_even:
  %zero_e = icmp sle i32 %cur, 0
  br i1 %zero_e, label %ret_one, label %step_even

step_even:
  %cur_e = sub i32 %cur, 1
  %next_state = add i32 0, 1
  br label %dispatch

in_odd:
  %zero_o = icmp sle i32 %cur, 0
  br i1 %zero_o, label %ret_zero, label %step_odd

step_odd:
  %cur_o = sub i32 %cur, 1
  %next_state_odd = add i32 0, 0
  br label %dispatch

ret_one:
  ret i32 1

ret_zero:
  ret i32 0
}
