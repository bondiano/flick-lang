; N0 (#489) native tail-call fixture: 1,000,000 direct and mutually recursive
; tail calls using LLVM `tailcc` + `musttail` on x86_64-unknown-linux-gnu.
; Verified at both -O0 and -O2 inside a constrained 512 KiB pthread stack.

define internal tailcc i32 @direct_loop(i32 %n, i32 %acc) {
entry:
  %done = icmp sle i32 %n, 0
  br i1 %done, label %base, label %step

base:
  ret i32 %acc

step:
  %n1 = sub i32 %n, 1
  %a1 = add i32 %acc, 1
  %r = musttail call tailcc i32 @direct_loop(i32 %n1, i32 %a1)
  ret i32 %r
}

define dso_local i32 @flick_tail_direct_sum(i32 %n) {
entry:
  %r = call tailcc i32 @direct_loop(i32 %n, i32 0)
  ret i32 %r
}

define internal tailcc i32 @mutual_even(i32 %n) {
entry:
  %done = icmp sle i32 %n, 0
  br i1 %done, label %base, label %step

base:
  ret i32 1

step:
  %n1 = sub i32 %n, 1
  %r = musttail call tailcc i32 @mutual_odd(i32 %n1)
  ret i32 %r
}

define internal tailcc i32 @mutual_odd(i32 %n) {
entry:
  %done = icmp sle i32 %n, 0
  br i1 %done, label %base, label %step

base:
  ret i32 0

step:
  %n1 = sub i32 %n, 1
  %r = musttail call tailcc i32 @mutual_even(i32 %n1)
  ret i32 %r
}

define dso_local i32 @flick_tail_mutual_is_even(i32 %n) {
entry:
  %r = call tailcc i32 @mutual_even(i32 %n)
  ret i32 %r
}
