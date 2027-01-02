; N0 (#489) numeric policy fixture: wrapping fixed-width arithmetic, safe div/rem
; (zero divisor -> 0, INT_MIN / -1 -> INT_MIN, INT_MIN % -1 -> 0), checked overflow,
; and unsafe zero-divisor defect hook. No invalid nsw/nuw/exact flags.

declare void @flick_n0_record_defect()
declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32)

define dso_local i32 @flick_wrap_add_i32(i32 %a, i32 %b) {
entry:
  %r = add i32 %a, %b
  ret i32 %r
}

define dso_local i32 @flick_safe_sdiv_i32(i32 %a, i32 %b) {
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

define dso_local i32 @flick_safe_srem_i32(i32 %a, i32 %b) {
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

define dso_local signext i8 @flick_wrap_add_i8(i8 signext %a, i8 signext %b) {
entry:
  %r = add i8 %a, %b
  ret i8 %r
}

define dso_local zeroext i8 @flick_wrap_sub_u8(i8 zeroext %a, i8 zeroext %b) {
entry:
  %r = sub i8 %a, %b
  ret i8 %r
}

define dso_local i64 @flick_safe_sdiv_i64(i64 %a, i64 %b) {
entry:
  %is_zero = icmp eq i64 %b, 0
  br i1 %is_zero, label %ret_zero, label %check_min

ret_zero:
  ret i64 0

check_min:
  %is_min = icmp eq i64 %a, -9223372036854775808
  %is_neg1 = icmp eq i64 %b, -1
  %is_ovf = and i1 %is_min, %is_neg1
  br i1 %is_ovf, label %ret_min, label %do_div

ret_min:
  ret i64 -9223372036854775808

do_div:
  %q = sdiv i64 %a, %b
  ret i64 %q
}

define dso_local i32 @flick_checked_add_i32(i32 %a, i32 %b, ptr %out) {
entry:
  %res = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %a, i32 %b)
  %val = extractvalue { i32, i1 } %res, 0
  %ovf = extractvalue { i32, i1 } %res, 1
  br i1 %ovf, label %overflow, label %ok

overflow:
  ret i32 0

ok:
  store i32 %val, ptr %out, align 4
  ret i32 1
}

define dso_local i32 @flick_unsafe_sdiv_i32(i32 %a, i32 %b) {
entry:
  %is_zero = icmp eq i32 %b, 0
  br i1 %is_zero, label %defect, label %check_min

defect:
  call void @flick_n0_record_defect()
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
