; N0 (#489) UTF-16 string fixture: BMP + surrogate pair (U+1F600 = 2 code units),
; concat, indexing, lexicographic compare, and RC cleanup.

@str_hi = private unnamed_addr constant [2 x i16] [i16 72, i16 105], align 2
@str_grin = private unnamed_addr constant [2 x i16] [i16 -10179, i16 -8704], align 2 ; 0xD83D, 0xDE00

declare ptr @flick_n0_str_from_u16(ptr, i32)
declare i32 @flick_n0_str_len(ptr)
declare zeroext i16 @flick_n0_str_unit_at(ptr, i32)
declare ptr @flick_n0_str_concat(ptr, ptr)
declare i32 @flick_n0_str_cmp(ptr, ptr)
declare void @flick_n0_release(ptr)

define dso_local i32 @flick_utf16_test() {
entry:
  %sa = call ptr @flick_n0_str_from_u16(ptr @str_hi, i32 2)
  %sb = call ptr @flick_n0_str_from_u16(ptr @str_grin, i32 2)
  %sc = call ptr @flick_n0_str_concat(ptr %sa, ptr %sb)

  %la = call i32 @flick_n0_str_len(ptr %sa)
  %lb = call i32 @flick_n0_str_len(ptr %sb)
  %lc = call i32 @flick_n0_str_len(ptr %sc)
  %u2 = call zeroext i16 @flick_n0_str_unit_at(ptr %sc, i32 2)
  %u3 = call zeroext i16 @flick_n0_str_unit_at(ptr %sc, i32 3)
  %cmp_ab = call i32 @flick_n0_str_cmp(ptr %sa, ptr %sb)
  %cmp_cc = call i32 @flick_n0_str_cmp(ptr %sc, ptr %sc)

  call void @flick_n0_release(ptr %sa)
  call void @flick_n0_release(ptr %sb)
  call void @flick_n0_release(ptr %sc)

  %ok1 = icmp eq i32 %la, 2
  %ok2 = icmp eq i32 %lb, 2
  %ok3 = icmp eq i32 %lc, 4
  %ok4 = icmp eq i16 %u2, -10179
  %ok5 = icmp eq i16 %u3, -8704
  %ok6 = icmp slt i32 %cmp_ab, 0
  %ok7 = icmp eq i32 %cmp_cc, 0

  %a1 = and i1 %ok1, %ok2
  %a2 = and i1 %a1, %ok3
  %a3 = and i1 %a2, %ok4
  %a4 = and i1 %a3, %ok5
  %a5 = and i1 %a4, %ok6
  %all = and i1 %a5, %ok7
  %res = zext i1 %all to i32
  ret i32 %res
}
