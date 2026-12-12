package flickrt

import (
	"slices"
	"strings"
)

// Typed Go slice helpers (`[]T`) for `List T` of concrete element types.
// Every slice returned by a pure constructor or slicer caps its capacity or
// owns fresh backing storage so `[x, ...rest]` and slice-view tails share
// storage safely without aliasing later appends.

func BoxListInt(xs []int32) Value {
	out := make([]Value, len(xs))
	for i, x := range xs {
		out[i] = x
	}
	return out
}

func AsListInt(v Value) []int32 {
	in := List(v)
	out := make([]int32, len(in))
	for i, x := range in {
		out[i] = x.(int32)
	}
	return out
}

func FieldListInt(v Value) []int32 {
	if v == nil {
		return nil
	}
	return AsListInt(v)
}

func BoxListFloat(xs []float64) Value {
	out := make([]Value, len(xs))
	for i, x := range xs {
		out[i] = x
	}
	return out
}

func AsListFloat(v Value) []float64 {
	in := List(v)
	out := make([]float64, len(in))
	for i, x := range in {
		out[i] = x.(float64)
	}
	return out
}

func FieldListFloat(v Value) []float64 {
	if v == nil {
		return nil
	}
	return AsListFloat(v)
}

func BoxListBool(xs []bool) Value {
	out := make([]Value, len(xs))
	for i, x := range xs {
		out[i] = x
	}
	return out
}

func AsListBool(v Value) []bool {
	in := List(v)
	out := make([]bool, len(in))
	for i, x := range in {
		out[i] = x.(bool)
	}
	return out
}

func FieldListBool(v Value) []bool {
	if v == nil {
		return nil
	}
	return AsListBool(v)
}

func BoxListString(xs []string) Value {
	out := make([]Value, len(xs))
	for i, x := range xs {
		out[i] = x
	}
	return out
}

func AsListString(v Value) []string {
	in := List(v)
	out := make([]string, len(in))
	for i, x := range in {
		out[i] = x.(string)
	}
	return out
}

func FieldListString(v Value) []string {
	if v == nil {
		return nil
	}
	return AsListString(v)
}

func BoxListOrdering(xs []int8) Value {
	out := make([]Value, len(xs))
	for i, x := range xs {
		out[i] = BoxOrdering(x)
	}
	return out
}

func AsListOrdering(v Value) []int8 {
	in := List(v)
	out := make([]int8, len(in))
	for i, x := range in {
		out[i] = AsOrdering(x)
	}
	return out
}

func FieldListOrdering(v Value) []int8 {
	if v == nil {
		return nil
	}
	return AsListOrdering(v)
}

// BoxListDirect boxes a slice whose element Go type `T` is already a canonical
// `flickrt.Value` representation (fixed-width scalars, `UnitType`, or closed
// `RecordView` structs).
func BoxListDirect[T any](xs []T) Value {
	out := make([]Value, len(xs))
	for i, x := range xs {
		out[i] = x
	}
	return out
}

func AsListCast[T any](v Value) []T {
	in := List(v)
	out := make([]T, len(in))
	for i, x := range in {
		out[i] = x.(T)
	}
	return out
}

func FieldListCast[T any](v Value) []T {
	if v == nil {
		return nil
	}
	return AsListCast[T](v)
}

// ListToGo copies a Flick List into a fresh Go slice []T, converting each element.
func ListToGo[T any](v Value, elem func(Value) T) []T {
	xs := List(v)
	out := make([]T, len(xs))
	for i, item := range xs {
		out[i] = elem(item)
	}
	return out
}

// ListFromGo copies a Go slice []T into a fresh Flick List, converting each element.
func ListFromGo[T any](xs []T, elem func(T) Value) Value {
	out := make([]Value, len(xs))
	for i, item := range xs {
		out[i] = elem(item)
	}
	return out
}

// FieldListToGo unboxes `v` into `[]T`, returning `nil` when `v == nil` so
// zero-value probing on closed aggregate adapters stays panic-free.
func FieldListToGo[T any](v Value, elem func(Value) T) []T {
	if v == nil {
		return nil
	}
	return ListToGo(v, elem)
}

func ListCopyGo[T any](xs []T) []T {
	out := make([]T, len(xs))
	copy(out, xs)
	return out
}

func ListMapGo[A, B any](xs []A, conv func(A) B) []B {
	out := make([]B, len(xs))
	for i, item := range xs {
		out[i] = conv(item)
	}
	return out
}

func OptMapToPtr[A, B any](o Opt[A], conv func(A) B) *B {
	if !o.Ok {
		return nil
	}
	v := conv(o.Val)
	return &v
}

func PtrToOptMap[A, B any](p *A, conv func(A) B) Opt[B] {
	if p == nil {
		return Opt[B]{}
	}
	return Opt[B]{Val: conv(*p), Ok: true}
}

func EqListComparable[T comparable](a, b []T) bool {
	return slices.Equal(a, b)
}

func EqList[T any](a, b []T, eq func(T, T) bool) bool {
	return slices.EqualFunc(a, b, eq)
}

func EqualWithList[T any](a, b []T, strictZero bool, eq func(T, T, bool) bool) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !eq(a[i], b[i], strictZero) {
			return false
		}
	}
	return true
}

func CmpList[T any](a, b []T, cmp func(T, T) int8) int8 {
	n := min(len(a), len(b))
	for i := range n {
		if c := cmp(a[i], b[i]); c != 0 {
			return c
		}
	}
	switch {
	case len(a) < len(b):
		return -1
	case len(a) > len(b):
		return 1
	default:
		return 0
	}
}

func HashList[T any](xs []T, h func(T) int32) int32 {
	acc := int32(7)
	for _, x := range xs {
		acc = acc*31 + h(x)
	}
	return acc
}

func ShowList[T any](xs []T, show func(T) string) string {
	if len(xs) == 0 {
		return "[]"
	}
	var b strings.Builder
	b.WriteByte('[')
	for i, x := range xs {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(show(x))
	}
	b.WriteByte(']')
	return b.String()
}

func ListConsSlice[T any](x T, xs []T) []T {
	out := make([]T, 1+len(xs))
	out[0] = x
	copy(out[1:], xs)
	return out
}

func ListAppendSlice[T any](x T, xs []T) []T {
	out := make([]T, len(xs)+1)
	copy(out, xs)
	out[len(xs)] = x
	return out
}

func ListConcatSlice[T any](a, b []T) []T {
	if len(a) == 0 && len(b) == 0 {
		return []T{}
	}
	out := make([]T, len(a)+len(b))
	copy(out, a)
	copy(out[len(a):], b)
	return out
}

func ListConcatAllSlice[T any](xss [][]T) []T {
	total := 0
	for _, xs := range xss {
		total += len(xs)
	}
	out := make([]T, 0, total)
	for _, xs := range xss {
		out = append(out, xs...)
	}
	return out
}

func ListRangeSlice(a, b int32) []int32 {
	if a >= b {
		return []int32{}
	}
	n := int(int64(b) - int64(a))
	out := make([]int32, n)
	for i := range n {
		out[i] = int32(int64(a) + int64(i))
	}
	return out
}

func ListSingletonSlice[T any](x T) []T {
	return []T{x}
}

func ListRepeatSlice[T any](n int32, x T) []T {
	if n <= 0 {
		return []T{}
	}
	out := make([]T, int(n))
	for i := range out {
		out[i] = x
	}
	return out
}

func ListInitializeSlice[T any](fb *Fiber, n int32, f func(*Fiber, int32) T) []T {
	if n <= 0 {
		return []T{}
	}
	out := make([]T, int(n))
	for i := range out {
		out[i] = f(fb, int32(i))
	}
	return out
}

func ListMapSlice[A, B any](fb *Fiber, xs []A, f func(*Fiber, A) B) []B {
	out := make([]B, len(xs))
	for i, x := range xs {
		out[i] = f(fb, x)
	}
	return out
}

func ListMapIndexedSlice[A, B any](fb *Fiber, xs []A, f func(*Fiber, int32, A) B) []B {
	out := make([]B, len(xs))
	for i, x := range xs {
		out[i] = f(fb, int32(i), x)
	}
	return out
}

func ListFilterSlice[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool) []T {
	out := []T{}
	for _, x := range xs {
		if pred(fb, x) {
			out = append(out, x)
		}
	}
	return out
}

func ListFilterMapSlice[A, B any](fb *Fiber, xs []A, f func(*Fiber, A) (B, bool)) []B {
	out := []B{}
	for _, x := range xs {
		if y, ok := f(fb, x); ok {
			out = append(out, y)
		}
	}
	return out
}

func ListFlatMapSlice[A, B any](fb *Fiber, xs []A, f func(*Fiber, A) []B) []B {
	out := []B{}
	for _, x := range xs {
		out = append(out, f(fb, x)...)
	}
	return out
}

func ListFoldSlice[Acc, T any](fb *Fiber, init Acc, xs []T, f func(*Fiber, Acc, T) Acc) Acc {
	acc := init
	for _, x := range xs {
		acc = f(fb, acc, x)
	}
	return acc
}

func ListFoldRightSlice[Acc, T any](fb *Fiber, init Acc, xs []T, f func(*Fiber, T, Acc) Acc) Acc {
	acc := init
	for i := len(xs) - 1; i >= 0; i-- {
		acc = f(fb, xs[i], acc)
	}
	return acc
}

func ListReverseSlice[T any](xs []T) []T {
	out := make([]T, len(xs))
	for i, x := range xs {
		out[len(xs)-1-i] = x
	}
	return out
}

// O(1) indexing into an erased flickrt.Value list, unboxing only the accessed
// element instead of converting the entire slice.

func ListGetValueInt(i int32, xs Value) Opt[int32] {
	in := List(xs)
	idx := int(i)
	if idx < 0 || idx >= len(in) {
		return Opt[int32]{}
	}
	return Opt[int32]{Val: in[idx].(int32), Ok: true}
}

func ListGetValueFloat(i int32, xs Value) Opt[float64] {
	in := List(xs)
	idx := int(i)
	if idx < 0 || idx >= len(in) {
		return Opt[float64]{}
	}
	return Opt[float64]{Val: in[idx].(float64), Ok: true}
}

func ListGetValueString(i int32, xs Value) Opt[string] {
	in := List(xs)
	idx := int(i)
	if idx < 0 || idx >= len(in) {
		return Opt[string]{}
	}
	return Opt[string]{Val: in[idx].(string), Ok: true}
}

func ListGetValueBool(i int32, xs Value) OptBool {
	in := List(xs)
	idx := int(i)
	if idx < 0 || idx >= len(in) {
		return OptBoolNone
	}
	return SomeBool(in[idx].(bool))
}

func ListGetValueRef(i int32, xs Value) OptRef {
	in := List(xs)
	idx := int(i)
	if idx < 0 || idx >= len(in) {
		return NoneRef
	}
	return SomeRef(in[idx])
}

func ListGetValueAny(i int32, xs Value) Opt[Value] {
	in := List(xs)
	idx := int(i)
	if idx < 0 || idx >= len(in) {
		return Opt[Value]{}
	}
	return Opt[Value]{Val: in[idx], Ok: true}
}

func ListGetValueOpt[T any](i int32, xs Value, unbox func(Value) T) Opt[T] {
	in := List(xs)
	idx := int(i)
	if idx < 0 || idx >= len(in) {
		return Opt[T]{}
	}
	return Opt[T]{Val: unbox(in[idx]), Ok: true}
}
