package flickrt

import (
	"math"
	"strconv"
	"strings"
)

type scalarEqual interface {
	equalScalar(other Value, strictZero bool) bool
}

type gadtDict interface {
	isGadtDict()
}

var (
	bigIntEqual   func(a, b Value) (bool, bool)
	bigIntCompare func(a, b Value) (int, bool)
	bigIntText    func(a Value) (string, bool)
)

func registerBigInt(
	eq func(a, b Value) (bool, bool),
	cmp func(a, b Value) (int, bool),
	text func(a Value) (string, bool),
) bool {
	bigIntEqual = eq
	bigIntCompare = cmp
	bigIntText = text
	return true
}

// Equals is `==`: structural equality, SameValueZero on numbers.
func Equals(a, b Value) bool { return equalValues(a, b, false) }

// SameValue is structural SameValue equivalence: distinguishes +0.0 and -0.0,
// treats all NaNs as equal, compares mutable cells and foreign values by
// identity, and compares data values, records, tuples, lists, and Chunks
// structurally without observing storage identity or written field order.
func SameValue(a, b Value) bool { return equalValues(a, b, true) }

// EqualWith compares two Flick values structurally under SameValue when
// strictZero is true, or SameValueZero otherwise.
func EqualWith(a, b Value, strictZero bool) bool { return equalValues(a, b, strictZero) }

func equalValues(a, b Value, strictZero bool) bool {
	switch x := a.(type) {
	case float64:
		y, ok := b.(float64)
		if !ok {
			return false
		}
		if strictZero {
			return NumberSameValue(x, y)
		}
		return x == y || (x != x && y != y)
	case float32:
		y, ok := b.(float32)
		if !ok {
			return false
		}
		if strictZero {
			return NumberSameValue(float64(x), float64(y))
		}
		return x == y || (x != x && y != y)
	case []Value:
		y, ok := b.([]Value)
		if !ok || len(x) != len(y) {
			return false
		}
		for i := range x {
			if !equalValues(x[i], y[i], strictZero) {
				return false
			}
		}
		return true
	case *Data:
		y, ok := b.(*Data)
		if !ok {
			return sameConstructedValues(x, b, strictZero)
		}
		if x.Tag != y.Tag || len(x.Fields()) != len(y.Fields()) {
			return false
		}
		for i := range x.Fields() {
			if !equalValues(x.Fields()[i], y.Fields()[i], strictZero) {
				return false
			}
		}
		return true
	case *Record:
		if y, ok := b.(*Record); ok {
			if len(x.keys) != len(y.keys) {
				return false
			}
			for i, k := range x.keys {
				j := y.index(k)
				if j < 0 || !equalValues(x.vals[i], y.vals[j], strictZero) {
					return false
				}
			}
			return true
		}
		return equalRecordViews(x, b, strictZero)
	case scalarEqual:
		return x.equalScalar(b, strictZero)
	case gadtDict:
		// a dictionary a value of a GADT holds: the fields beside it decide
		_, ok := b.(gadtDict)
		return ok
	case Fn, Fn2, Fn3, DirectOp1, DirectOp2, Poly:
		// functions compare by identity on the JS target; Go cannot compare them
		return false
	case int8, int16, int32, int64, uint8, uint16, uint32, uint64, string, bool, UnitType:
		return a == b
	default:
		if bigIntEqual != nil {
			if eq, ok := bigIntEqual(a, b); ok {
				return eq
			}
		}
		// a constructor value or closed record of a Go type of its own, asked
		// last: a number or a string never gets here
		if x, ok := a.(Constructed); ok {
			if eq, ok := x.(ConstructedEqual); ok {
				if equal, same := eq.EqualConstructed(b, strictZero); same {
					return equal
				}
			}
			return sameConstructedValues(x, b, strictZero)
		}
		if x, ok := a.(RecordView); ok {
			if eq, ok := x.(RecordEqual); ok {
				if equal, same := eq.EqualRecord(b, strictZero); same {
					return equal
				}
			}
			return equalRecordViews(x, b, strictZero)
		}
		return a == b
	}
}

// equalRecordViews compares any two RecordView values structurally without
// depending on their concrete Go types or field storage order.
func equalRecordViews(x RecordView, b Value, strictZero bool) bool {
	y, ok := b.(RecordView)
	if !ok || x.Len() != y.Len() {
		return false
	}
	for i, k := range x.Keys() {
		yv, found := y.Lookup(k)
		if !found || !equalValues(x.At(i), yv, strictZero) {
			return false
		}
	}
	return true
}

// sameConstructedValues is `equalValues` of a constructor value and any value,
// whatever Go types the two have.
func sameConstructedValues(x Constructed, b Value, strictZero bool) bool {
	y, ok := b.(Constructed)
	if !ok || x.TagName() != y.TagName() {
		return false
	}
	xs, ys := x.Fields(), y.Fields()
	if len(xs) != len(ys) {
		return false
	}
	for i := range xs {
		if !equalValues(xs[i], ys[i], strictZero) {
			return false
		}
	}
	return true
}

// Same is `===` on values whose identity is their equality.
func Same(a, b Value) bool {
	if bigIntEqual != nil {
		if eq, ok := bigIntEqual(a, b); ok {
			return eq
		}
	}
	switch x := a.(type) {
	case *Record:
		y, ok := b.(*Record)
		return ok && x == y
	case RecordView:
		// Value-type closed record structs have no reference identity and may
		// hold uncomparable fields (`[]Value`, `Fn`, ...), so raw `a == b` panics.
		return false
	case []Value, Fn, Fn2, Fn3, Poly:
		return false
	}
	return a == b
}

func ordering(c int) Value {
	switch {
	case c < 0:
		return LT
	case c > 0:
		return GT
	default:
		return EQ
	}
}

// Compare is the total order of `Ord` on primitives: on numbers −Infinity <
// finite < +Infinity < NaN, signed zeros and all NaNs equal; strings by
// UTF-16 code units.
func Compare(a, b Value) Value { return ordering(compare(a, b)) }

// CompareInt, CompareFloat, CompareBool and CompareString are the typed total
// order comparisons for unboxed scalar values, matching Compare without boxing.
func CompareInt(a, b int32) Value {
	if a < b {
		return LT
	}
	if a > b {
		return GT
	}
	return EQ
}

func CompareFloat(a, b float64) Value {
	xn, yn := math.IsNaN(a), math.IsNaN(b)
	if xn || yn {
		return ordering(boolInt(xn) - boolInt(yn))
	}
	if a < b {
		return LT
	}
	if a > b {
		return GT
	}
	return EQ
}

func CompareBool(a, b bool) Value {
	if a == b {
		return EQ
	}
	if !a {
		return LT
	}
	return GT
}

func CompareString(a, b string) Value { return ordering(CompareStrings(a, b)) }

func compare(a, b Value) int {
	switch x := a.(type) {
	case int8:
		y := b.(int8)
		switch {
		case x < y:
			return -1
		case x > y:
			return 1
		}
		return 0
	case int16:
		y := b.(int16)
		switch {
		case x < y:
			return -1
		case x > y:
			return 1
		}
		return 0
	case int32:
		y := b.(int32)
		switch {
		case x < y:
			return -1
		case x > y:
			return 1
		}
		return 0
	case int64:
		y := b.(int64)
		switch {
		case x < y:
			return -1
		case x > y:
			return 1
		}
		return 0
	case uint8:
		y := b.(uint8)
		switch {
		case x < y:
			return -1
		case x > y:
			return 1
		}
		return 0
	case uint16:
		y := b.(uint16)
		switch {
		case x < y:
			return -1
		case x > y:
			return 1
		}
		return 0
	case uint32:
		y := b.(uint32)
		switch {
		case x < y:
			return -1
		case x > y:
			return 1
		}
		return 0
	case uint64:
		y := b.(uint64)
		switch {
		case x < y:
			return -1
		case x > y:
			return 1
		}
		return 0
	case float32:
		y := b.(float32)
		xn, yn := math.IsNaN(float64(x)), math.IsNaN(float64(y))
		switch {
		case xn || yn:
			return boolInt(xn) - boolInt(yn)
		case x < y:
			return -1
		case x > y:
			return 1
		}
		return 0
	case float64:
		y := b.(float64)
		xn, yn := math.IsNaN(x), math.IsNaN(y)
		switch {
		case xn || yn:
			return boolInt(xn) - boolInt(yn)
		case x < y:
			return -1
		case x > y:
			return 1
		}
		return 0
	case string:
		return CompareStrings(x, b.(string))
	case bool:
		return boolInt(x) - boolInt(b.(bool))
	}
	if bigIntCompare != nil {
		if c, ok := bigIntCompare(a, b); ok {
			return c
		}
	}
	panic(Defect{"compare of values without an order"})
}

func boolInt(b bool) int {
	if b {
		return 1
	}
	return 0
}

// Lt, Le, Gt and Ge are the comparison operators on primitives, as JS
// compares them: any comparison with NaN is false.
func Lt(a, b Value) bool { return ordered(a, b) && compare(a, b) < 0 }
func Le(a, b Value) bool { return ordered(a, b) && compare(a, b) <= 0 }
func Gt(a, b Value) bool { return ordered(a, b) && compare(a, b) > 0 }
func Ge(a, b Value) bool { return ordered(a, b) && compare(a, b) >= 0 }

func ordered(a, b Value) bool {
	switch x := a.(type) {
	case float64:
		return !math.IsNaN(x) && !math.IsNaN(b.(float64))
	case float32:
		return !math.IsNaN(float64(x)) && !math.IsNaN(float64(b.(float32)))
	default:
		return true
	}
}

// combine folds a hash into another, as Flick's list and derived hashes do.
func combine(h, x int32) int32 { return h*31 + x }

// Hash is `hash` of a primitive, computed as on the JS target, which hash
// collections order their elements by.
func Hash(a Value) Value { return hash(a) }

// HashInt, HashFloat, HashBool and HashString compute primitive hashes without
// boxing scalar arguments or results.
func HashInt(x int32) int32     { return optimize(x) }
func HashFloat(x float64) int32 { return hashNumber(x) }
func HashBool(x bool) int32 {
	if x {
		return hashTrue
	}
	return hashFalse
}
func HashString(s string) int32 { return hashString(s) }

func optimize(n int32) int32 { return n&-0x40000001 | int32(uint32(n)>>1)&0x40000000 }

func mix(h int32) int32 {
	u := uint32(h)
	u ^= u >> 16
	u *= 0x85ebca6b
	u ^= u >> 13
	u *= 0xc2b2ae35
	return int32(u ^ u>>16)
}

func effectCombine(a, b int32) int32 {
	return mix(int32(uint32(a)*0x9e3779b1 + uint32(b)*0x85ebca6b))
}

// hashString is djb2 over the UTF-16 code units, from the last.
func hashString(s string) int32 {
	h := int32(5381)
	for i := len(s) - 1; i >= 0; i-- {
		b := s[i]
		if b >= 0x80 {
			return hashStringNonASCII(s)
		}
		h = h*33 ^ int32(b)
	}
	return optimize(h)
}

func hashStringNonASCII(s string) int32 {
	h := int32(5381)
	units := utf16Units(s)
	for i := len(units) - 1; i >= 0; i-- {
		h = h*33 ^ int32(units[i])
	}
	return optimize(h)
}

func hashNumber(x float64) int32 {
	if i := toInt32(x); float64(i) == x {
		return optimize(i)
	}
	bits := math.Float64bits(x)
	if x != x {
		// JS writes every NaN with these bits; Go's math.NaN has others
		bits = 0x7ff8000000000000
	}
	return optimize(effectCombine(int32(bits>>32), int32(bits)))
}

// The hashes of the strings every hash of a Bool, a Unit or a variant
// takes, made once.
var (
	hashTrue  = optimize(mix(hashString("true")))
	hashFalse = optimize(mix(hashString("false")))
	hashUnit  = optimize(mix(hashString("undefined")))
	hashOfTag = hashString("_tag")
)

func hash(a Value) int32 {
	switch x := a.(type) {
	case int8:
		return optimize(int32(x))
	case int16:
		return optimize(int32(x))
	case int32:
		return optimize(x)
	case int64:
		return hashString(strconv.FormatInt(x, 10))
	case uint8:
		return optimize(int32(x))
	case uint16:
		return optimize(int32(x))
	case uint32:
		return hashNumber(float64(x))
	case uint64:
		return hashString(strconv.FormatUint(x, 10))
	case float32:
		return hashNumber(float64(x))
	case float64:
		return hashNumber(x)
	case string:
		return hashString(x)
	case bool:
		if x {
			return hashTrue
		}
		return hashFalse
	case UnitType:
		return hashUnit
	case []Value:
		h := int32(6151)
		for _, v := range x {
			h = effectCombine(h, hash(v))
		}
		return optimize(h)
	case *Data:
		return hashConstructed(x.Tag, x.Fields())
	case *Record:
		h := int32(12289)
		for i, k := range x.keys {
			h ^= effectCombine(hashString(k), hash(x.vals[i]))
		}
		return optimize(h)
	case RecordView:
		h := int32(12289)
		for i, k := range x.Keys() {
			h ^= effectCombine(hashString(k), hash(x.At(i)))
		}
		return optimize(h)
	case Constructed:
		return hashConstructed(x.TagName(), x.Fields())
	}
	if bigIntText != nil {
		if s, ok := bigIntText(a); ok {
			return hashString(s)
		}
	}
	panic(Defect{"hash of a value without a hash"})
}

// hashConstructed is the hash of the object `{ _tag, _0, … }`: its keys in
// any order, skipping held GADT dictionaries (`*Dict`).
func hashConstructed(tag string, fields []Value) int32 {
	h := int32(12289) ^ effectCombine(hashOfTag, hashString(tag))
	for i, v := range fields {
		if _, ok := v.(gadtDict); ok {
			continue
		}
		h ^= effectCombine(hashString(nativeField(tag, i)), hash(v))
	}
	return optimize(h)
}

// nativeField is the JS property field `i` of a variant value is in.
func nativeField(tag string, i int) string {
	switch tag {
	case "Some":
		return "value"
	case "Success":
		return "success"
	case "Failure":
		return "failure"
	}
	return "_" + strconv.Itoa(i)
}

// Show is `show` of a primitive: a string as JSON, a BigInt with `n`, a
// variant value by its constructor's name, a number as JS writes it.
func Show(a Value) Value {
	switch x := a.(type) {
	case string:
		return QuoteJSON(x)
	case *Data:
		return ConstructorName(x.Tag)
	case int8:
		return strconv.FormatInt(int64(x), 10)
	case int16:
		return strconv.FormatInt(int64(x), 10)
	case int32:
		return strconv.Itoa(int(x))
	case int64:
		return strconv.FormatInt(x, 10)
	case uint8:
		return strconv.FormatUint(uint64(x), 10)
	case uint16:
		return strconv.FormatUint(uint64(x), 10)
	case uint32:
		return strconv.FormatUint(uint64(x), 10)
	case uint64:
		return strconv.FormatUint(x, 10)
	case float32:
		return ShowNumber(float64(x))
	case float64:
		return ShowNumber(x)
	case bool:
		if x {
			return "true"
		}
		return "false"
	case UnitType:
		return "undefined"
	case Constructed:
		return ConstructorName(x.TagName())
	}
	if bigIntText != nil {
		if s, ok := bigIntText(a); ok {
			return s + "n"
		}
	}
	return "[object Object]"
}

// ShowInt, ShowFloat, ShowBool and ShowString format unboxed scalar values
// without boxing arguments or results.
func ShowInt(x int32) string     { return strconv.Itoa(int(x)) }
func ShowFloat(x float64) string { return ShowNumber(x) }
func ShowBool(x bool) string {
	if x {
		return "true"
	}
	return "false"
}
func ShowString(s string) string { return QuoteJSON(s) }

// ListEquals, ListCompare, ListHash and ListShow are the instances of
// lists, given those of the elements.
func ListEquals(fb *Fiber, eq, a, b Value) Value {
	xs, ys := a.([]Value), b.([]Value)
	if len(xs) != len(ys) {
		return false
	}
	for i := range xs {
		if !Bool(Apply2(fb, eq, xs[i], ys[i])) {
			return false
		}
	}
	return true
}

func ListCompare(fb *Fiber, cmp, a, b Value) Value {
	xs, ys := a.([]Value), b.([]Value)
	for i := 0; i < len(xs) && i < len(ys); i++ {
		o := Apply2(fb, cmp, xs[i], ys[i])
		if o.(*Data).Tag != EQ.(*Data).Tag {
			return o
		}
	}
	return ordering(len(xs) - len(ys))
}

func ListHash(fb *Fiber, h, a Value) Value {
	acc := int32(7)
	for _, x := range a.([]Value) {
		acc = combine(acc, Apply(fb, h, x).(int32))
	}
	return acc
}

func ListShow(fb *Fiber, s, a Value) Value {
	xs := a.([]Value)
	shown := make([]string, len(xs))
	for i, x := range xs {
		shown[i] = Apply(fb, s, x).(string)
	}
	return "[" + joinStrings(shown, ", ") + "]"
}

func joinStrings(parts []string, sep string) string { return strings.Join(parts, sep) }
