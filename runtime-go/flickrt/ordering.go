package flickrt

// Ord is the typed Go representation of `Prelude.Ordering` on typed paths:
// -1 for LT, 0 for EQ, and 1 for GT. At `Value` boundaries an erased Ordering
// remains the singleton `*Data` value `LT`, `EQ`, or `GT` so `Constructed`,
// `Show`, `Hash`, codecs, JSON, and reflection observe no representation split.
type Ord = int8

const (
	OrdLT Ord = -1
	OrdEQ Ord = 0
	OrdGT Ord = 1
)

var orderingHashes onFirstUse[[3]int32]

// BoxOrdering converts a typed Ordering (`-1`/`0`/`1`) into its preallocated
// `*Data` singleton (`LT`/`EQ`/`GT`) without allocating.
func BoxOrdering(o int8) Value {
	switch {
	case o < 0:
		return LT
	case o > 0:
		return GT
	default:
		return EQ
	}
}

// AsOrdering extracts a typed Ordering (`-1`/`0`/`1`) from an erased `*Data`
// value at a typed boundary.
func AsOrdering(v Value) int8 {
	d, ok := v.(*Data)
	if !ok {
		panic(Defect{"expected Ordering"})
	}
	if d == ltData || d.Tag == ltTag {
		return -1
	}
	if d == eqData || d.Tag == eqTag {
		return 0
	}
	if d == gtData || d.Tag == gtTag {
		return 1
	}
	panic(Defect{"expected Ordering"})
}

// FieldOrdering unboxes an erased Ordering field nil-safely for constructor
// tag probes (`Make_T(nil)`).
func FieldOrdering(v Value) int8 {
	if v == nil {
		return 0
	}
	return AsOrdering(v)
}

// OrderingTag returns the constructor tag string (`LT#…`/`EQ#…`/`GT#…`) of a
// typed Ordering.
func OrderingTag(o int8) string {
	switch {
	case o < 0:
		return ltTag
	case o > 0:
		return gtTag
	default:
		return eqTag
	}
}

// BoxOptOrdering converts an allocation-free `Option Ordering` (`Opt[int8]`) to
// its erased `*Data` representation (`None` or `Some(LT|EQ|GT)`).
func BoxOptOrdering(o Opt[int8]) Value {
	if !o.Ok {
		return None
	}
	return Some(BoxOrdering(o.Val))
}

// AsOptOrdering converts an erased `Option Ordering` into `Opt[int8]`.
func AsOptOrdering(v Value) Opt[int8] {
	if IsNone(v) {
		return Opt[int8]{}
	}
	return Opt[int8]{Val: AsOrdering(UnwrapSome(v)), Ok: true}
}

// FieldOptOrdering nil-safely converts an erased `Option Ordering` field.
func FieldOptOrdering(v Value) Opt[int8] {
	if v == nil {
		return Opt[int8]{}
	}
	return AsOptOrdering(v)
}

func ordOrdered[T ~int8 | ~int16 | ~int32 | ~int64 | ~uint8 | ~uint16 | ~uint32 | ~uint64](a, b T) int8 {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

// Typed total-order comparisons returning typed `Ord` (`int8`: -1, 0, 1)
// directly without allocating `*Data`.
func OrdInt(a, b int32) int8     { return ordOrdered(a, b) }
func OrdInt8(a, b int8) int8     { return ordOrdered(a, b) }
func OrdInt16(a, b int16) int8   { return ordOrdered(a, b) }
func OrdInt64(a, b int64) int8   { return ordOrdered(a, b) }
func OrdUInt8(a, b uint8) int8   { return ordOrdered(a, b) }
func OrdUInt16(a, b uint16) int8 { return ordOrdered(a, b) }
func OrdUInt32(a, b uint32) int8 { return ordOrdered(a, b) }
func OrdUInt64(a, b uint64) int8 { return ordOrdered(a, b) }
func OrdOrdering(a, b int8) int8 { return ordOrdered(a, b) }
func CmpOrdering(a, b int8) int  { return cmpOrdered(a, b) }
func OrdBool(a, b bool) int8     { return int8(boolInt(a) - boolInt(b)) }
func OrdString(a, b string) int8 {
	c := CompareStrings(a, b)
	if c < 0 {
		return -1
	}
	if c > 0 {
		return 1
	}
	return 0
}
func OrdFloat(a, b float64) int8   { return int8(CmpFloat(a, b)) }
func OrdFloat32(a, b float32) int8 { return int8(CmpFloat32(a, b)) }

func OrdOptBool(a, b OptBool) int8 {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

func OrdOptInt(a, b Opt[int32]) int8 {
	if !a.Ok {
		if !b.Ok {
			return 0
		}
		return -1
	}
	if !b.Ok {
		return 1
	}
	if a.Val < b.Val {
		return -1
	}
	if a.Val > b.Val {
		return 1
	}
	return 0
}

func OrdOpt[T any](a, b Opt[T], cmp func(T, T) int8) int8 {
	if !a.Ok && !b.Ok {
		return 0
	}
	if !a.Ok {
		return -1
	}
	if !b.Ok {
		return 1
	}
	return cmp(a.Val, b.Val)
}

// HashOrdering returns the exact hash of the corresponding erased `*Data`
// Ordering value (`LT`, `EQ`, or `GT`) without allocating.
func HashOrdering(o int8) int32 {
	hs := orderingHashes.get(func() [3]int32 {
		return [3]int32{
			hashConstructed(ltTag, nil),
			hashConstructed(eqTag, nil),
			hashConstructed(gtTag, nil),
		}
	})
	switch {
	case o < 0:
		return hs[0]
	case o > 0:
		return hs[2]
	default:
		return hs[1]
	}
}

// ShowOrdering formats a typed Ordering without boxing.
func ShowOrdering(o int8) string {
	switch {
	case o < 0:
		return "LT"
	case o > 0:
		return "GT"
	default:
		return "EQ"
	}
}

// Nil-safe field unboxing and SameValue/SameValueZero helpers for OptRef and
// Opt[Value] slots inside closed records and concrete tuples.
func FieldOptRef(v Value) OptRef {
	if v == nil {
		return OptRef{}
	}
	return AsOptRef(v)
}

func FieldOptValue(v Value) Opt[Value] {
	if v == nil {
		return Opt[Value]{}
	}
	return AsOptValue(v)
}

func EqualWithOptRef(a, b OptRef, strictZero bool) bool {
	if a.val == nil || b.val == nil {
		return a.val == b.val
	}
	return EqualWith(a.val, b.val, strictZero)
}

func EqualWithOptValue(a, b Opt[Value], strictZero bool) bool {
	if a.Ok != b.Ok {
		return false
	}
	return !a.Ok || EqualWith(a.Val, b.Val, strictZero)
}

// ListSortLess stably sorts a copy of `xs` using a typed strict-weak-order
// predicate directly without `Apply2` closure or `*Data` Ordering overhead.
func ListSortLess(xs Value, less func(a, b Value) bool) Value {
	out := append([]Value{}, List(xs)...)
	sortStable(out, less)
	return out
}

func orderOf(cmp Value) func(*Fiber, Value, Value) int {
	return func(fb *Fiber, a, b Value) int {
		switch Apply2(fb, cmp, a, b).(*Data).Tag {
		case LT.(*Data).Tag:
			return -1
		case GT.(*Data).Tag:
			return 1
		}
		return 0
	}
}
