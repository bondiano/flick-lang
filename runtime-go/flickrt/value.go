// Package flickrt is the runtime of Flick programs compiled to Go.
//
// The value ABI mirrors the JS target's: Int is int32, Float float64,
// BigInt *big.Int, String a WTF-8 string, Bool bool, Unit the empty struct,
// a tuple or a list a []Value, a record a Record, a value of a variant type
// a *Data with a qualified tag, a function of one argument an Fn and a
// function of class dictionaries a Poly.
package flickrt

import (
	"strings"
	"sync"
)

// onFirstUse is a value made on first use: unlike sync.OnceValue's, by no code
// at init, so a table only links into a program that uses it.
type onFirstUse[T any] struct {
	once  sync.Once
	value T
}

func (l *onFirstUse[T]) get(make func() T) T {
	l.once.Do(func() { l.value = make() })
	return l.value
}

// Value is any Flick value.
type Value = any

// Fn is a function of one stage, evaluated in its caller's fiber.
type Fn = func(*Fiber, Value) Value

// Curry0 adapts a native nullary entry to Flick's higher-order Unit stage.
func Curry0(f func(*Fiber) Value) Fn {
	return func(fb *Fiber, _ Value) Value { return f(fb) }
}

// Poly is a value that takes the dictionaries of its constraints first.
type Poly = func(*Fiber, ...Value) Value

// UnitType is the type of Unit.
type UnitType struct{}

// Unit is the one value of `Unit`.
var Unit Value = UnitType{}

// Data is a value of a variant type: its constructor's tag and fields.
type Data struct {
	Tag string
	// Up to two fields are in the value itself, and more are a list of
	// their own: most values have one or two, and are then one allocation
	// where kept and none where taken apart at once. The value holds no
	// pointer to itself, so Go can still see when one does not escape.
	n    int
	in   [2]Value
	more []Value
}

// Fields is the fields of the value, in the order of its constructor.
func (d *Data) Fields() []Value {
	if d.more != nil {
		return d.more
	}
	// no room after them: appending to the list copies it, as it did when
	// the list was the value's own
	return d.in[:d.n:d.n]
}

// Option and Result have the tags of the JS runtime's native values.
var (
	noneData       = &Data{Tag: "None"}
	None     Value = noneData
)

func Some(v Value) Value { return &Data{Tag: "Some", n: 1, in: [2]Value{v}} }
func Ok(v Value) Value   { return &Data{Tag: "Success", n: 1, in: [2]Value{v}} }
func Err(v Value) Value  { return &Data{Tag: "Failure", n: 1, in: [2]Value{v}} }

// IsNone reports whether an erased Flick value is Option's None.
func IsNone(v Value) bool {
	d, ok := v.(*Data)
	return ok && (d == noneData || (d.Tag == "None" && ((d.more == nil && d.n == 0) || (d.more != nil && len(d.more) == 0))))
}

// IsSome reports whether an erased Flick value is Option's Some.
func IsSome(v Value) bool {
	d, ok := v.(*Data)
	return ok && d.Tag == "Some" && ((d.more == nil && d.n == 1) || len(d.more) == 1)
}

// UnwrapSome extracts the payload of an erased Option's Some value.
func UnwrapSome(v Value) Value {
	d, ok := v.(*Data)
	if !ok || d.Tag != "Some" {
		panic(Defect{"expected Some"})
	}
	if d.more != nil {
		if len(d.more) == 1 {
			return d.more[0]
		}
		panic(Defect{"expected Some"})
	}
	if d.n != 1 {
		panic(Defect{"expected Some"})
	}
	return d.in[0]
}

func some(v Value) (Value, bool) {
	if IsSome(v) {
		return UnwrapSome(v), true
	}
	return nil, false
}

func opt(v Value) *Data   { return v.(*Data) }
func isSome(v Value) bool { return IsSome(v) }
func isOk(v Value) bool   { return opt(v).Tag == "Success" }
func value(v Value) Value { return opt(v).Fields()[0] }

// Ordering values, tagged as the compiler tags Prelude's constructors.
const (
	ltTag = "LT#44d272764a26"
	eqTag = "EQ#44f183764a41"
	gtTag = "GT#44ea34764a3a"
)

var (
	ltData       = &Data{Tag: ltTag}
	eqData       = &Data{Tag: eqTag}
	gtData       = &Data{Tag: gtTag}
	LT     Value = ltData
	EQ     Value = eqData
	GT     Value = gtData
)

// Tag is the tag of the constructor with the qualified id `id`: its name
// and the 48 high bits of the FNV-1a 64 hash of the id.
func Tag(id string) string {
	h := uint64(0xcbf29ce484222325)
	for i := 0; i < len(id); i++ {
		h = (h ^ uint64(id[i])) * 0x100000001b3
	}
	const hex = "0123456789abcdef"
	var suffix [13]byte
	suffix[0] = '#'
	v := h >> 16
	for i := 12; i >= 1; i-- {
		suffix[i] = hex[v&0xf]
		v >>= 4
	}
	return id[strings.LastIndexByte(id, '.')+1:] + string(suffix[:])
}

// ConstructorName is the name in a tag: `Circle` of `Circle#…`.
func ConstructorName(tag string) string {
	if i := strings.IndexByte(tag, '#'); i >= 0 {
		return tag[:i]
	}
	return tag[strings.LastIndexByte(tag, '.')+1:]
}

// Nullary is the one value of a constructor without fields, as the JS
// target's is one object.
func Nullary(tag string) Value {
	switch tag {
	case "None":
		return None
	case ltTag:
		return LT
	case eqTag:
		return EQ
	case gtTag:
		return GT
	}
	if v, ok := nullaries.Load(tag); ok {
		return v
	}
	v, _ := nullaries.LoadOrStore(tag, &Data{Tag: tag})
	return v
}

var nullaries sync.Map

// NewData builds a value of a constructor with its fields.
func NewData(tag string, fields ...Value) Value {
	switch len(fields) {
	case 1:
		return &Data{Tag: tag, n: 1, in: [2]Value{fields[0]}}
	case 2:
		return &Data{Tag: tag, n: 2, in: [2]Value{fields[0], fields[1]}}
	}
	// a copy: the list a caller gives stays where the caller made it
	return &Data{Tag: tag, more: append([]Value(nil), fields...)}
}

// IsTag tells whether `v` is a value of the constructor tagged `tag`, of a
// type whose every value is a *Data; of any constructor value the tag is
// `TagOf`. An error is tested among errors of every type, in an arm of a
// `try` or of a `match` on `Errors e`, and one may have a Go type of its own.
func IsTag(v Value, tag string) bool {
	d, ok := v.(*Data)
	return ok && d.Tag == tag
}

// IsData tells whether `v` is the *Data of the constructor tagged `tag`,
// when `v` may be a value of another constructor of the type that has a Go
// type of its own.
func IsData(v Value, tag string) bool {
	d, ok := v.(*Data)
	return ok && d.Tag == tag
}

// TagOf is the tag of a variant value.
func TagOf(v Value) Value { return tagName(v) }

// Get is the field `i` of a *Data: of any constructor value it is
// `Fields()[i]`.
func Get(v Value, i int) Value {
	d := v.(*Data)
	if d.more != nil {
		return d.more[i]
	}
	// of the fields the value has: a place past them fails as it does in a list
	return d.in[:d.n][i]
}

// Fn2 and Fn3 are functions of two and three arguments whose stages before
// the last are pure. Given all their arguments they are one call; given the
// first, they are the function of the rest, as one function a stage is.
//
// DirectOp0, DirectOp1, and DirectOp2 are effectful operations of zero, one,
// and two arguments whose effect runs directly in the caller's fiber when
// performed via Perform0/Perform1/Perform2/Perform, avoiding an intermediate
// Eff closure allocation per call. Applied via Apply/Apply2/Apply3, they still
// return a deferred Eff task on the final argument.
type (
	Fn2       func(*Fiber, Value, Value) Value
	Fn3       func(*Fiber, Value, Value, Value) Value
	DirectOp0 = Eff
	DirectOp1 func(*Fiber, Value) Value
	DirectOp2 func(*Fiber, Value, Value) Value
)

// Apply calls a function of one stage in the caller's fiber.
func Apply(fb *Fiber, f Value, a Value) Value {
	if g, ok := f.(Fn); ok {
		return g(fb, a)
	}
	if g, ok := f.(func(Value) Value); ok {
		return g(a)
	}
	return applyFirst(f, a)
}

// applyFirst is a function of more arguments than one given its first, or a
// direct-performing operation lifted to a deferred task.
func applyFirst(f Value, a Value) Value {
	switch g := f.(type) {
	case DirectOp1:
		return Eff(func(fb *Fiber) Value { return g(fb, a) })
	case DirectOp2:
		return DirectOp1(func(fb *Fiber, b Value) Value { return g(fb, a, b) })
	case Fn2:
		return Fn(func(fb *Fiber, b Value) Value { return g(fb, a, b) })
	case Fn3:
		return Fn2(func(fb *Fiber, b, c Value) Value { return g(fb, a, b, c) })
	case func(Value, Value) Value:
		return Fn(func(_ *Fiber, b Value) Value { return g(a, b) })
	case func(Value, Value, Value) Value:
		return Fn2(func(_ *Fiber, b, c Value) Value { return g(a, b, c) })
	}
	// what is no function fails as an application of it always did
	return f.(Fn)(nil, a)
}

// Apply2 calls a function with two arguments: at once where it takes them
// so, and one at a time where it does not.
func Apply2(fb *Fiber, f, a, b Value) Value {
	if g, ok := f.(Fn2); ok {
		return g(fb, a, b)
	}
	if g, ok := f.(DirectOp2); ok {
		return Eff(func(fb *Fiber) Value { return g(fb, a, b) })
	}
	return Apply(fb, Apply(fb, f, a), b)
}

// Apply3 calls a function with three arguments, as Apply2 does with two.
func Apply3(fb *Fiber, f, a, b, c Value) Value {
	if g, ok := f.(Fn3); ok {
		return g(fb, a, b, c)
	}
	return Apply(fb, Apply2(fb, f, a, b), c)
}

// Inst gives a constrained value its dictionaries in the caller's fiber.
func Inst(fb *Fiber, f Value, dicts ...Value) Value { return f.(Poly)(fb, dicts...) }

// Bool is a Bool as a Go condition.
func Bool(v Value) bool { return v.(bool) }

// Not negates a Bool.
func Not(v Value) bool { return !v.(bool) }

// Field is the field `label` of a record.
func Field(v Value, label string) Value { return v.(RecordView).Get(label) }

// TagField is the tag of a constructor value, or the `_tag` field of a record:
// compiled code asks a value for `_tag` where a type is equal by its
// constructor alone, and a record may also carry a `_tag` label.
func TagField(v Value) Value {
	if r, ok := v.(RecordView); ok {
		return r.Get("_tag")
	}
	return tagName(v)
}

// Len is the length of a list or a tuple.
func Len(v Value) int { return len(v.([]Value)) }

// At is the element `i` of a list or a tuple.
func At(v Value, i int) Value { return v.([]Value)[i] }

// Rest is a list without its first `n` elements; it shares their storage.
func Rest(v Value, n int) Value { return v.([]Value)[n:] }

// List is the elements of a list.
func List(v Value) []Value { return v.([]Value) }

// ListConcat is `xs ++ ys` on lists: a new list, never sharing a tail that
// a later append could overwrite.
func ListConcat(a, b Value) Value {
	xs, ys := a.([]Value), b.([]Value)
	out := make([]Value, 0, len(xs)+len(ys))
	return append(append(out, xs...), ys...)
}

// Curry2 is a Go function of two arguments as a Flick function of them.
func Curry2(f func(*Fiber, Value, Value) Value) Fn2 { return f }

// Curry3 is a Go function of three arguments as a Flick function of them.
func Curry3(f func(*Fiber, Value, Value, Value) Value) Fn3 { return f }

// Defect stops the program with an error that is not a typed failure.
type Defect struct{ Message string }

func (d Defect) Error() string { return d.Message }

// Die raises a defect.
func Die(message string) Value { panic(Defect{message}) }

// NoMatch is the defect of a `match` no arm matched.
func NoMatch() Value { panic(Defect{"no pattern matched the value"}) }
