package flickrt

import (
	"math/big"
	"sort"
	"strconv"
	"strings"
	"sync"
)

// rng is a number in [0, 1); a gen draws a value from one.
type rng func() float64
type gen func(*Fiber, rng) Value

// A Schema is the witness of a type: what its values are, and how its
// canonical JSON form reads and writes them, as the JS runtime's schemas
// do. Decoding stops at the first issue, except that an untagged union
// reports the first issue of each case.
type Schema struct {
	kind     schemaKind
	item     *Schema     // list, option, redacted, chunk
	items    []*Schema   // tuple; result: error, then value
	labels   []string    // record, in label order
	keys     []string    // record, in key order
	pos      []int       // record: where each label's value is in key order
	variants []Variant   // adt
	fields   [][]*Schema // adt: nil for the tag, then each field's
	wireKeys [][]string  // adt: `_tag` then each field's key
	name     string      // adt, lazy, refined
	check    Value       // refined: its check, a function to Bool
	known    string      // refined: the check JSON Schema can state, or ""
	get      func() Value
	valid    func(*Fiber, Value) (Value, []issue) // custom: the check of a value of the type
	// needs is what Schema.arbitrary of a custom or opaque type says needs a generator
	needs     string
	generator gen // Schema.with_generator's, or nil
	once      sync.Once
	target    *Schema // a lazy schema, resolved
	wireOnce  sync.Once
	wire      codec
}

type schemaKind int

const (
	kindNumber schemaKind = iota
	kindInt
	kindInt8
	kindInt16
	kindInt64
	kindUInt8
	kindUInt16
	kindUInt32
	kindUInt64
	kindFloat32
	kindString
	kindBool
	kindBigint
	kindUnit
	kindNever
	kindUnknown
	kindList
	kindOption
	kindResult
	kindRedacted
	kindTuple
	kindRecord
	kindAdt
	kindLazy
	kindRefined
	kindCustom // a type of the runtime: its check and its JSON codec
)

// Variant is a constructor of a variant type: its qualified tag, its name
// on the wire and the schemas of its fields.
type Variant struct {
	Tag    string
	Name   string
	Fields []Value
}

func sch(v Value) *Schema { return v.(*Schema) }

var (
	SchemaNumber  Value = &Schema{kind: kindNumber}
	SchemaInt     Value = &Schema{kind: kindInt}
	SchemaInt8    Value = &Schema{kind: kindInt8}
	SchemaInt16   Value = &Schema{kind: kindInt16}
	SchemaInt64   Value = &Schema{kind: kindInt64}
	SchemaUInt8   Value = &Schema{kind: kindUInt8}
	SchemaUInt16  Value = &Schema{kind: kindUInt16}
	SchemaUInt32  Value = &Schema{kind: kindUInt32}
	SchemaUInt64  Value = &Schema{kind: kindUInt64}
	SchemaFloat32 Value = &Schema{kind: kindFloat32}
	SchemaString  Value = &Schema{kind: kindString}
	SchemaBool    Value = &Schema{kind: kindBool}
	SchemaBigint  Value = &Schema{kind: kindBigint}
	SchemaUnit    Value = &Schema{kind: kindUnit}
	SchemaNever   Value = &Schema{kind: kindNever}
	SchemaUnknown Value = &Schema{kind: kindUnknown}
)

func SchemaList(item Value) Value     { return &Schema{kind: kindList, item: sch(item)} }
func SchemaOption(item Value) Value   { return &Schema{kind: kindOption, item: sch(item)} }
func SchemaRedacted(item Value) Value { return &Schema{kind: kindRedacted, item: sch(item)} }

func SchemaResult(err, value Value) Value {
	return &Schema{kind: kindResult, items: []*Schema{sch(err), sch(value)}}
}

func SchemaTuple(items ...Value) Value {
	out := make([]*Schema, len(items))
	for i, s := range items {
		out[i] = sch(s)
	}
	return &Schema{kind: kindTuple, items: out}
}

// SchemaRecord is a record of labels and schemas, alternating, canonicalized
// to UTF-16 label order.
func SchemaRecord(fields ...Value) Value {
	type entry struct {
		label  string
		schema *Schema
	}
	entries := make([]entry, 0, len(fields)/2)
	for i := 0; i < len(fields); i += 2 {
		entries = append(entries, entry{fields[i].(string), sch(fields[i+1])})
	}
	sort.Slice(entries, func(i, j int) bool { return CompareStrings(entries[i].label, entries[j].label) < 0 })
	s := &Schema{kind: kindRecord, labels: make([]string, len(entries)), items: make([]*Schema, len(entries))}
	for i, e := range entries {
		s.labels[i] = e.label
		s.items[i] = e.schema
	}
	s.keys, s.pos = shapeOf(s.labels)
	return s
}

func SchemaAdt(name string, variants []Variant) Value {
	s := &Schema{kind: kindAdt, name: name, variants: variants}
	for _, v := range variants {
		keys, schemas := []string{"_tag"}, []*Schema{nil}
		for i, f := range v.Fields {
			keys = append(keys, "_"+strconv.Itoa(i))
			schemas = append(schemas, sch(f))
		}
		s.wireKeys = append(s.wireKeys, keys)
		s.fields = append(s.fields, schemas)
	}
	return s
}

// SchemaRefined is the witness of a refined type: its base's, with the
// refined type's check on what it decodes and encodes.
func SchemaRefined(name string, base, check Value, known string) Value {
	return &Schema{kind: kindRefined, item: sch(base), name: name, check: check, known: known}
}

// refine checks a value of the refined type.
func (s *Schema) refine(fb *Fiber, v Value) []issue {
	if !Apply(fb, s.check, v).(bool) {
		return fail("not a valid " + s.name)
	}
	return nil
}

// SchemaLazy is a schema resolved on first use: recursive types.
func SchemaLazy(name string, get func() Value) Value {
	return &Schema{kind: kindLazy, name: name, get: get}
}

func (s *Schema) resolved() *Schema {
	if s.kind != kindLazy {
		return s
	}
	s.once.Do(func() { s.target = sch(s.get()) })
	return s.target.resolved()
}

// A codec reads values from a wire form and writes them to it.
type codec interface {
	decode(fb *Fiber, in Value) (Value, []issue)
	encode(fb *Fiber, v Value) (Value, []issue)
	// accepts is whether an untagged union tries this case for `in`.
	accepts(in Value) bool
}

// jsonOf is the codec of a schema's canonical JSON form.
func (s *Schema) jsonOf() codec {
	s.wireOnce.Do(func() { s.wire = buildWire(s) })
	return s.wire
}

func isDigitsString(s string) bool {
	if len(s) == 0 {
		return false
	}
	i := 0
	if s[0] == '-' {
		if len(s) == 1 {
			return false
		}
		i = 1
	}
	for ; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

// emailPattern is the JS target's: one `@` with text on both sides and a
// dot in the domain.
var emailPattern = lazyRegexp{pattern: `^` + emailOther + `@` + emailOther + `\.` + emailOther + `$`}

// emailOther is neither `@` nor JS's \s, which reaches past ASCII.
const emailOther = `[^\t\n\v\f\r \x{a0}\x{1680}\x{2000}-\x{200a}\x{2028}\x{2029}\x{202f}\x{205f}\x{3000}\x{feff}@]+`

func CheckEmail(s Value) Value    { return emailPattern.re().MatchString(s.(string)) }
func CheckNonEmpty(s Value) Value { return s.(string) != "" }
func CheckPositive(n Value) Value { return n.(float64) > 0 }

// JsonBigIntParse parses a Schema.bigint JSON string of digits into *big.Int.
func JsonBigIntParse(s string) (*big.Int, bool) {
	if !isDigitsString(s) {
		return nil, false
	}
	n, ok := new(big.Int).SetString(s, 10)
	return n, ok
}

// JsonBigIntWrite writes a *big.Int as a JSON-quoted decimal string.
func JsonBigIntWrite(b *strings.Builder, n *big.Int) {
	b.WriteByte('"')
	b.WriteString(n.String())
	b.WriteByte('"')
}
