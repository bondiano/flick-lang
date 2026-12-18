package flickrt

import (
	"fmt"
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"
)

// JSON values are what JS's JSON.parse gives, in Go terms: `JsonNull`,
// `bool`, `float64`, `string` (WTF-8), `[]Value` and `*Record` with the
// key order of a JS object.

type jsonNull struct{}

// JsonNull is JSON's `null`.
var JsonNull Value = &jsonNull{}

// JsonParse is `Json.parse`: the value of a JSON text, or a SchemaError
// with the parser's reason.
func JsonParse(text Value) Value {
	v, reason := parseJSON(text.(string))
	if reason != "" {
		return Err(schemaErrorOf([]issue{{"", "not JSON: " + reason}}))
	}
	return Ok(v)
}

// parseJSON is the value of a JSON text, or the reason V8's JSON.parse
// gives for refusing it.
func parseJSON(text string) (Value, string) {
	p := &jsonParser{s: text}
	p.space()
	v, ok := p.value()
	if ok {
		p.space()
		if p.i < len(p.s) {
			p.problem, ok = "Unexpected non-whitespace character after JSON "+p.at(), false
		}
	}
	if !ok {
		return nil, p.reason()
	}
	return v, ""
}

type jsonParser struct {
	s       string
	i       int
	problem string   // what V8 says was expected where parsing stopped
	keys    []string // the keys and values of the arrays and objects being read
	vals    []Value
}

// at is V8's position of the parser, in UTF-16 units, with its line and
// column.
func (p *jsonParser) at() string {
	before := p.s[:min(p.i, len(p.s))]
	line := strings.Count(before, "\n") + 1
	column := stringLength(before[strings.LastIndexByte(before, '\n')+1:]) + 1
	return fmt.Sprintf("at position %d (line %d column %d)", stringLength(before), line, column)
}

func (p *jsonParser) expect(what string) (Value, bool) {
	p.problem = what + " in JSON " + p.at()
	return nil, false
}

func (p *jsonParser) reason() string {
	if p.problem != "" {
		return p.problem
	}
	if p.i >= len(p.s) {
		return "Unexpected end of JSON input"
	}
	switch p.s {
	case "NaN", "Infinity", "undefined", "[object Object]":
		return `"` + p.s + `" is not valid JSON`
	}
	// V8 names the UTF-16 unit it stopped at and shows the source as it
	// is, cut to 10 units around that place when it is 21 units or more
	const context = 10
	units := utf16Units(p.s)
	pos := int(stringLength(p.s[:p.i]))
	around := func(from, to int) string { return fromUnits(units[from:to]) }
	var source string
	switch {
	case len(units) < 2*context+1:
		source = `"` + p.s + `"`
	case pos < context:
		source = `"` + around(0, pos+context) + `"...`
	case pos < len(units)-context:
		source = `..."` + around(pos-context, pos+context) + `"...`
	default:
		source = `..."` + around(pos-context, len(units)) + `"`
	}
	return fmt.Sprintf("Unexpected token '%s', %s is not valid JSON", around(pos, pos+1), source)
}

func (p *jsonParser) space() {
	s, i := p.s, p.i
	for i < len(s) {
		c := s[i]
		if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
			i++
			continue
		}
		break
	}
	p.i = i
}

// next is the byte at the parser's position, 0 at the end of the input.
func (p *jsonParser) next() byte {
	if p.i < len(p.s) {
		return p.s[p.i]
	}
	return 0
}

// literal reads `word` as V8 does: unit by unit, refusing the first that
// differs as a token of its own; a word cut short is the end of the input.
func (p *jsonParser) literal(word string, v Value) (Value, bool) {
	for i := 1; i < len(word); i++ {
		p.i++
		switch c := p.next(); {
		case p.i >= len(p.s):
			return nil, false
		case c == word[i]:
		case c == '"':
			return p.expect("Unexpected string")
		case c == '-' || c >= '0' && c <= '9':
			return p.expect("Unexpected number")
		default:
			return nil, false
		}
	}
	p.i++
	return v, true
}

func (p *jsonParser) value() (Value, bool) {
	if p.i >= len(p.s) {
		return nil, false
	}
	switch c := p.s[p.i]; {
	case c == '{':
		return p.object()
	case c == '[':
		return p.array()
	case c == '"':
		v, ok := p.string()
		return v, ok
	case c == 't':
		return p.literal("true", true)
	case c == 'f':
		return p.literal("false", false)
	case c == 'n':
		return p.literal("null", JsonNull)
	case c == '-' || c >= '0' && c <= '9':
		return p.number()
	}
	return nil, false
}

// pow10Exact holds 10^0 .. 10^15, all exact in IEEE-754 float64.
// Combined with a <= 15-digit mantissa (< 2^53), float64(mant)/pow10Exact[k]
// performs a single IEEE-754 rounding and matches strconv.ParseFloat bit for bit.
var pow10Exact = [16]float64{
	1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7,
	1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15,
}

func (p *jsonParser) number() (Value, bool) {
	s := p.s
	start := p.i
	i := start
	neg := false
	if s[i] == '-' {
		neg = true
		i++
	}
	var mant uint64
	intDigits := 0
	if i < len(s) && s[i] == '0' {
		i++
		// V8 refuses a digit after a leading zero as a number token of its own
		if i < len(s) && s[i] >= '0' && s[i] <= '9' {
			p.i = i
			return p.expect("Unexpected number")
		}
		intDigits = 1
	} else {
		for i < len(s) {
			c := s[i]
			if c < '0' || c > '9' {
				break
			}
			if intDigits < 16 {
				mant = mant*10 + uint64(c-'0')
			}
			intDigits++
			i++
		}
		if intDigits == 0 {
			p.i = i
			return p.expect("No number after minus sign")
		}
	}
	fracDigits := 0
	totalDigits := intDigits
	if i < len(s) && s[i] == '.' {
		i++
		fracStart := i
		for i < len(s) {
			c := s[i]
			if c < '0' || c > '9' {
				break
			}
			if totalDigits < 16 {
				mant = mant*10 + uint64(c-'0')
			}
			totalDigits++
			i++
		}
		fracDigits = i - fracStart
		if fracDigits == 0 {
			p.i = i
			return p.expect("Unterminated fractional number")
		}
	}
	hasExp := false
	if i < len(s) && (s[i] == 'e' || s[i] == 'E') {
		hasExp = true
		i++
		if i < len(s) && (s[i] == '+' || s[i] == '-') {
			i++
		}
		expStart := i
		for i < len(s) && s[i] >= '0' && s[i] <= '9' {
			i++
		}
		if i == expStart {
			p.i = i
			return p.expect("Exponent part is missing a number")
		}
	}
	p.i = i
	if !hasExp && totalDigits <= 15 {
		if mant == 0 {
			if neg {
				return math.Copysign(0, -1), true
			}
			return float64(0), true
		}
		x := float64(mant)
		if fracDigits > 0 {
			x /= pow10Exact[fracDigits]
		}
		if neg {
			x = -x
		}
		return x, true
	}
	// beyond float64's range is an infinity, as JS reads it
	x, _ := strconv.ParseFloat(s[start:i], 64)
	return x, true
}

func (p *jsonParser) string() (string, bool) {
	v, ok := p.quoted()
	if !ok && p.problem == "" {
		p.expect("Unterminated string")
	}
	return v, ok
}

func (p *jsonParser) quoted() (string, bool) {
	s := p.s
	i := p.i + 1
	plain := i
	// Tight ASCII fast path when there are no escapes, control chars, or non-ASCII bytes.
	for i < len(s) {
		c := s[i]
		if c >= 0x20 && c < 0x80 && c != '"' && c != '\\' {
			i++
			continue
		}
		if c == '"' {
			p.i = i + 1
			return s[plain:i], true
		}
		break
	}
	p.i = i
	var units []uint16
	for p.i < len(p.s) {
		c := p.s[p.i]
		switch {
		case c == '"':
			if units == nil {
				out := p.s[plain:p.i]
				p.i++
				return out, true
			}
			p.i++
			return fromUnits(units), true
		case c < 0x20:
			p.expect("Bad control character in string literal")
			return "", false
		case c == '\\':
			if units == nil {
				units = utf16Units(p.s[plain:p.i])
			}
			if p.i+1 >= len(p.s) {
				p.problem = "Unexpected end of JSON input"
				return "", false
			}
			e := p.s[p.i+1]
			p.i += 2
			switch e {
			case '"', '\\', '/':
				units = append(units, uint16(e))
			case 'b':
				units = append(units, '\b')
			case 'f':
				units = append(units, '\f')
			case 'n':
				units = append(units, '\n')
			case 'r':
				units = append(units, '\r')
			case 't':
				units = append(units, '\t')
			case 'u':
				// V8 points at the first unit that is not a hex digit
				var n uint16
				for range 4 {
					d := hexDigit(p.s, p.i)
					if d < 0 {
						p.expect("Bad Unicode escape")
						return "", false
					}
					n = n<<4 | uint16(d)
					p.i++
				}
				units = append(units, n)
			default:
				p.i--
				p.expect("Bad escaped character")
				return "", false
			}
		case c < 0x80:
			if units != nil {
				units = append(units, uint16(c))
			}
			p.i++
		default:
			r, n := decode(p.s[p.i:])
			if units != nil {
				if r >= 0x10000 {
					r -= 0x10000
					units = append(units, uint16(0xD800+(r>>10)), uint16(0xDC00+r&0x3FF))
				} else {
					units = append(units, uint16(r))
				}
			}
			p.i += n
		}
	}
	return "", false
}

func (p *jsonParser) array() (Value, bool) {
	p.i++
	p.space()
	if p.i < len(p.s) && p.s[p.i] == ']' {
		p.i++
		return []Value{}, true
	}
	mark := len(p.vals)
	defer func() { p.vals = p.vals[:mark] }()
	for {
		p.space()
		v, ok := p.value()
		if !ok {
			return nil, false
		}
		p.vals = append(p.vals, v)
		p.space()
		switch p.next() {
		case ',':
			p.i++
		case ']':
			p.i++
			return slices.Clone(p.vals[mark:]), true
		default:
			return p.expect("Expected ',' or ']' after array element")
		}
	}
}

func (p *jsonParser) object() (Value, bool) {
	p.i++
	p.space()
	if p.i < len(p.s) && p.s[p.i] == '}' {
		p.i++
		return &Record{}, true
	}
	keys, mark := len(p.keys), len(p.vals)
	defer func() { p.keys, p.vals = p.keys[:keys], p.vals[:mark] }()
	first := true
	for {
		p.space()
		if p.i >= len(p.s) || p.s[p.i] != '"' {
			if first {
				return p.expect("Expected property name or '}'")
			}
			return p.expect("Expected double-quoted property name")
		}
		first = false
		k, ok := p.string()
		if !ok {
			return nil, false
		}
		p.space()
		if p.i >= len(p.s) || p.s[p.i] != ':' {
			return p.expect("Expected ':' after property name")
		}
		p.i++
		p.space()
		v, ok := p.value()
		if !ok {
			return nil, false
		}
		p.keys, p.vals = append(p.keys, k), append(p.vals, v)
		p.space()
		switch p.next() {
		case ',':
			p.i++
		case '}':
			p.i++
			return buildJSONRecord(p.keys[keys:], p.vals[mark:]), true
		default:
			return p.expect("Expected ',' or '}' after property value")
		}
	}
}

const jsonObjMapThreshold = 8

// buildJSONRecord constructs a *Record in JS key order (array indices ascending,
// then remaining keys in first-appearance order; duplicate keys update in place)
// without quadratic duplicate scans on large objects.
func buildJSONRecord(ks []string, vs []Value) *Record {
	n := len(ks)
	out := newRecord(n)
	if n <= jsonObjMapThreshold {
		for i, k := range ks {
			if len(k) > 0 && k[0] >= '0' && k[0] <= '9' {
				out.put(k, vs[i])
				continue
			}
			if idx := out.index(k); idx >= 0 {
				out.vals[idx] = vs[i]
			} else {
				out.keys = append(out.keys, k)
				out.vals = append(out.vals, vs[i])
			}
		}
		return out
	}
	type idxEntry struct {
		num uint32
		k   string
		v   Value
	}
	seen := make(map[string]int, n)
	var arrEntries []idxEntry
	var arrSeen map[uint32]int
	for i, k := range ks {
		if len(k) > 0 && k[0] >= '0' && k[0] <= '9' {
			if num, ok := arrayIndex(k); ok {
				if arrSeen == nil {
					arrSeen = make(map[uint32]int)
				}
				if pos, dup := arrSeen[num]; dup {
					arrEntries[pos].v = vs[i]
				} else {
					arrSeen[num] = len(arrEntries)
					arrEntries = append(arrEntries, idxEntry{num, k, vs[i]})
				}
				continue
			}
		}
		if pos, dup := seen[k]; dup {
			out.vals[pos] = vs[i]
		} else {
			seen[k] = len(out.keys)
			out.keys = append(out.keys, k)
			out.vals = append(out.vals, vs[i])
		}
	}
	if len(arrEntries) == 0 {
		return out
	}
	slices.SortFunc(arrEntries, func(a, b idxEntry) int {
		if a.num < b.num {
			return -1
		}
		if a.num > b.num {
			return 1
		}
		return 0
	})
	merged := newRecord(len(arrEntries) + len(out.keys))
	for _, e := range arrEntries {
		merged.keys = append(merged.keys, e.k)
		merged.vals = append(merged.vals, e.v)
	}
	merged.keys = append(merged.keys, out.keys...)
	merged.vals = append(merged.vals, out.vals...)
	return merged
}

// JsonStringify is JS's JSON.stringify of a JSON value.
func JsonStringify(v Value) Value {
	var b strings.Builder
	stringify(&b, v)
	return b.String()
}

func stringify(b *strings.Builder, v Value) {
	switch x := v.(type) {
	case bool:
		b.WriteString(strconv.FormatBool(x))
	case float64:
		switch {
		case math.IsNaN(x) || math.IsInf(x, 0):
			b.WriteString("null")
		case x == 0:
			b.WriteByte('0')
		default:
			writeJSFloat(b, x)
		}
	case int32:
		writeInt64(b, int64(x))
	case string:
		quoteTo(b, x)
	case []Value:
		b.WriteByte('[')
		for i, e := range x {
			if i > 0 {
				b.WriteByte(',')
			}
			stringify(b, e)
		}
		b.WriteByte(']')
	case RecordView:
		b.WriteByte('{')
		for i, k := range x.Keys() {
			if i > 0 {
				b.WriteByte(',')
			}
			quoteTo(b, k)
			b.WriteByte(':')
			stringify(b, x.At(i))
		}
		b.WriteByte('}')
	default:
		b.WriteString("null")
	}
}

// describeInput is what an issue says it got, as the JS runtime describes an
// input.
func describeInput(in Value) string {
	switch x := in.(type) {
	case *jsonNull:
		return "null"
	case float64:
		if math.IsNaN(x) || math.IsInf(x, 0) {
			return ShowNumber(x)
		}
		return "number"
	case int32:
		return "number"
	case string:
		return "string"
	case bool:
		return "boolean"
	case *big.Int:
		return "bigint"
	case []Value:
		return "an array"
	case RecordView, Constructed:
		return "an object"
	case Fn, Fn2, Fn3, DirectOp1, DirectOp2, Poly:
		return "function"
	}
	if in == Unit {
		return "undefined"
	}
	return "an object"
}

// An issue of decoding or encoding: where, relative to the value being
// decoded, and what.
type issue struct{ path, message string }

// under is the issues of a part of a value at `key`: an index or a label.
func under(key any, issues []issue) []issue {
	out := make([]issue, len(issues))
	for i, is := range issues {
		var at string
		switch k := key.(type) {
		case int:
			at = "[" + strconv.Itoa(k) + "]"
		default:
			at = k.(string)
		}
		switch {
		case is.path == "":
			out[i] = issue{at, is.message}
		case strings.HasPrefix(is.path, "["):
			out[i] = issue{at + is.path, is.message}
		default:
			out[i] = issue{at + "." + is.path, is.message}
		}
	}
	return out
}

var schemaErrorTag = Tag("Prelude.SchemaError.SchemaError")

// schemaErrorOf is the program's SchemaError of issues.
func schemaErrorOf(issues []issue) Value {
	out := make([]Value, len(issues))
	for i, is := range issues {
		path := is.path
		if path == "" {
			path = "(root)"
		}
		out[i] = Rec("message", is.message, "path", path)
	}
	return NewData(schemaErrorTag, out)
}

// hexDigit is the value of the hex digit at s[i], or -1.
func hexDigit(s string, i int) int {
	if i >= len(s) {
		return -1
	}
	switch c := s[i]; {
	case c >= '0' && c <= '9':
		return int(c - '0')
	case c >= 'a' && c <= 'f':
		return int(c-'a') + 10
	case c >= 'A' && c <= 'F':
		return int(c-'A') + 10
	}
	return -1
}

// jsString is JS's String() of a JSON value.
func jsString(v Value) string {
	switch x := v.(type) {
	case string:
		return x
	case float64:
		return formatNumber(x)
	case int32:
		return strconv.Itoa(int(x))
	case bool:
		return strconv.FormatBool(x)
	case []Value:
		parts := make([]string, len(x))
		for i, e := range x {
			if e != JsonNull && e != Unit {
				parts[i] = jsString(e)
			}
		}
		return strings.Join(parts, ",")
	case RecordView:
		return "[object Object]"
	}
	if v == Unit {
		return "undefined"
	}
	return "null"
}
