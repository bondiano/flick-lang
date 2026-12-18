package flickrt

import (
	"math"
	"math/big"
	"strconv"
	"strings"
)

const flnHexDigits = "0123456789abcdef"

// SchemaFlnEncodeText encodes `v` under `s` directly into canonical
// single-line FLN text, bypassing intermediate `Fln.Value` AST allocation
// while preserving identical formatting and `SchemaError` reporting.
func SchemaFlnEncodeText(fb *Fiber, s, v Value) Value {
	var b strings.Builder
	issues, nonFiniteUnknown := writeFlnSchema(fb, &b, sch(s), v)
	if nonFiniteUnknown {
		return Err(schemaErrorOf(fail("non-finite float has no FLN representation")))
	}
	if issues != nil {
		return Err(schemaErrorOf(issues))
	}
	return Ok(b.String())
}

func writeFlnEscapedString(b *strings.Builder, s string) {
	b.WriteByte('"')
	seg := 0
	n := len(s)
	for i := 0; i < n; i++ {
		c := s[i]
		if c >= 32 && c != '"' && c != '\\' && c != 127 {
			continue
		}
		if seg < i {
			b.WriteString(s[seg:i])
		}
		switch c {
		case '\\':
			b.WriteString(`\\`)
		case '"':
			b.WriteString(`\"`)
		case '\n':
			b.WriteString(`\n`)
		case '\r':
			b.WriteString(`\r`)
		case '\t':
			b.WriteString(`\t`)
		case 0:
			if i+1 < n && s[i+1] >= '0' && s[i+1] <= '9' {
				b.WriteString(`\u{0}`)
			} else {
				b.WriteString(`\0`)
			}
		default:
			b.WriteString(`\u{`)
			if c >= 16 {
				b.WriteByte(flnHexDigits[c>>4])
			}
			b.WriteByte(flnHexDigits[c&0x0F])
			b.WriteByte('}')
		}
		seg = i + 1
	}
	if seg < n {
		b.WriteString(s[seg:])
	}
	b.WriteByte('"')
}

func writeFlnFloat(b *strings.Builder, x float64, suffix string) {
	base := ShowNumber(x)
	b.WriteString(base)
	hasDotOrExp := false
	for i := 0; i < len(base); i++ {
		if base[i] == '.' || base[i] == 'e' || base[i] == 'E' {
			hasDotOrExp = true
			break
		}
	}
	if !hasDotOrExp {
		b.WriteString(".0")
	}
	if suffix != "" {
		b.WriteString(suffix)
	}
}

func schemaArgNeedsParens(s *Schema, v Value) bool {
	s = s.resolved()
	switch s.kind {
	case kindInt:
		return v.(int32) < 0
	case kindInt8:
		return v.(int8) < 0
	case kindInt16:
		return v.(int16) < 0
	case kindInt64:
		return v.(int64) < 0
	case kindBigint:
		return v.(*big.Int).Sign() < 0
	case kindNumber:
		return v.(float64) < 0
	case kindFloat32:
		return v.(float32) < 0
	case kindOption:
		return IsSome(v)
	case kindResult:
		return true
	case kindAdt:
		return len(fieldsIn(v)) > 0
	case kindRefined:
		return schemaArgNeedsParens(s.item, v)
	case kindCustom:
		if e, ok := s.jsonOf().(*enumCodec); ok {
			if e.adt != nil {
				return false
			}
			return schemaArgNeedsParens(e.schema, v)
		}
		return false
	case kindUnknown:
		return flnValueNeedsParens(v)
	default:
		return false
	}
}

func writeFlnSchema(fb *Fiber, b *strings.Builder, s *Schema, v Value) ([]issue, bool) {
	s = s.resolved()
	var numBuf [32]byte
	switch s.kind {
	case kindUnit:
		b.WriteString("()")
		return nil, false
	case kindBool:
		if v.(bool) {
			b.WriteString("true")
		} else {
			b.WriteString("false")
		}
		return nil, false
	case kindString:
		writeFlnEscapedString(b, v.(string))
		return nil, false
	case kindInt:
		b.Write(strconv.AppendInt(numBuf[:0], int64(v.(int32)), 10))
		return nil, false
	case kindInt8:
		b.Write(strconv.AppendInt(numBuf[:0], int64(v.(int8)), 10))
		b.WriteString("i8")
		return nil, false
	case kindInt16:
		b.Write(strconv.AppendInt(numBuf[:0], int64(v.(int16)), 10))
		b.WriteString("i16")
		return nil, false
	case kindInt64:
		b.Write(strconv.AppendInt(numBuf[:0], v.(int64), 10))
		b.WriteString("i64")
		return nil, false
	case kindUInt8:
		b.Write(strconv.AppendUint(numBuf[:0], uint64(v.(uint8)), 10))
		b.WriteString("u8")
		return nil, false
	case kindUInt16:
		b.Write(strconv.AppendUint(numBuf[:0], uint64(v.(uint16)), 10))
		b.WriteString("u16")
		return nil, false
	case kindUInt32:
		b.Write(strconv.AppendUint(numBuf[:0], uint64(v.(uint32)), 10))
		b.WriteString("u32")
		return nil, false
	case kindUInt64:
		b.Write(strconv.AppendUint(numBuf[:0], v.(uint64), 10))
		b.WriteString("u64")
		return nil, false
	case kindBigint:
		x := v.(*big.Int)
		if x.IsInt64() {
			b.Write(strconv.AppendInt(numBuf[:0], x.Int64(), 10))
		} else {
			b.WriteString(x.String())
		}
		b.WriteByte('n')
		return nil, false
	case kindNumber:
		x := v.(float64)
		if math.IsNaN(x) || math.IsInf(x, 0) {
			return fail(ShowNumber(x) + " has no FLN form"), false
		}
		writeFlnFloat(b, x, "")
		return nil, false
	case kindFloat32:
		x := float64(v.(float32))
		if math.IsNaN(x) || math.IsInf(x, 0) {
			return fail(ShowNumber(x) + " has no FLN form"), false
		}
		writeFlnFloat(b, x, "f32")
		return nil, false
	case kindNever:
		return fail("expected nothing (Never)"), false
	case kindUnknown:
		if !writeFlnValue(b, v) {
			return nil, true
		}
		return nil, false
	case kindRedacted:
		return fail("a Redacted value has no FLN form without an explicit policy"), false
	case kindList:
		xs := List(v)
		b.WriteByte('[')
		item := s.item.resolved()
		if item.kind == kindString {
			for i, x := range xs {
				if i > 0 {
					b.WriteString(", ")
				}
				writeFlnEscapedString(b, x.(string))
			}
		} else {
			for i, x := range xs {
				if i > 0 {
					b.WriteString(", ")
				}
				if issues, nf := writeFlnSchema(fb, b, item, x); issues != nil || nf {
					if nf {
						return nil, true
					}
					return under(i, issues), false
				}
			}
		}
		b.WriteByte(']')
		return nil, false
	case kindTuple:
		xs := List(v)
		b.WriteByte('(')
		for i, item := range s.items {
			if i > 0 {
				b.WriteString(", ")
			}
			if issues, nf := writeFlnSchema(fb, b, item, xs[i]); issues != nil || nf {
				if nf {
					return nil, true
				}
				return under(i, issues), false
			}
		}
		if len(s.items) == 1 {
			b.WriteByte(',')
		}
		b.WriteByte(')')
		return nil, false
	case kindOption:
		if !IsSome(v) {
			b.WriteString("None")
			return nil, false
		}
		inner := UnwrapSome(v)
		b.WriteString("Some ")
		parens := schemaArgNeedsParens(s.item, inner)
		if parens {
			b.WriteByte('(')
		}
		if issues, nf := writeFlnSchema(fb, b, s.item, inner); issues != nil || nf {
			return issues, nf
		}
		if parens {
			b.WriteByte(')')
		}
		return nil, false
	case kindResult:
		var item *Schema
		var key string
		if isOk(v) {
			b.WriteString("Ok ")
			item = s.items[1]
			key = "ok"
		} else {
			b.WriteString("Err ")
			item = s.items[0]
			key = "err"
		}
		inner := value(v)
		parens := schemaArgNeedsParens(item, inner)
		if parens {
			b.WriteByte('(')
		}
		if issues, nf := writeFlnSchema(fb, b, item, inner); issues != nil || nf {
			if nf {
				return nil, true
			}
			return under(key, issues), false
		}
		if parens {
			b.WriteByte(')')
		}
		return nil, false
	case kindRecord:
		if len(s.labels) == 0 {
			b.WriteString("{}")
			return nil, false
		}
		r := AsRecord(v)
		keys := r.Keys()
		sameOrder := len(keys) == len(s.labels)
		if sameOrder {
			for i, l := range s.labels {
				if keys[i] != l {
					sameOrder = false
					break
				}
			}
		}
		b.WriteString("{ ")
		for i, l := range s.labels {
			if i > 0 {
				b.WriteString("; ")
			}
			b.WriteString(l)
			b.WriteString(" = ")
			var fv Value
			if sameOrder {
				fv = r.At(i)
			} else {
				fv = r.Get(l)
			}
			if issues, nf := writeFlnSchema(fb, b, s.items[i], fv); issues != nil || nf {
				if nf {
					return nil, true
				}
				return under(l, issues), false
			}
		}
		b.WriteString(" }")
		return nil, false
	case kindAdt:
		tag, fields := tagName(v), fieldsIn(v)
		for at, variant := range s.variants {
			if variant.Tag != tag {
				continue
			}
			b.WriteString(variant.Name)
			for i, fs := range s.fields[at][1:] {
				b.WriteByte(' ')
				parens := schemaArgNeedsParens(fs, fields[i])
				if parens {
					b.WriteByte('(')
				}
				if issues, nf := writeFlnSchema(fb, b, fs, fields[i]); issues != nil || nf {
					if nf {
						return nil, true
					}
					return under("_"+strconv.Itoa(i), issues), false
				}
				if parens {
					b.WriteByte(')')
				}
			}
			return nil, false
		}
		return fail("expected a variant"), false
	case kindRefined:
		if issues := s.refine(fb, v); issues != nil {
			return issues, false
		}
		return writeFlnSchema(fb, b, s.item, v)
	case kindCustom:
		if e, ok := s.jsonOf().(*enumCodec); ok {
			i := e.index(v)
			if i < 0 {
				return fail("expected an enum value"), false
			}
			if e.adt != nil {
				b.WriteString(e.adt.variants[i].Name)
				return nil, false
			}
			return writeFlnSchema(fb, b, e.schema, v)
		}
		return fail("schema has no canonical FLN form"), false
	}
	return fail("schema has no canonical FLN form"), false
}

func flnSuffixSpell(opt Value) string {
	switch flnSuffixTag(opt) {
	case flnSufI8Tag:
		return "i8"
	case flnSufI16Tag:
		return "i16"
	case flnSufI32Tag:
		return "i32"
	case flnSufI64Tag:
		return "i64"
	case flnSufU8Tag:
		return "u8"
	case flnSufU16Tag:
		return "u16"
	case flnSufU32Tag:
		return "u32"
	case flnSufU64Tag:
		return "u64"
	case flnSufF32Tag:
		return "f32"
	default:
		return ""
	}
}

func flnValueNeedsParens(v Value) bool {
	c, ok := v.(Constructed)
	if !ok {
		return false
	}
	switch c.TagName() {
	case flnIntTag, flnBigIntTag:
		return c.Fields()[0].(*big.Int).Sign() < 0
	case flnFloatTag:
		return c.Fields()[0].(float64) < 0
	case flnConstructorTag:
		return len(List(c.Fields()[2])) > 0
	default:
		return false
	}
}

func writeFlnValue(b *strings.Builder, v Value) bool {
	c, ok := v.(Constructed)
	if !ok {
		return false
	}
	fs := c.Fields()
	switch c.TagName() {
	case flnUnitTag:
		b.WriteString("()")
		return true
	case flnBoolTag:
		if fs[0].(bool) {
			b.WriteString("true")
		} else {
			b.WriteString("false")
		}
		return true
	case flnIntTag:
		b.WriteString(fs[0].(*big.Int).String())
		b.WriteString(flnSuffixSpell(fs[1]))
		return true
	case flnBigIntTag:
		b.WriteString(fs[0].(*big.Int).String())
		b.WriteByte('n')
		return true
	case flnFloatTag:
		x := fs[0].(float64)
		if math.IsNaN(x) || math.IsInf(x, 0) {
			return false
		}
		writeFlnFloat(b, x, flnSuffixSpell(fs[1]))
		return true
	case flnStringTag:
		writeFlnEscapedString(b, fs[0].(string))
		return true
	case flnTupleTag:
		xs := List(fs[0])
		b.WriteByte('(')
		for i, x := range xs {
			if i > 0 {
				b.WriteString(", ")
			}
			if !writeFlnValue(b, x) {
				return false
			}
		}
		if len(xs) == 1 {
			b.WriteByte(',')
		}
		b.WriteByte(')')
		return true
	case flnListTag:
		xs := List(fs[0])
		b.WriteByte('[')
		for i, x := range xs {
			if i > 0 {
				b.WriteString(", ")
			}
			if !writeFlnValue(b, x) {
				return false
			}
		}
		b.WriteByte(']')
		return true
	case flnRecordTag:
		pairs := List(fs[0])
		if len(pairs) == 0 {
			b.WriteString("{}")
			return true
		}
		b.WriteString("{ ")
		for i, p := range pairs {
			if i > 0 {
				b.WriteString("; ")
			}
			kv := List(p)
			b.WriteString(kv[0].(string))
			b.WriteString(" = ")
			if !writeFlnValue(b, kv[1]) {
				return false
			}
		}
		b.WriteString(" }")
		return true
	case flnConstructorTag:
		path := List(fs[0])
		for _, seg := range path {
			b.WriteString(seg.(string))
			b.WriteByte('.')
		}
		b.WriteString(fs[1].(string))
		for _, arg := range List(fs[2]) {
			b.WriteByte(' ')
			parens := flnValueNeedsParens(arg)
			if parens {
				b.WriteByte('(')
			}
			if !writeFlnValue(b, arg) {
				return false
			}
			if parens {
				b.WriteByte(')')
			}
		}
		return true
	default:
		return false
	}
}
