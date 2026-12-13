package flickrt

import (
	"math"
	"strconv"
	"strings"
)

// JsonReader is a streaming JSON reader used by compiled typed Schema JSON
// decoders. Every method returns ok == false without reporting an error message;
// on failure the compiled caller falls back to JsonParse + CodecDecodeResult to
// preserve exact V8 JSON diagnostics and Schema issue ordering.
type JsonReader struct {
	s string
	i int
}

// NewJsonReader constructs a JsonReader positioned at the start of s.
func NewJsonReader(s string) JsonReader { return JsonReader{s: s} }

// SkipSpace advances past JSON ASCII whitespace.
func (r *JsonReader) SkipSpace() {
	s, i := r.s, r.i
	for i < len(s) {
		c := s[i]
		if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
			i++
			continue
		}
		break
	}
	r.i = i
}

// EOF skips trailing JSON whitespace and reports whether the entire input was consumed.
func (r *JsonReader) EOF() bool {
	r.SkipSpace()
	return r.i == len(r.s)
}

// ConsumeByte skips whitespace and consumes c if it is the next byte.
func (r *JsonReader) ConsumeByte(c byte) bool {
	r.SkipSpace()
	if r.i < len(r.s) && r.s[r.i] == c {
		r.i++
		return true
	}
	return false
}

// PeekByte skips whitespace and returns the next byte, or 0 at EOF.
func (r *JsonReader) PeekByte() byte {
	r.SkipSpace()
	if r.i < len(r.s) {
		return r.s[r.i]
	}
	return 0
}

// ReadNull skips whitespace and consumes a JSON null literal.
func (r *JsonReader) ReadNull() bool {
	r.SkipSpace()
	if r.i+4 <= len(r.s) && r.s[r.i:r.i+4] == "null" {
		r.i += 4
		return true
	}
	return false
}

// ReadBool skips whitespace and consumes a JSON true or false literal.
func (r *JsonReader) ReadBool() (bool, bool) {
	r.SkipSpace()
	s, i := r.s, r.i
	if i+4 <= len(s) && s[i:i+4] == "true" {
		r.i = i + 4
		return true, true
	}
	if i+5 <= len(s) && s[i:i+5] == "false" {
		r.i = i + 5
		return false, true
	}
	return false, false
}

// ReadString skips whitespace and parses a JSON string (matching JsonParse's
// WTF-8 and surrogate decoding). Plain ASCII strings allocate nothing.
func (r *JsonReader) ReadString() (string, bool) {
	r.SkipSpace()
	s, i := r.s, r.i
	if i >= len(s) || s[i] != '"' {
		return "", false
	}
	start := i + 1
	i = start
	for i < len(s) {
		c := s[i]
		if c >= 0x20 && c < 0x80 && c != '"' && c != '\\' {
			i++
			continue
		}
		if c == '"' {
			r.i = i + 1
			return s[start:i], true
		}
		p := jsonParser{s: s, i: start - 1}
		v, ok := p.quoted()
		if !ok {
			return "", false
		}
		r.i = p.i
		return v, true
	}
	return "", false
}

func (r *JsonReader) readNumberAt(start int) (float64, bool) {
	s := r.s
	i := start
	if i >= len(s) {
		return 0, false
	}
	neg := false
	if s[i] == '-' {
		neg = true
		i++
	}
	var mant uint64
	intDigits := 0
	if i < len(s) && s[i] == '0' {
		i++
		if i < len(s) && s[i] >= '0' && s[i] <= '9' {
			return 0, false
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
			return 0, false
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
			return 0, false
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
			return 0, false
		}
	}
	if !hasExp && totalDigits <= 15 {
		r.i = i
		if mant == 0 {
			if neg {
				return math.Copysign(0, -1), true
			}
			return 0, true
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
	x, _ := strconv.ParseFloat(s[start:i], 64)
	if math.IsNaN(x) || math.IsInf(x, 0) {
		return 0, false
	}
	r.i = i
	return x, true
}

// ReadFloat64 skips whitespace and reads a finite JSON number as float64.
func (r *JsonReader) ReadFloat64() (float64, bool) {
	r.SkipSpace()
	return r.readNumberAt(r.i)
}

// ReadFloat32 skips whitespace and reads a finite JSON number representable as float32.
func (r *JsonReader) ReadFloat32() (float32, bool) {
	x, ok := r.ReadFloat64()
	if !ok || math.IsInf(float64(float32(x)), 0) {
		return 0, false
	}
	return float32(x), true
}

func (r *JsonReader) readIntRangeFloat(start int, lo, hi float64, rejectNegZero bool) (int64, bool) {
	x, ok := r.readNumberAt(start)
	if !ok || x != math.Trunc(x) || x < lo || x > hi || (rejectNegZero && x == 0 && math.Signbit(x)) {
		return 0, false
	}
	return int64(x), true
}

func (r *JsonReader) readIntRange(lo, hi int64, rejectNegZero bool) (int64, bool) {
	r.SkipSpace()
	s := r.s
	i := r.i
	if i >= len(s) {
		return 0, false
	}
	start := i
	neg := false
	if s[i] == '-' {
		neg = true
		i++
		if i >= len(s) {
			return 0, false
		}
	}
	c := s[i]
	if c == '0' {
		i++
		if i < len(s) {
			nc := s[i]
			if nc >= '0' && nc <= '9' {
				return 0, false
			}
			if nc == '.' || nc == 'e' || nc == 'E' {
				return r.readIntRangeFloat(start, float64(lo), float64(hi), rejectNegZero)
			}
		}
		if neg && rejectNegZero {
			return 0, false
		}
		r.i = i
		return 0, true
	}
	if c < '1' || c > '9' {
		return 0, false
	}
	var n int64
	digits := 0
	for i < len(s) {
		d := s[i]
		if d < '0' || d > '9' {
			break
		}
		if digits < 11 {
			n = n*10 + int64(d-'0')
		}
		digits++
		i++
	}
	if i < len(s) && (s[i] == '.' || s[i] == 'e' || s[i] == 'E') {
		return r.readIntRangeFloat(start, float64(lo), float64(hi), rejectNegZero)
	}
	if digits > 10 {
		return 0, false
	}
	if neg {
		n = -n
	}
	if n < lo || n > hi {
		return 0, false
	}
	r.i = i
	return n, true
}

// ReadInt32 skips whitespace and reads a JSON integer matching Schema.int.
func (r *JsonReader) ReadInt32() (int32, bool) {
	n, ok := r.readIntRange(math.MinInt32, math.MaxInt32, true)
	return int32(n), ok
}

// ReadInt8 skips whitespace and reads a JSON integer matching Schema.int8.
func (r *JsonReader) ReadInt8() (int8, bool) {
	n, ok := r.readIntRange(-128, 127, false)
	return int8(n), ok
}

// ReadInt16 skips whitespace and reads a JSON integer matching Schema.int16.
func (r *JsonReader) ReadInt16() (int16, bool) {
	n, ok := r.readIntRange(-32768, 32767, false)
	return int16(n), ok
}

// ReadUInt8 skips whitespace and reads a JSON integer matching Schema.uint8.
func (r *JsonReader) ReadUInt8() (uint8, bool) {
	n, ok := r.readIntRange(0, 255, false)
	return uint8(n), ok
}

// ReadUInt16 skips whitespace and reads a JSON integer matching Schema.uint16.
func (r *JsonReader) ReadUInt16() (uint16, bool) {
	n, ok := r.readIntRange(0, 65535, false)
	return uint16(n), ok
}

// ReadUInt32 skips whitespace and reads a JSON integer matching Schema.uint32.
func (r *JsonReader) ReadUInt32() (uint32, bool) {
	n, ok := r.readIntRange(0, math.MaxUint32, false)
	return uint32(n), ok
}

// ReadInt64String skips whitespace and reads a JSON string of digits matching Schema.int64.
func (r *JsonReader) ReadInt64String() (int64, bool) {
	text, ok := r.ReadString()
	if !ok || !isJsonDigits(text) {
		return 0, false
	}
	n, err := strconv.ParseInt(text, 10, 64)
	if err != nil {
		return 0, false
	}
	return n, true
}

// ReadUInt64String skips whitespace and reads a JSON string of digits matching Schema.uint64.
func (r *JsonReader) ReadUInt64String() (uint64, bool) {
	text, ok := r.ReadString()
	if !ok || !isJsonDigits(text) {
		return 0, false
	}
	n, err := strconv.ParseUint(text, 10, 64)
	if err != nil {
		return 0, false
	}
	return n, true
}

func isJsonDigits(s string) bool {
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

// JsonWriteString writes s as a JSON-quoted string to b.
func JsonWriteString(b *strings.Builder, s string) { quoteTo(b, s) }

// JsonWriteBool writes true or false to b.
func JsonWriteBool(b *strings.Builder, v bool) {
	if v {
		b.WriteString("true")
	} else {
		b.WriteString("false")
	}
}

// JsonWriteFloat64 writes finite x to b in JS number form; returns false for NaN or Inf.
func JsonWriteFloat64(b *strings.Builder, x float64) bool {
	if math.IsNaN(x) || math.IsInf(x, 0) {
		return false
	}
	writeJSFloat(b, x)
	return true
}

// JsonWriteFloat32 writes finite x to b in JS number form; returns false for NaN or Inf.
func JsonWriteFloat32(b *strings.Builder, x float32) bool {
	f := float64(x)
	if math.IsNaN(f) || math.IsInf(f, 0) {
		return false
	}
	writeJSFloat(b, f)
	return true
}

// JsonWriteInt32 writes n as a decimal JSON integer.
func JsonWriteInt32(b *strings.Builder, n int32) { writeInt64(b, int64(n)) }

// JsonWriteInt64 writes n as an unquoted decimal integer.
func JsonWriteInt64(b *strings.Builder, n int64) { writeInt64(b, n) }

// JsonWriteUint64 writes n as an unquoted unsigned decimal integer.
func JsonWriteUint64(b *strings.Builder, n uint64) { writeUint64(b, n) }

// JsonWriteInt64String writes n as a JSON-quoted decimal integer (Schema.int64 wire form).
func JsonWriteInt64String(b *strings.Builder, n int64) {
	b.WriteByte('"')
	writeInt64(b, n)
	b.WriteByte('"')
}

// JsonWriteUint64String writes n as a JSON-quoted decimal integer (Schema.uint64 wire form).
func JsonWriteUint64String(b *strings.Builder, n uint64) {
	b.WriteByte('"')
	writeUint64(b, n)
	b.WriteByte('"')
}

// JsonValFloat64 decodes an already-parsed JSON Value as a finite float64.
func JsonValFloat64(in Value) (float64, bool) {
	x, ok := jsonNum(in)
	if !ok || math.IsNaN(x) || math.IsInf(x, 0) {
		return 0, false
	}
	return x, true
}

// JsonValFloat32 decodes an already-parsed JSON Value as a finite float32.
func JsonValFloat32(in Value) (float32, bool) {
	x, ok := jsonNum(in)
	if !ok || math.IsNaN(x) || math.IsInf(x, 0) || math.IsInf(float64(float32(x)), 0) {
		return 0, false
	}
	return float32(x), true
}

// JsonValInt32 decodes an already-parsed JSON Value matching Schema.int.
func JsonValInt32(in Value) (int32, bool) {
	x, ok := jsonNum(in)
	if !ok || x != math.Trunc(x) || x < math.MinInt32 || x > math.MaxInt32 || (x == 0 && math.Signbit(x)) {
		return 0, false
	}
	return int32(x), true
}

// JsonValInt8 decodes an already-parsed JSON Value matching Schema.int8.
func JsonValInt8(in Value) (int8, bool) {
	x, ok := jsonNum(in)
	if !ok || x != math.Trunc(x) || x < -128 || x > 127 {
		return 0, false
	}
	return int8(x), true
}

// JsonValInt16 decodes an already-parsed JSON Value matching Schema.int16.
func JsonValInt16(in Value) (int16, bool) {
	x, ok := jsonNum(in)
	if !ok || x != math.Trunc(x) || x < -32768 || x > 32767 {
		return 0, false
	}
	return int16(x), true
}

// JsonValUInt8 decodes an already-parsed JSON Value matching Schema.uint8.
func JsonValUInt8(in Value) (uint8, bool) {
	x, ok := jsonNum(in)
	if !ok || x != math.Trunc(x) || x < 0 || x > 255 {
		return 0, false
	}
	return uint8(x), true
}

// JsonValUInt16 decodes an already-parsed JSON Value matching Schema.uint16.
func JsonValUInt16(in Value) (uint16, bool) {
	x, ok := jsonNum(in)
	if !ok || x != math.Trunc(x) || x < 0 || x > 65535 {
		return 0, false
	}
	return uint16(x), true
}

// JsonValUInt32 decodes an already-parsed JSON Value matching Schema.uint32.
func JsonValUInt32(in Value) (uint32, bool) {
	x, ok := jsonNum(in)
	if !ok || x != math.Trunc(x) || x < 0 || x > math.MaxUint32 {
		return 0, false
	}
	return uint32(x), true
}

// JsonValInt64 decodes an already-parsed JSON Value matching Schema.int64.
func JsonValInt64(in Value) (int64, bool) {
	text, ok := in.(string)
	if !ok || !isJsonDigits(text) {
		return 0, false
	}
	n, err := strconv.ParseInt(text, 10, 64)
	if err != nil {
		return 0, false
	}
	return n, true
}

// JsonValUInt64 decodes an already-parsed JSON Value matching Schema.uint64.
func JsonValUInt64(in Value) (uint64, bool) {
	text, ok := in.(string)
	if !ok || !isJsonDigits(text) {
		return 0, false
	}
	n, err := strconv.ParseUint(text, 10, 64)
	if err != nil {
		return 0, false
	}
	return n, true
}

// JsonValString decodes an already-parsed JSON Value matching Schema.string.
func JsonValString(in Value) (string, bool) {
	s, ok := in.(string)
	return s, ok
}

// JsonValBool decodes an already-parsed JSON Value matching Schema.bool.
func JsonValBool(in Value) (bool, bool) {
	b, ok := in.(bool)
	return b, ok
}

// JsonValUnit decodes an already-parsed JSON Value matching Schema.unit.
func JsonValUnit(in Value) bool { return in == JsonNull }

func jsonNum(in Value) (float64, bool) {
	switch x := in.(type) {
	case float64:
		return x, true
	case int32:
		return float64(x), true
	}
	return 0, false
}
