package flickrt

import (
	"math"
	"math/big"
	"strconv"
	"strings"
	"sync"
)

type lazyWireTarget struct {
	once sync.Once
	c    codec
	w    *wire
}

type wire struct {
	s           *Schema
	item        codec
	itemW       *wire
	items       []codec
	itemsW      []*wire
	keyIndex    map[string]int
	keyToLabel  []int
	keyPrefixes []string
	adtFields   [][]codec
	adtFieldsW  [][]*wire
	adtKeyIdx   []map[string]int
	adtTagIdx   map[string]int
	adtOwnIdx   map[string]int
	adtPrefixes [][]string
	lazy        *lazyWireTarget
	typedWrite  func(*strings.Builder, Value) bool
}

func buildWire(s *Schema) *wire {
	w := &wire{s: s}
	switch s.kind {
	case kindLazy:
		w.lazy = &lazyWireTarget{}
	case kindList, kindOption, kindRefined:
		c := s.item.jsonOf()
		w.item = c
		w.itemW, _ = c.(*wire)
	case kindTuple, kindResult:
		w.items = make([]codec, len(s.items))
		w.itemsW = make([]*wire, len(s.items))
		for i, item := range s.items {
			c := item.jsonOf()
			w.items[i] = c
			w.itemsW[i], _ = c.(*wire)
		}
	case kindRecord:
		n := len(s.items)
		w.items = make([]codec, n)
		w.itemsW = make([]*wire, n)
		for i, item := range s.items {
			c := item.jsonOf()
			w.items[i] = c
			w.itemsW[i], _ = c.(*wire)
		}
		if n > 4 {
			w.keyIndex = make(map[string]int, n)
			for i, l := range s.labels {
				w.keyIndex[l] = i
			}
		}
		if s.pos != nil {
			w.keyToLabel = make([]int, n)
			for orig, at := range s.pos {
				w.keyToLabel[at] = orig
			}
		}
		if len(s.keys) > 0 {
			w.keyPrefixes = make([]string, len(s.keys))
			for i, k := range s.keys {
				if i == 0 {
					w.keyPrefixes[i] = "{" + QuoteJSON(k) + ":"
				} else {
					w.keyPrefixes[i] = "," + QuoteJSON(k) + ":"
				}
			}
		}
	case kindAdt:
		nv := len(s.variants)
		w.adtFields = make([][]codec, nv)
		w.adtFieldsW = make([][]*wire, nv)
		w.adtKeyIdx = make([]map[string]int, nv)
		w.adtPrefixes = make([][]string, nv)
		if nv > 4 {
			w.adtTagIdx = make(map[string]int, nv)
			w.adtOwnIdx = make(map[string]int, nv)
		}
		for at, v := range s.variants {
			if w.adtTagIdx != nil {
				w.adtTagIdx[v.Name] = at
				w.adtOwnIdx[v.Tag] = at
			}
			fSchemas := s.fields[at]
			cs := make([]codec, len(fSchemas))
			ws := make([]*wire, len(fSchemas))
			for i := 1; i < len(fSchemas); i++ {
				c := fSchemas[i].jsonOf()
				cs[i] = c
				ws[i], _ = c.(*wire)
			}
			w.adtFields[at] = cs
			w.adtFieldsW[at] = ws
			wKeys := s.wireKeys[at]
			if len(wKeys) > 4 {
				km := make(map[string]int, len(wKeys))
				for i, k := range wKeys {
					km[k] = i
				}
				w.adtKeyIdx[at] = km
			}
			prefixes := make([]string, len(wKeys))
			prefixes[0] = `{"_tag":` + QuoteJSON(v.Name)
			for i := 1; i < len(wKeys); i++ {
				prefixes[i] = "," + QuoteJSON(wKeys[i]) + ":"
			}
			w.adtPrefixes[at] = prefixes
		}
	}
	return w
}

func (w *wire) lazyResolved() (codec, *wire) {
	l := w.lazy
	l.once.Do(func() {
		c := w.s.resolved().jsonOf()
		l.c = c
		l.w, _ = c.(*wire)
	})
	return l.c, l.w
}

// SchemaJsonCodecTyped returns a canonical JSON codec for `s` whose streaming
// writer fast-paths closed typed Go values via `write`.
func SchemaJsonCodecTyped(s Value, write func(*strings.Builder, Value) bool) Value {
	c := sch(s).jsonOf()
	w, ok := c.(*wire)
	if !ok {
		return c
	}
	out := *w
	out.typedWrite = write
	return &out
}

func fail(message string) []issue { return []issue{{"", message}} }

func expected(what string, in Value) []issue {
	return fail("expected " + what + ", got " + describeInput(in))
}

const redactedRefusal = "a Redacted value has no JSON form without an explicit policy"

var (
	resultOkKeys  = []string{"ok"}
	resultErrKeys = []string{"err"}
)

func number(in Value) (float64, bool) {
	switch x := in.(type) {
	case float64:
		return x, true
	case int32:
		return float64(x), true
	}
	return 0, false
}

func (w *wire) accepts(in Value) bool {
	s := w.s
	if s.kind == kindLazy {
		c, _ := w.lazyResolved()
		return c.accepts(in)
	}
	switch s.kind {
	case kindRefined:
		return w.item.accepts(in)
	case kindNumber, kindInt, kindInt8, kindInt16, kindUInt8, kindUInt16, kindUInt32, kindFloat32:
		_, ok := number(in)
		return ok
	case kindString, kindBigint, kindInt64, kindUInt64:
		_, ok := in.(string)
		return ok
	case kindBool:
		_, ok := in.(bool)
		return ok
	case kindUnit:
		return in == JsonNull
	case kindNever:
		return false
	case kindList, kindTuple:
		_, ok := in.([]Value)
		return ok
	case kindRecord, kindAdt, kindResult:
		_, ok := in.(RecordView)
		return ok
	case kindOption:
		return in == JsonNull || w.item.accepts(in)
	case kindCustom:
		return s.jsonOf().accepts(in)
	}
	return true
}

func (w *wire) decode(fb *Fiber, in Value) (Value, []issue) {
	s := w.s
	if s.kind == kindLazy {
		c, _ := w.lazyResolved()
		return c.decode(fb, in)
	}
	switch s.kind {
	case kindRefined:
		v, issues := w.item.decode(fb, in)
		if issues == nil {
			issues = s.refine(fb, v)
		}
		return v, issues
	case kindNumber:
		x, ok := number(in)
		if !ok || math.IsNaN(x) || math.IsInf(x, 0) {
			return nil, expected("a finite number", in)
		}
		return x, nil
	case kindInt:
		x, ok := number(in)
		if !ok {
			return nil, expected("an Int", in)
		}
		if x != math.Trunc(x) || x < math.MinInt32 || x > math.MaxInt32 || x == 0 && math.Signbit(x) {
			return nil, fail("expected an Int, an integer from -2147483648 to 2147483647")
		}
		return int32(x), nil
	case kindInt8:
		x, ok := number(in)
		if !ok {
			return nil, expected("an Int8", in)
		}
		if x != math.Trunc(x) || x < -128 || x > 127 {
			return nil, fail("expected an Int8, an integer from -128 to 127")
		}
		return int8(x), nil
	case kindInt16:
		x, ok := number(in)
		if !ok {
			return nil, expected("an Int16", in)
		}
		if x != math.Trunc(x) || x < -32768 || x > 32767 {
			return nil, fail("expected an Int16, an integer from -32768 to 32767")
		}
		return int16(x), nil
	case kindInt64:
		text, ok := in.(string)
		if !ok {
			return nil, expected("a string of digits", in)
		}
		if !isDigitsString(text) {
			return nil, fail("expected a string of digits")
		}
		n, err := strconv.ParseInt(text, 10, 64)
		if err != nil {
			return nil, fail("expected an Int64, an integer from -9223372036854775808 to 9223372036854775807")
		}
		return n, nil
	case kindUInt8:
		x, ok := number(in)
		if !ok {
			return nil, expected("a UInt8", in)
		}
		if x != math.Trunc(x) || x < 0 || x > 255 {
			return nil, fail("expected a UInt8, an integer from 0 to 255")
		}
		return uint8(x), nil
	case kindUInt16:
		x, ok := number(in)
		if !ok {
			return nil, expected("a UInt16", in)
		}
		if x != math.Trunc(x) || x < 0 || x > 65535 {
			return nil, fail("expected a UInt16, an integer from 0 to 65535")
		}
		return uint16(x), nil
	case kindUInt32:
		x, ok := number(in)
		if !ok {
			return nil, expected("a UInt32", in)
		}
		if x != math.Trunc(x) || x < 0 || x > math.MaxUint32 {
			return nil, fail("expected a UInt32, an integer from 0 to 4294967295")
		}
		return uint32(x), nil
	case kindUInt64:
		text, ok := in.(string)
		if !ok {
			return nil, expected("a string of digits", in)
		}
		if !isDigitsString(text) {
			return nil, fail("expected a string of digits")
		}
		n, err := strconv.ParseUint(text, 10, 64)
		if err != nil {
			return nil, fail("expected a UInt64, an integer from 0 to 18446744073709551615")
		}
		return n, nil
	case kindFloat32:
		x, ok := number(in)
		if !ok || math.IsNaN(x) || math.IsInf(x, 0) || math.IsInf(float64(float32(x)), 0) {
			return nil, expected("a finite Float32", in)
		}
		return float32(x), nil
	case kindString:
		if _, ok := in.(string); !ok {
			return nil, expected("a string", in)
		}
		return in, nil
	case kindBool:
		if _, ok := in.(bool); !ok {
			return nil, expected("a boolean", in)
		}
		return in, nil
	case kindBigint:
		text, ok := in.(string)
		if !ok {
			return nil, expected("a string of digits", in)
		}
		if !isDigitsString(text) {
			return nil, fail("expected a string of digits")
		}
		n, _ := new(big.Int).SetString(text, 10)
		return n, nil
	case kindUnit:
		if in != JsonNull {
			return nil, expected("null", in)
		}
		return Unit, nil
	case kindNever:
		return nil, expected("nothing (Never)", in)
	case kindUnknown:
		return in, nil
	case kindRedacted:
		return nil, fail(redactedRefusal)
	case kindCustom:
		return s.jsonOf().decode(fb, in)
	case kindList:
		xs, ok := in.([]Value)
		if !ok {
			return nil, expected("an array", in)
		}
		item := w.item
		if iw := w.itemW; iw != nil && iw.s.kind == kindLazy {
			item, _ = iw.lazyResolved()
		}
		out := make([]Value, len(xs))
		for i, x := range xs {
			v, issues := item.decode(fb, x)
			if issues != nil {
				return nil, under(i, issues)
			}
			out[i] = v
		}
		return out, nil
	case kindTuple:
		xs, ok := in.([]Value)
		if !ok {
			return nil, expected("an array", in)
		}
		out := make([]Value, len(w.items))
		for i, item := range w.items {
			if i >= len(xs) {
				return nil, under(i, fail("a missing key"))
			}
			v, issues := item.decode(fb, xs[i])
			if issues != nil {
				return nil, under(i, issues)
			}
			out[i] = v
		}
		if len(xs) > len(w.items) {
			return nil, under(len(w.items), fail("an unknown key"))
		}
		return out, nil
	case kindOption:
		if in == JsonNull {
			return None, nil
		}
		item := w.item
		if !item.accepts(in) {
			return nil, expected("Union", in)
		}
		v, issues := item.decode(fb, in)
		if issues != nil {
			return nil, issues
		}
		return Some(v), nil
	case kindResult:
		obj, ok := in.(RecordView)
		if !ok {
			return nil, expected("an object with `ok` or `err`", in)
		}
		okField, okIssues := objectCodecs(fb, obj, resultOkKeys, w.items[1:2], nil)
		if okIssues == nil {
			return Ok(okField[0]), nil
		}
		err, errIssues := objectCodecs(fb, obj, resultErrKeys, w.items[0:1], nil)
		if errIssues == nil {
			return Err(err[0]), nil
		}
		return nil, append(okIssues, errIssues...)
	case kindRecord:
		obj, ok := in.(RecordView)
		if !ok {
			return nil, expected("an object", in)
		}
		fields, issues := objectCodecs(fb, obj, s.labels, w.items, w.keyIndex)
		if issues != nil {
			return nil, issues
		}
		return shaped(s.keys, s.pos, fields), nil
	case kindAdt:
		obj, ok := in.(RecordView)
		if !ok {
			return nil, expected("an object with a `_tag`", in)
		}
		name, _ := recordField(obj, "_tag").(string)
		at := -1
		if w.adtTagIdx != nil {
			if idx, ok := w.adtTagIdx[name]; ok {
				at = idx
			}
		} else {
			for i, v := range s.variants {
				if v.Name == name {
					at = i
					break
				}
			}
		}
		if at >= 0 {
			fields, issues := objectCodecs(fb, obj, s.wireKeys[at], w.adtFields[at], w.adtKeyIdx[at])
			if issues != nil {
				return nil, issues
			}
			return Construct(s.variants[at].Tag, fields[1:]...), nil
		}
		names := ""
		for i, v := range s.variants {
			if i > 0 {
				names += ", "
			}
			names += v.Name
		}
		return nil, under("_tag", fail("expected one of "+names))
	}
	panic(Defect{"a schema of no kind"})
}

func recordField(r RecordView, k string) Value {
	if v, ok := r.Lookup(k); ok {
		return v
	}
	return nil
}

// object decodes the fields `keys` of a JSON object: a key it does not
// know comes first, then a missing one, then each field in order. A nil
// schema takes the value as it is.
func object(fb *Fiber, obj RecordView, keys []string, schemas []*Schema) ([]Value, []issue) {
	var stackCodecs [16]codec
	var codecs []codec
	if len(schemas) <= len(stackCodecs) {
		codecs = stackCodecs[:len(schemas)]
	} else {
		codecs = make([]codec, len(schemas))
	}
	for i, s := range schemas {
		if s != nil {
			codecs[i] = s.jsonOf()
		}
	}
	return objectCodecs(fb, obj, keys, codecs, nil)
}

func lookupKey(k string, hint int, keys []string, keyIdx map[string]int) int {
	if hint < len(keys) && keys[hint] == k {
		return hint
	}
	if keyIdx != nil {
		if idx, ok := keyIdx[k]; ok {
			return idx
		}
		return -1
	}
	for i, want := range keys {
		if want == k {
			return i
		}
	}
	return -1
}

// objectCodecs decodes the fields `keys` of `obj` in a single key-matching pass,
// reporting an unknown key first, then a missing key, then the first field issue
// in `keys` order.
func objectCodecs(fb *Fiber, obj RecordView, keys []string, codecs []codec, keyIdx map[string]int) ([]Value, []issue) {
	n := len(keys)
	var rawBuf [16]Value
	var seenBuf [16]bool
	var raw []Value
	var seen []bool
	if n <= len(rawBuf) {
		raw = rawBuf[:n]
		seen = seenBuf[:n]
	} else {
		raw = make([]Value, n)
		seen = make([]bool, n)
	}
	found := 0
	if rec, ok := obj.(*Record); ok {
		for j, k := range rec.keys {
			idx := lookupKey(k, j, keys, keyIdx)
			if idx < 0 {
				return nil, under(k, fail("an unknown key"))
			}
			raw[idx] = rec.vals[j]
			if !seen[idx] {
				seen[idx] = true
				found++
			}
		}
	} else {
		for j, k := range obj.Keys() {
			idx := lookupKey(k, j, keys, keyIdx)
			if idx < 0 {
				return nil, under(k, fail("an unknown key"))
			}
			raw[idx] = obj.At(j)
			if !seen[idx] {
				seen[idx] = true
				found++
			}
		}
	}
	if found < n {
		for i := range n {
			if !seen[i] {
				return nil, under(keys[i], fail("a missing key"))
			}
		}
	}
	out := make([]Value, n)
	for i := range n {
		if codecs[i] == nil {
			out[i] = raw[i]
			continue
		}
		x, issues := codecs[i].decode(fb, raw[i])
		if issues != nil {
			return nil, under(keys[i], issues)
		}
		out[i] = x
	}
	return out, nil
}

func (w *wire) encode(fb *Fiber, v Value) (Value, []issue) {
	s := w.s
	if s.kind == kindLazy {
		c, _ := w.lazyResolved()
		return c.encode(fb, v)
	}
	switch s.kind {
	case kindRefined:
		if issues := s.refine(fb, v); issues != nil {
			return nil, issues
		}
		return w.item.encode(fb, v)
	case kindNumber:
		x := v.(float64)
		if math.IsNaN(x) || math.IsInf(x, 0) {
			return nil, fail(ShowNumber(x) + " has no JSON form")
		}
		return x, nil
	case kindInt:
		return float64(v.(int32)), nil
	case kindInt8:
		return float64(v.(int8)), nil
	case kindInt16:
		return float64(v.(int16)), nil
	case kindInt64:
		return strconv.FormatInt(v.(int64), 10), nil
	case kindUInt8:
		return float64(v.(uint8)), nil
	case kindUInt16:
		return float64(v.(uint16)), nil
	case kindUInt32:
		return float64(v.(uint32)), nil
	case kindUInt64:
		return strconv.FormatUint(v.(uint64), 10), nil
	case kindFloat32:
		x := float64(v.(float32))
		if math.IsNaN(x) || math.IsInf(x, 0) {
			return nil, fail(ShowNumber(x) + " has no JSON form")
		}
		return x, nil
	case kindBigint:
		return v.(*big.Int).String(), nil
	case kindUnit:
		return JsonNull, nil
	case kindNever:
		return nil, expected("nothing (Never)", v)
	case kindRedacted:
		return nil, fail(redactedRefusal)
	case kindCustom:
		return s.jsonOf().encode(fb, v)
	case kindString, kindBool, kindUnknown:
		return v, nil
	case kindList:
		xs := List(v)
		item := w.item
		if iw := w.itemW; iw != nil && iw.s.kind == kindLazy {
			item, _ = iw.lazyResolved()
		}
		out := make([]Value, len(xs))
		for i, x := range xs {
			e, issues := item.encode(fb, x)
			if issues != nil {
				return nil, under(i, issues)
			}
			out[i] = e
		}
		return out, nil
	case kindTuple:
		xs := List(v)
		out := make([]Value, len(xs))
		for i, x := range xs {
			e, issues := w.items[i].encode(fb, x)
			if issues != nil {
				return nil, under(i, issues)
			}
			out[i] = e
		}
		return out, nil
	case kindOption:
		if !IsSome(v) {
			return JsonNull, nil
		}
		return w.item.encode(fb, UnwrapSome(v))
	case kindResult:
		key, part := "err", w.items[0]
		if isOk(v) {
			key, part = "ok", w.items[1]
		}
		e, issues := part.encode(fb, value(v))
		if issues != nil {
			return nil, under(key, issues)
		}
		return Rec(key, e), nil
	case kindRecord:
		r := AsRecord(v)
		rec, isRec := r.(*Record)
		sameShape := isRec && len(rec.keys) == len(s.keys) && (len(s.keys) == 0 || &rec.keys[0] == &s.keys[0])
		out := make([]Value, len(s.labels))
		for i, l := range s.labels {
			var fv Value
			if sameShape {
				if s.pos == nil {
					fv = rec.vals[i]
				} else {
					fv = rec.vals[s.pos[i]]
				}
			} else {
				fv = r.Get(l)
			}
			e, issues := w.items[i].encode(fb, fv)
			if issues != nil {
				return nil, under(l, issues)
			}
			out[i] = e
		}
		return shaped(s.keys, s.pos, out), nil
	case kindAdt:
		tag, fields := tagName(v), fieldsIn(v)
		at := -1
		if w.adtOwnIdx != nil {
			if idx, ok := w.adtOwnIdx[tag]; ok {
				at = idx
			}
		} else {
			for i, variant := range s.variants {
				if variant.Tag == tag {
					at = i
					break
				}
			}
		}
		if at >= 0 {
			variant := s.variants[at]
			keys := s.wireKeys[at]
			out := make([]Value, len(keys))
			out[0] = variant.Name
			for i, f := range w.adtFields[at][1:] {
				e, issues := f.encode(fb, fields[i])
				if issues != nil {
					return nil, under(keys[i+1], issues)
				}
				out[i+1] = e
			}
			return &Record{keys, out}, nil
		}
	}
	panic(Defect{"a value its schema does not describe"})
}
