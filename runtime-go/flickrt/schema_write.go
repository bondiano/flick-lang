package flickrt

import (
	"math"
	"math/big"
	"strings"
)

func writeCodec(fb *Fiber, b *strings.Builder, c codec, w *wire, v Value) []issue {
	if w != nil {
		return w.write(fb, b, v)
	}
	e, issues := c.encode(fb, v)
	if issues != nil {
		return issues
	}
	stringify(b, e)
	return nil
}

// write writes the JSON text of `v` as stringifying its encode would, without
// building the JSON value first; on an issue what it wrote is to be dropped.
func (w *wire) write(fb *Fiber, b *strings.Builder, v Value) []issue {
	if w.typedWrite != nil && b.Len() == 0 {
		if w.typedWrite(b, v) {
			return nil
		}
		b.Reset()
	}
	s := w.s
	if s.kind == kindLazy {
		c, cw := w.lazyResolved()
		return writeCodec(fb, b, c, cw, v)
	}
	switch s.kind {
	case kindRefined:
		if issues := s.refine(fb, v); issues != nil {
			return issues
		}
		return writeCodec(fb, b, w.item, w.itemW, v)
	case kindNumber:
		x := v.(float64)
		if math.IsNaN(x) || math.IsInf(x, 0) {
			return fail(ShowNumber(x) + " has no JSON form")
		}
		writeJSFloat(b, x)
	case kindFloat32:
		x := float64(v.(float32))
		if math.IsNaN(x) || math.IsInf(x, 0) {
			return fail(ShowNumber(x) + " has no JSON form")
		}
		writeJSFloat(b, x)
	case kindInt:
		writeInt64(b, int64(v.(int32)))
	case kindInt8:
		writeInt64(b, int64(v.(int8)))
	case kindInt16:
		writeInt64(b, int64(v.(int16)))
	case kindInt64:
		b.WriteByte('"')
		writeInt64(b, v.(int64))
		b.WriteByte('"')
	case kindUInt8:
		writeUint64(b, uint64(v.(uint8)))
	case kindUInt16:
		writeUint64(b, uint64(v.(uint16)))
	case kindUInt32:
		writeUint64(b, uint64(v.(uint32)))
	case kindUInt64:
		b.WriteByte('"')
		writeUint64(b, v.(uint64))
		b.WriteByte('"')
	case kindBigint:
		b.WriteByte('"')
		b.WriteString(v.(*big.Int).String())
		b.WriteByte('"')
	case kindString:
		quoteTo(b, v.(string))
	case kindBool:
		if v.(bool) {
			b.WriteString("true")
		} else {
			b.WriteString("false")
		}
	case kindUnit:
		b.WriteString("null")
	case kindList:
		item, itemW := w.item, w.itemW
		if itemW != nil && itemW.s.kind == kindLazy {
			item, itemW = itemW.lazyResolved()
		}
		b.WriteByte('[')
		for i, x := range List(v) {
			if i > 0 {
				b.WriteByte(',')
			}
			if issues := writeCodec(fb, b, item, itemW, x); issues != nil {
				return under(i, issues)
			}
		}
		b.WriteByte(']')
	case kindTuple:
		b.WriteByte('[')
		for i, x := range List(v) {
			if i > 0 {
				b.WriteByte(',')
			}
			if issues := writeCodec(fb, b, w.items[i], w.itemsW[i], x); issues != nil {
				return under(i, issues)
			}
		}
		b.WriteByte(']')
	case kindOption:
		if !IsSome(v) {
			b.WriteString("null")
			return nil
		}
		return writeCodec(fb, b, w.item, w.itemW, UnwrapSome(v))
	case kindResult:
		key, part, partW := "err", w.items[0], w.itemsW[0]
		if isOk(v) {
			key, part, partW = "ok", w.items[1], w.itemsW[1]
		}
		b.WriteString(`{"`)
		b.WriteString(key)
		b.WriteString(`":`)
		if issues := writeCodec(fb, b, part, partW, value(v)); issues != nil {
			return under(key, issues)
		}
		b.WriteByte('}')
	case kindRecord:
		if len(s.keys) == 0 {
			b.WriteString("{}")
			return nil
		}
		r := AsRecord(v)
		rec, isRec := r.(*Record)
		sameShape := isRec && len(rec.keys) == len(s.keys) && &rec.keys[0] == &s.keys[0]
		if s.pos == nil {
			for i, l := range s.labels {
				b.WriteString(w.keyPrefixes[i])
				var fv Value
				if sameShape {
					fv = rec.vals[i]
				} else {
					fv = r.Get(l)
				}
				if issues := writeCodec(fb, b, w.items[i], w.itemsW[i], fv); issues != nil {
					return under(l, issues)
				}
			}
			b.WriteByte('}')
			return nil
		}
		for at, orig := range w.keyToLabel {
			b.WriteString(w.keyPrefixes[at])
			var fv Value
			if sameShape {
				fv = rec.vals[at]
			} else {
				fv = r.Get(s.keys[at])
			}
			if issues := writeCodec(fb, b, w.items[orig], w.itemsW[orig], fv); issues != nil {
				for j := 0; j < orig; j++ {
					if _, earlier := w.items[j].encode(fb, r.Get(s.labels[j])); earlier != nil {
						return under(s.labels[j], earlier)
					}
				}
				return under(s.labels[orig], issues)
			}
		}
		b.WriteByte('}')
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
			keys := s.wireKeys[at]
			prefixes := w.adtPrefixes[at]
			b.WriteString(prefixes[0])
			cs, ws := w.adtFields[at], w.adtFieldsW[at]
			for i := 1; i < len(cs); i++ {
				b.WriteString(prefixes[i])
				if issues := writeCodec(fb, b, cs[i], ws[i], fields[i-1]); issues != nil {
					return under(keys[i], issues)
				}
			}
			b.WriteByte('}')
			return nil
		}
		return w.writeEncoded(fb, b, v)
	default:
		return w.writeEncoded(fb, b, v)
	}
	return nil
}

// writeEncoded writes `v` by way of its JSON value.
func (w *wire) writeEncoded(fb *Fiber, b *strings.Builder, v Value) []issue {
	e, issues := w.encode(fb, v)
	if issues != nil {
		return issues
	}
	stringify(b, e)
	return nil
}
