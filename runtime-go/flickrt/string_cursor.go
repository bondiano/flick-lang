package flickrt

import (
	"strings"
	"unsafe"
)

// stringCursor caches one string's UTF-16 code-unit position and discovered
// metadata for a single fiber. `s` retains the backing bytes so no later
// allocation can reuse `(unsafe.StringData(s), len(s))` while cached.
// `(unitIdx, byteOff)` always sits on a code-point boundary in `s`.
type stringCursor struct {
	s          string
	unitIdx    int
	byteOff    int
	utf16Len   int
	asciiKnown bool
	isASCII    bool
}

// stringCache keeps two MRU cursors on each fiberState so single-string scans
// always hit `slots[active]` on the first check without copying structs on
// miss, while two-string alternating walks and two-argument operations
// (`PadStart`, `PadEnd`, `IndexOf`) stay resident with zero shared mutable
// state across concurrent fibers.
type stringCache struct {
	slots  [2]stringCursor
	active uint8
}

func isASCIIFast(s string) bool {
	b := 0
	for b+8 <= len(s) {
		if (s[b] | s[b+1] | s[b+2] | s[b+3] | s[b+4] | s[b+5] | s[b+6] | s[b+7]) >= 0x80 {
			return false
		}
		b += 8
	}
	for b < len(s) {
		if s[b] >= 0x80 {
			return false
		}
		b++
	}
	return true
}

func (c *stringCache) bind(s string) *stringCursor {
	p := unsafe.StringData(s)
	a := c.active & 1
	if len(s) == len(c.slots[a].s) && p == unsafe.StringData(c.slots[a].s) {
		return &c.slots[a]
	}
	other := a ^ 1
	if len(s) == len(c.slots[other].s) && p == unsafe.StringData(c.slots[other].s) {
		c.active = other
		return &c.slots[other]
	}
	c.active = other
	cur := &c.slots[other]
	if len(s) <= 64 && isASCIIFast(s) {
		*cur = stringCursor{s: s, utf16Len: len(s), asciiKnown: true, isASCII: true}
		return cur
	}
	*cur = stringCursor{s: s, utf16Len: -1}
	return cur
}

func bindString(fb *Fiber, s string, scratch *stringCursor) *stringCursor {
	if fb != nil && fb.state != nil {
		return fb.state.str.bind(s)
	}
	*scratch = stringCursor{s: s, utf16Len: -1}
	return scratch
}

func surrogateString(r rune) string {
	b := [3]byte{0xED, byte(0x80 | (r>>6)&0x3F), byte(0x80 | r&0x3F)}
	return string(b[:])
}

func appendSurrogate(buf []byte, r rune) []byte {
	return append(buf, 0xED, byte(0x80|(r>>6)&0x3F), byte(0x80|r&0x3F))
}

// length returns the total UTF-16 code-unit length of non-empty `c.s`,
// caching both `utf16Len` and whether `c.s` is pure ASCII.
func (c *stringCursor) length() int {
	if c.utf16Len >= 0 {
		return c.utf16Len
	}
	s := c.s
	u, b := c.unitIdx, c.byteOff
	if b == 0 {
		for b+8 <= len(s) && (s[b]|s[b+1]|s[b+2]|s[b+3]|s[b+4]|s[b+5]|s[b+6]|s[b+7]) < 0x80 {
			b += 8
		}
		for b < len(s) && s[b] < 0x80 {
			b++
		}
		if b == len(s) {
			c.asciiKnown = true
			c.isASCII = true
			c.utf16Len = b
			return b
		}
		u = b
	}
	for b < len(s) {
		for b+8 <= len(s) && (s[b]|s[b+1]|s[b+2]|s[b+3]|s[b+4]|s[b+5]|s[b+6]|s[b+7]) < 0x80 {
			u += 8
			b += 8
		}
		for b < len(s) && s[b] < 0x80 {
			u++
			b++
		}
		if b == len(s) {
			break
		}
		c.asciiKnown = true
		c.isASCII = false
		r, size := decode(s[b:])
		b += size
		if r >= 0x10000 {
			u += 2
		} else {
			u++
		}
	}
	if !c.asciiKnown {
		c.asciiKnown = true
		c.isASCII = true
	}
	c.utf16Len = u
	return u
}

// seek locates UTF-16 unit `target >= 0` in non-empty, non-known-ASCII `c.s`,
// returning the decoded rune containing `target`, its start byte offset and
// byte width in `c.s`, and whether `target` lands on the low surrogate half of
// a 4-byte astral code point.
func (c *stringCursor) seek(target int) (r rune, byteOff, size int, secondHalf, ok bool) {
	if c.utf16Len >= 0 && target >= c.utf16Len {
		return 0, 0, 0, false, false
	}
	s := c.s
	u, b := c.unitIdx, c.byteOff
	if target >= u {
		if c.utf16Len >= 0 && c.utf16Len-target < target-u {
			u, b = c.utf16Len, len(s)
		}
	} else if u-target > target {
		u, b = 0, 0
	}

	for u > target {
		for u > target && b > 0 && s[b-1] < 0x80 {
			u--
			b--
		}
		if u <= target {
			break
		}
		p := b - 1
		for p > 0 && b-p < 4 && s[p]&0xC0 == 0x80 {
			p--
		}
		prev, sz := decode(s[p:])
		if p+sz != b {
			u, b = 0, 0
			break
		}
		b = p
		if prev >= 0x10000 {
			u -= 2
		} else {
			u--
		}
	}

	for b < len(s) {
		for target-u >= 8 && b+8 <= len(s) && (s[b]|s[b+1]|s[b+2]|s[b+3]|s[b+4]|s[b+5]|s[b+6]|s[b+7]) < 0x80 {
			u += 8
			b += 8
		}
		for u < target && b < len(s) && s[b] < 0x80 {
			u++
			b++
		}
		if b == len(s) {
			break
		}
		if s[b] < 0x80 {
			c.unitIdx, c.byteOff = u, b
			return rune(s[b]), b, 1, false, true
		}
		c.asciiKnown = true
		c.isASCII = false
		cp, sz := decode(s[b:])
		w := 1
		if cp >= 0x10000 {
			w = 2
		}
		if target < u+w {
			c.unitIdx, c.byteOff = u, b
			return cp, b, sz, target > u, true
		}
		u += w
		b += sz
	}

	if !c.asciiKnown {
		c.asciiKnown = true
		c.isASCII = true
	}
	c.utf16Len = u
	c.unitIdx, c.byteOff = u, b
	return 0, 0, 0, false, false
}

func (c *stringCursor) charAtUnit(k int) Opt[string] {
	s := c.s
	if c.isASCII {
		if k >= 0 && k < len(s) {
			return Opt[string]{Val: s[k : k+1], Ok: true}
		}
		return Opt[string]{}
	}
	r, b, size, secondHalf, ok := c.seek(k)
	if !ok {
		return Opt[string]{}
	}
	if r < 0x10000 {
		if size == 1 && s[b] >= 0x80 {
			return Opt[string]{Val: "\uFFFD", Ok: true}
		}
		return Opt[string]{Val: s[b : b+size], Ok: true}
	}
	v := r - 0x10000
	if secondHalf {
		return Opt[string]{Val: surrogateString(0xDC00 + v&0x3FF), Ok: true}
	}
	return Opt[string]{Val: surrogateString(0xD800 + (v >> 10)), Ok: true}
}

func (c *stringCursor) sliceRange(from, to int) string {
	s := c.s
	if c.isASCII {
		if from >= len(s) {
			return ""
		}
		return s[from:min(to, len(s))]
	}
	rFrom, bFrom, sizeFrom, splitFrom, ok := c.seek(from)
	if !ok {
		return ""
	}
	rTo, bTo, _, splitTo, okTo := c.seek(to)
	if !okTo {
		bTo = len(s)
		splitTo = false
	}
	if !splitFrom && !splitTo {
		return s[bFrom:bTo]
	}
	midStart := bFrom
	if splitFrom {
		midStart = bFrom + sizeFrom
	}
	buf := make([]byte, 0, (bTo-midStart)+6)
	if splitFrom {
		buf = appendSurrogate(buf, 0xDC00+(rFrom-0x10000)&0x3FF)
	}
	buf = append(buf, s[midStart:bTo]...)
	if splitTo {
		buf = appendSurrogate(buf, 0xD800+((rTo-0x10000)>>10))
	}
	return string(buf)
}

// unitAtByte returns the UTF-16 code-unit index of code-point boundary
// `targetByte` (`0 <= targetByte <= len(c.s)`).
func (c *stringCursor) unitAtByte(targetByte int) int {
	if targetByte <= 0 {
		return 0
	}
	s := c.s
	if c.isASCII {
		return targetByte
	}
	if targetByte == len(s) && c.utf16Len >= 0 {
		return c.utf16Len
	}
	u, b := c.unitIdx, c.byteOff
	if targetByte < b {
		if b-targetByte > targetByte {
			u, b = 0, 0
		} else {
			for b > targetByte {
				for b > targetByte && s[b-1] < 0x80 {
					u--
					b--
				}
				if b <= targetByte {
					break
				}
				p := b - 1
				for p > 0 && b-p < 4 && s[p]&0xC0 == 0x80 {
					p--
				}
				prev, sz := decode(s[p:])
				if p+sz != b {
					u, b = 0, 0
					break
				}
				b = p
				if prev >= 0x10000 {
					u -= 2
				} else {
					u--
				}
			}
		}
	}
	for b < targetByte {
		for targetByte-b >= 8 && (s[b]|s[b+1]|s[b+2]|s[b+3]|s[b+4]|s[b+5]|s[b+6]|s[b+7]) < 0x80 {
			u += 8
			b += 8
		}
		for b < targetByte && s[b] < 0x80 {
			u++
			b++
		}
		if b >= targetByte {
			break
		}
		c.asciiKnown = true
		c.isASCII = false
		r, sz := decode(s[b:])
		b += sz
		if r >= 0x10000 {
			u += 2
		} else {
			u++
		}
	}
	if b == len(s) {
		if !c.asciiKnown {
			c.asciiKnown = true
			c.isASCII = true
		}
		c.utf16Len = u
	}
	c.unitIdx, c.byteOff = u, b
	return u
}

// stringLength is the stateless UTF-16 code-unit length for internal callers
// without a Fiber.
func stringLength(s string) int32 { return Length(nil, s) }

// indexUnits is the unit index of the byte offset `b` of `s`.
func indexUnits(s string, b int) int32 { return stringLength(s[:b]) }

// Length is the number of UTF-16 code units of a string.
func Length(fb *Fiber, s string) int32 {
	if len(s) == 0 {
		return 0
	}
	if len(s) <= 32 {
		asciiOnly := true
		for i := 0; i < len(s); i++ {
			if s[i] >= 0x80 {
				asciiOnly = false
				break
			}
		}
		if asciiOnly {
			return int32(len(s))
		}
	}
	if fb != nil && fb.state != nil {
		cur := &fb.state.str.slots[fb.state.str.active&1]
		if cur.utf16Len >= 0 && unsafe.StringData(s) == unsafe.StringData(cur.s) && len(s) == len(cur.s) {
			return int32(cur.utf16Len)
		}
	}
	return lengthSlow(fb, s)
}

func lengthSlow(fb *Fiber, s string) int32 {
	if fb != nil && fb.state != nil {
		return int32(fb.state.str.bind(s).length())
	}
	cur := stringCursor{s: s, utf16Len: -1}
	return int32(cur.length())
}

// Slice is JS `s.slice(start, end)`.
func Slice(fb *Fiber, start, end int32, s string) string {
	if fb != nil && fb.state != nil && start >= 0 && end >= start {
		cur := &fb.state.str.slots[fb.state.str.active&1]
		if cur.isASCII && unsafe.StringData(s) == unsafe.StringData(cur.s) && len(s) == len(cur.s) {
			return s[min(int(start), len(s)):min(int(end), len(s))]
		}
	}
	return sliceSlow(fb, start, end, s)
}

func sliceSlow(fb *Fiber, start, end int32, s string) string {
	if len(s) == 0 {
		return ""
	}
	var scratch stringCursor
	cur := bindString(fb, s, &scratch)
	if cur.isASCII {
		from := position(start, len(s), true)
		to := position(end, len(s), true)
		if from >= to {
			return ""
		}
		return s[from:to]
	}
	if start >= 0 && end >= 0 {
		if start >= end {
			return ""
		}
		return cur.sliceRange(int(start), int(end))
	}
	n := cur.length()
	from := position(start, n, true)
	to := position(end, n, true)
	if from >= to {
		return ""
	}
	return cur.sliceRange(from, to)
}

// Substring is JS `s.substring(start, end)`: negative is 0, and the bounds
// are swapped when out of order.
func Substring(fb *Fiber, start, end int32, s string) string {
	if len(s) == 0 {
		return ""
	}
	from := max(0, int(start))
	to := max(0, int(end))
	if from > to {
		from, to = to, from
	}
	if from == to {
		return ""
	}
	var scratch stringCursor
	return bindString(fb, s, &scratch).sliceRange(from, to)
}

func (c *stringCursor) charCodeAtSeek(k int) Opt[int32] {
	r, _, _, secondHalf, ok := c.seek(k)
	if !ok {
		return Opt[int32]{}
	}
	if r < 0x10000 {
		return Opt[int32]{Val: int32(r), Ok: true}
	}
	v := r - 0x10000
	if secondHalf {
		return Opt[int32]{Val: int32(0xDC00 + v&0x3FF), Ok: true}
	}
	return Opt[int32]{Val: int32(0xD800 + (v >> 10)), Ok: true}
}

// CharCodeAt is the code unit at `i`, if any.
func CharCodeAt(fb *Fiber, i int32, s string) Opt[int32] {
	if uint(i) < uint(len(s)) && fb != nil && fb.state != nil {
		cur := &fb.state.str.slots[fb.state.str.active&1]
		if cur.isASCII && unsafe.StringData(s) == unsafe.StringData(cur.s) && len(s) == len(cur.s) {
			return Opt[int32]{Val: int32(s[i]), Ok: true}
		}
	}
	return charCodeAtSlow(fb, i, s)
}

func charCodeAtSlow(fb *Fiber, i int32, s string) Opt[int32] {
	if uint(int(i)) >= uint(len(s)) {
		return Opt[int32]{}
	}
	k := int(i)
	if fb != nil && fb.state != nil {
		cur := fb.state.str.bind(s)
		if cur.isASCII {
			return Opt[int32]{Val: int32(s[k]), Ok: true}
		}
		return cur.charCodeAtSeek(k)
	}
	cur := stringCursor{s: s, utf16Len: -1}
	return cur.charCodeAtSeek(k)
}

// CharAt is the one-unit string at `i`, if any.
func CharAt(fb *Fiber, i int32, s string) Opt[string] {
	if uint(i) < uint(len(s)) && fb != nil && fb.state != nil {
		cur := &fb.state.str.slots[fb.state.str.active&1]
		if cur.isASCII && unsafe.StringData(s) == unsafe.StringData(cur.s) && len(s) == len(cur.s) {
			return Opt[string]{Val: s[i : i+1], Ok: true}
		}
	}
	return charAtSlow(fb, i, s)
}

func charAtSlow(fb *Fiber, i int32, s string) Opt[string] {
	if uint(int(i)) >= uint(len(s)) {
		return Opt[string]{}
	}
	var scratch stringCursor
	return bindString(fb, s, &scratch).charAtUnit(int(i))
}

// StringAt is the one-unit string at `i`, negative counting from the end.
func StringAt(fb *Fiber, i int32, s string) Opt[string] {
	if len(s) == 0 {
		return Opt[string]{}
	}
	var scratch stringCursor
	cur := bindString(fb, s, &scratch)
	k := int(i)
	if k < 0 {
		if cur.isASCII {
			k += len(s)
		} else {
			k += cur.length()
		}
		if k < 0 {
			return Opt[string]{}
		}
	}
	return cur.charAtUnit(k)
}

// CodePointAt is the code point starting at unit `i`, if any.
func CodePointAt(fb *Fiber, i int32, s string) Opt[int32] {
	if uint(i) < uint(len(s)) && fb != nil && fb.state != nil {
		cur := &fb.state.str.slots[fb.state.str.active&1]
		if cur.isASCII && unsafe.StringData(s) == unsafe.StringData(cur.s) && len(s) == len(cur.s) {
			return Opt[int32]{Val: int32(s[i]), Ok: true}
		}
	}
	return codePointAtSlow(fb, i, s)
}

func codePointAtSlow(fb *Fiber, i int32, s string) Opt[int32] {
	if uint(int(i)) >= uint(len(s)) {
		return Opt[int32]{}
	}
	k := int(i)
	var scratch stringCursor
	cur := bindString(fb, s, &scratch)
	if cur.isASCII {
		return Opt[int32]{Val: int32(s[k]), Ok: true}
	}
	r, b, size, secondHalf, ok := cur.seek(k)
	if !ok {
		return Opt[int32]{}
	}
	if secondHalf {
		return Opt[int32]{Val: int32(0xDC00 + (r-0x10000)&0x3FF), Ok: true}
	}
	if r >= 0xD800 && r <= 0xDBFF && b+size < len(s) {
		if next, _ := decode(s[b+size:]); next >= 0xDC00 && next <= 0xDFFF {
			r = 0x10000 + (r-0xD800)<<10 + next - 0xDC00
		}
	}
	return Opt[int32]{Val: int32(r), Ok: true}
}

// IndexOf is the unit position of the first `part` in `s`, if any.
func IndexOf(fb *Fiber, p, s string) Opt[int32] {
	if lone(p) {
		return unitIndex(s, p, false)
	}
	b := strings.Index(s, p)
	if b < 0 {
		return Opt[int32]{}
	}
	if b == 0 {
		return Opt[int32]{Val: 0, Ok: true}
	}
	var scratch stringCursor
	return Opt[int32]{Val: int32(bindString(fb, s, &scratch).unitAtByte(b)), Ok: true}
}

// LastIndexOf is the unit position of the last `part` in `s`, if any.
func LastIndexOf(fb *Fiber, p, s string) Opt[int32] {
	if lone(p) {
		return unitIndex(s, p, true)
	}
	b := strings.LastIndex(s, p)
	if b < 0 {
		return Opt[int32]{}
	}
	if b == 0 {
		return Opt[int32]{Val: 0, Ok: true}
	}
	var scratch stringCursor
	return Opt[int32]{Val: int32(bindString(fb, s, &scratch).unitAtByte(b)), Ok: true}
}
