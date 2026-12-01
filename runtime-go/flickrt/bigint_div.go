package flickrt

import (
	"math/big"
	"math/bits"
)

const smallDivMaxWords = 4

// setMagSign writes normalized little-endian magnitude `words` and `neg` into
// `dst`, reusing `dst`'s existing backing capacity whenever `len(words) <= cap`.
func setMagSign(dst *big.Int, words []big.Word, neg bool) *big.Int {
	for len(words) > 0 && words[len(words)-1] == 0 {
		words = words[:len(words)-1]
	}
	buf := dst.Bits()[:0]
	if len(words) <= cap(buf) {
		buf = buf[:len(words)]
		copy(buf, words)
		dst.SetBits(buf)
	} else {
		dst.SetBits(slicesCloneWords(words))
	}
	if neg && len(words) > 0 {
		dst.Neg(dst)
	}
	return dst
}

func slicesCloneWords(words []big.Word) []big.Word {
	out := make([]big.Word, len(words))
	copy(out, words)
	return out
}

// quoInto computes dst = a / b (truncated toward zero) for b != 0 without
// scratch slice allocations when len(a) <= bigInlineWords and len(b) <= 4.
func quoInto(dst, a, b *big.Int) *big.Int {
	aw, bw := a.Bits(), b.Bits()
	neg := (a.Sign() < 0) != (b.Sign() < 0)
	if len(aw) < len(bw) {
		return dst.SetInt64(0)
	}
	if len(bw) == 1 && len(aw) <= bigInlineWords {
		d := uint(bw[0])
		var q [bigInlineWords]big.Word
		var rem uint
		for i := len(aw) - 1; i >= 0; i-- {
			quo, r := bits.Div(rem, uint(aw[i]), d)
			q[i] = big.Word(quo)
			rem = r
		}
		return setMagSign(dst, q[:len(aw)], neg)
	}
	if len(bw) >= 2 && len(bw) <= smallDivMaxWords && len(aw) <= bigInlineWords {
		var q [bigInlineWords]big.Word
		var r [smallDivMaxWords]big.Word
		qn, _ := knuthDivRem(aw, bw, &q, &r)
		return setMagSign(dst, q[:qn], neg)
	}
	return dst.Quo(a, b)
}

// remInto computes dst = a % b (sign of dividend a) for b != 0 without scratch
// slice allocations when len(a) <= bigInlineWords and len(b) <= 4.
func remInto(dst, a, b *big.Int) *big.Int {
	aw, bw := a.Bits(), b.Bits()
	neg := a.Sign() < 0
	if len(bw) == 1 {
		d := uint(bw[0])
		var rem uint
		for i := len(aw) - 1; i >= 0; i-- {
			_, rem = bits.Div(rem, uint(aw[i]), d)
		}
		if rem == 0 {
			return dst.SetInt64(0)
		}
		var rw [1]big.Word
		rw[0] = big.Word(rem)
		return setMagSign(dst, rw[:1], neg)
	}
	if cmpWords(aw, bw) < 0 {
		return setMagSign(dst, aw, neg)
	}
	if len(bw) <= smallDivMaxWords && len(aw) <= bigInlineWords {
		var q [bigInlineWords]big.Word
		var r [smallDivMaxWords]big.Word
		_, rn := knuthDivRem(aw, bw, &q, &r)
		return setMagSign(dst, r[:rn], neg)
	}
	return dst.Rem(a, b)
}

func cmpWords(a, b []big.Word) int {
	if len(a) != len(b) {
		if len(a) < len(b) {
			return -1
		}
		return 1
	}
	for i := len(a) - 1; i >= 0; i-- {
		if a[i] != b[i] {
			if a[i] < b[i] {
				return -1
			}
			return 1
		}
	}
	return 0
}

// knuthDivRem implements Knuth TAOCP Vol. 2 §4.3.1 Algorithm D on stack buffers
// for 2 <= len(bw) <= smallDivMaxWords and len(bw) <= len(aw) <= bigInlineWords.
func knuthDivRem(
	aw, bw []big.Word,
	qOut *[bigInlineWords]big.Word,
	rOut *[smallDivMaxWords]big.Word,
) (int, int) {
	n := len(bw)
	la := len(aw)
	m := la - n
	shift := uint(bits.LeadingZeros(uint(bw[n-1])))

	var u [bigInlineWords + 1]uint
	var v [smallDivMaxWords]uint
	if shift == 0 {
		for i := 0; i < n; i++ {
			v[i] = uint(bw[i])
		}
		for i := 0; i < la; i++ {
			u[i] = uint(aw[i])
		}
	} else {
		rsh := bits.UintSize - shift
		var carry uint
		for i := 0; i < n; i++ {
			w := uint(bw[i])
			v[i] = (w << shift) | carry
			carry = w >> rsh
		}
		carry = 0
		for i := 0; i < la; i++ {
			w := uint(aw[i])
			u[i] = (w << shift) | carry
			carry = w >> rsh
		}
		u[la] = carry
	}

	vn1, vn2 := v[n-1], v[n-2]
	for j := m; j >= 0; j-- {
		ujn := u[j+n]
		var qhat, rhat uint
		var rCarry uint
		if ujn == vn1 {
			qhat = ^uint(0)
			rhat, rCarry = bits.Add(u[j+n-1], vn1, 0)
		} else {
			qhat, rhat = bits.Div(ujn, u[j+n-1], vn1)
		}
		if rCarry == 0 {
			for {
				x1, x2 := bits.Mul(qhat, vn2)
				if x1 < rhat || (x1 == rhat && x2 <= u[j+n-2]) {
					break
				}
				qhat--
				var c uint
				rhat, c = bits.Add(rhat, vn1, 0)
				if c != 0 {
					break
				}
			}
		}

		var mulCarry, borrow uint
		for i := 0; i < n; i++ {
			hi, lo := bits.Mul(qhat, v[i])
			lo, c := bits.Add(lo, mulCarry, 0)
			mulCarry = hi + c
			u[j+i], borrow = bits.Sub(u[j+i], lo, borrow)
		}
		u[j+n], borrow = bits.Sub(u[j+n], mulCarry, borrow)
		if borrow != 0 {
			qhat--
			var addCarry uint
			for i := 0; i < n; i++ {
				u[j+i], addCarry = bits.Add(u[j+i], v[i], addCarry)
			}
			u[j+n] += addCarry
		}
		qOut[j] = big.Word(qhat)
	}

	if shift == 0 {
		for i := 0; i < n; i++ {
			rOut[i] = big.Word(u[i])
		}
	} else {
		lsh := bits.UintSize - shift
		for i := 0; i < n-1; i++ {
			rOut[i] = big.Word((u[i] >> shift) | (u[i+1] << lsh))
		}
		rOut[n-1] = big.Word(u[n-1] >> shift)
	}
	return m + 1, n
}
