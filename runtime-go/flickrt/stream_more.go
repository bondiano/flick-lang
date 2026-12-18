package flickrt

// More of Stream: constructors, transformations and runs of elements.

import (
	"math/big"
	"strings"
)

func StreamSucceed(x Value) Value { return chunkStream([]Value{x}) }

func StreamMake(xs Value) Value { return chunkStream(List(xs)) }

// mapChunks is the stream of each chunk mapped by `f`; an empty result is
// skipped.
func mapChunks(src *Stream, f func(fb *Fiber, chunk []Value) []Value) *Stream {
	return streamTransformPull(src, func(_ *Fiber, up Pull, _ *Owner) Pull {
		return func(fb *Fiber) Value {
			for {
				if out := f(fb, up(fb).([]Value)); len(out) > 0 {
					return out
				}
			}
		}
	})
}

func StreamMap(f, s Value) Value {
	return newPlanStream(&streamPlan{kind: planMap, src: streamOf(s), fn: f})
}

func StreamFilter(p, s Value) Value {
	return newPlanStream(&streamPlan{kind: planFilter, src: streamOf(s), fn: p})
}

// StreamTake is the first `n` elements; it ends without pulling more.
func StreamTake(n, s Value) Value {
	left := int(n.(int32))
	if left <= 0 {
		return streamEmpty
	}
	return newPlanStream(&streamPlan{kind: planTake, src: streamOf(s), n: left})
}

func StreamRunCount(fb *Fiber, s Value) Value {
	st := streamOf(s)
	if dp, ok := decomposePlan(st); ok {
		return runPlanCount(fb, dp)
	}
	n := int32(0)
	runStream(fb, st, func(chunk []Value) { n += int32(len(chunk)) })
	return n
}

func StreamMkString(fb *Fiber, s Value) Value {
	parts := []Value{}
	runStream(fb, streamOf(s), func(chunk []Value) { parts = append(parts, chunk...) })
	return StringJoin("", parts)
}

func StreamMkBytes(fb *Fiber, s Value) Value {
	out := []Value{}
	runStream(fb, streamOf(s), func(chunk []Value) {
		for _, x := range chunk {
			out = append(out, List(x)...)
		}
	})
	return out
}

// StreamSplitLines splits the text at `\n`, `\r\n` and `\r`, across chunks.
func StreamSplitLines(s Value) Value {
	src := streamOf(s)
	return streamOpen(func(fb *Fiber) pull {
		up := src.open(fb)
		var rest strings.Builder
		ended, cr := false, false
		return func(fb *Fiber) ([]Value, bool) {
			for !ended {
				chunk, ok := up(fb)
				if !ok {
					ended = true
					if rest.Len() > 0 {
						return []Value{rest.String()}, true
					}
					return nil, false
				}
				var lines []Value
				for _, x := range chunk {
					for _, c := range []byte(x.(string)) {
						switch {
						case c == '\n' && cr:
							cr = false
						case c == '\n' || c == '\r':
							lines = append(lines, rest.String())
							rest.Reset()
							cr = c == '\r'
						default:
							rest.WriteByte(c)
							cr = false
						}
					}
				}
				if len(lines) > 0 {
					return lines, true
				}
			}
			return nil, false
		}
	})
}

// StreamLimitBytes is the chunks of bytes while their total stays within
// the limit; past it, the stream `onLimit` instead of the rest.
func StreamLimitBytes(limit, onLimit, s Value) Value {
	max := limit.(*big.Int).Int64()
	src := streamOf(s)
	return streamOpen(func(fb *Fiber) pull {
		up, total, owner := src.open(fb), int64(0), fb.owner
		var instead pull
		return func(fb *Fiber) ([]Value, bool) {
			if instead != nil {
				return instead(fb)
			}
			chunk, ok := up(fb)
			if !ok {
				return nil, false
			}
			for i, x := range chunk {
				if total += int64(len(List(x))); total > max {
					instead = streamOf(onLimit).open(Within(fb, owner))
					if i > 0 {
						return chunk[:i], true
					}
					return instead(fb)
				}
			}
			return chunk, true
		}
	})
}
