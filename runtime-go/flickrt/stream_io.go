package flickrt

// File and stdin byte streams, kept separate from pure stream combinators so
// programs using only in-memory streams do not reach filesystem helpers.

import (
	"io"
	"math/big"
	"os"
)

// byteSizeOption is a ByteSize option as a count, or `fallback`.
func byteSizeOption(o Value, fallback int64) int64 {
	if n, ok := some(o); ok {
		return n.(*big.Int).Int64()
	}
	return fallback
}

var streamReadFileOnClose func()

// StreamReadFile is the bytes of the file in chunks, closed when the
// stream ends.
func StreamReadFile(options, path Value) Value {
	o, p := record(options), path.(string)
	offset := byteSizeOption(o.Get("offset"), 0)
	left := byteSizeOption(o.Get("bytesToRead"), -1)
	size := int64(64 << 10)
	if n, ok := some(o.Get("chunkSize")); ok {
		size = int64(n.(int32))
	}
	return streamOpen(func(fb *Fiber) pull {
		f, err := os.Open(p)
		if err != nil {
			Fail(systemError(err, "readFile", "open", p))
		}
		fb.owner.add(fb, func(*Fiber, *Cause) Value {
			f.Close()
			if streamReadFileOnClose != nil {
				streamReadFileOnClose()
			}
			return Unit
		})
		pos := offset
		return func(fb *Fiber) ([]Value, bool) {
			want := size
			if left >= 0 {
				want = min(want, left)
			}
			if want <= 0 {
				return nil, false
			}
			buf := make([]byte, want)
			n, err := f.ReadAt(buf, pos)
			if err != nil && err != io.EOF {
				Fail(systemError(err, "readFile", "read", p))
			}
			if n == 0 {
				return nil, false
			}
			pos += int64(n)
			if left >= 0 {
				left -= int64(n)
			}
			return []Value{byteList(buf[:n])}, true
		}
	})
}

// StreamStdin is the bytes of stdin in chunks; it needs the Stdio of
// `Stdio.node`, and fails with NotFound under another.
var StreamStdin Value = streamOpen(func(fb *Fiber) pull {
	requireNode(fb, "Stdio.Stdio", "Stdio", "stdin", "stdin")
	return func(fb *Fiber) ([]Value, bool) {
		chunk, err := processStdin().chunk(fb)
		if err != nil {
			Fail(systemError(err, "stdin", "read", "stdin"))
		}
		if chunk == nil {
			return nil, false
		}
		return []Value{byteList(chunk)}, true
	}
})
