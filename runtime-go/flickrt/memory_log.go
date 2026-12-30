package flickrt

import (
	"encoding/binary"
	"io"
	"math/bits"
	"os"
	"runtime"
	"strconv"
	"sync"
)

// The memory log: with FLICK_MEMORY set to a file, a program writes there,
// when its main has ended, what its memory took at most, as one JSON object
// `flick build --memory-report` reads. A disabled log costs one check of
// `measuring` for each arena.
//
//	heap         what Go took from the system for its heap
//	buffers      the budgets of the arenas that were open together
//	static       the blocks of the static areas
//	allocations  objects main allocated on the heap
//	retained     bytes the heap still holds after main, once collected
//
// Eager: read before the init below removes the variable from the environment.
var (
	memoryPath = os.Getenv("FLICK_MEMORY")
	measuring  = memoryPath != ""
)

// a process this one starts writes no log over this one's
func init() {
	if measuring {
		_ = os.Unsetenv("FLICK_MEMORY")
	}
}

// reserved is the bytes of the blocks: of arenas, now and at most, and of
// static areas, which stay.
var reserved struct {
	sync.Mutex
	open, most, static int
}

// reserve counts a block an arena takes, or gives back when n is negative.
func reserve(n int) {
	reserved.Lock()
	reserved.open += n
	reserved.most = max(reserved.most, reserved.open)
	reserved.Unlock()
}

func reserveStatic(n int) {
	reserved.Lock()
	reserved.static += n
	reserved.Unlock()
}

// startMemoryLog is how many objects the process has allocated before main.
func startMemoryLog() uint64 {
	if !measuring {
		return 0
	}
	var m runtime.MemStats
	runtime.ReadMemStats(&m)
	return m.Mallocs
}

func writeMemoryLog(before uint64) {
	if !measuring {
		return
	}
	var end, collected runtime.MemStats
	runtime.ReadMemStats(&end)
	runtime.GC()
	runtime.ReadMemStats(&collected)
	digest := ""
	if path, err := os.Executable(); err == nil {
		digest = fileDigest(path)
	}
	field := func(b []byte, name string, n uint64) []byte {
		return strconv.AppendUint(append(b, name...), n, 10)
	}
	b := append([]byte(`{"schema":1,"target":"go","artifact":"`), digest...)
	b = field(b, `","peaks":{"heap":`, end.HeapSys)
	b = field(b, `,"static":`, uint64(reserved.static))
	b = field(b, `,"buffers":`, uint64(reserved.most))
	b = field(b, `},"allocations":`, end.Mallocs-before)
	b = field(b, `,"retained":`, collected.HeapAlloc)
	if err := os.WriteFile(memoryPath, append(b, "}\n"...), 0o666); err != nil {
		os.Stderr.WriteString("error: the memory log was not written: " + err.Error() + "\n")
	}
}

// fileDigest is the SHA-256 of a file in hexadecimal, or "" when it cannot be
// read. crypto/sha256 would add half a megabyte to every program.
func fileDigest(path string) string {
	file, err := os.Open(path)
	if err != nil {
		return ""
	}
	defer file.Close()
	h := [8]uint32{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19}
	buffer := make([]byte, 1<<16, 1<<16+128)
	for size := uint64(0); ; {
		n, err := io.ReadFull(file, buffer)
		size += uint64(n)
		if err == nil {
			sha256Blocks(&h, buffer)
			continue
		}
		if err != io.EOF && err != io.ErrUnexpectedEOF {
			return ""
		}
		last := append(buffer[:n], 0x80)
		for len(last)%64 != 56 {
			last = append(last, 0)
		}
		sha256Blocks(&h, binary.BigEndian.AppendUint64(last, size*8))
		break
	}
	var digest []byte
	for _, word := range h {
		for shift := 28; shift >= 0; shift -= 4 {
			digest = append(digest, "0123456789abcdef"[word>>shift&15])
		}
	}
	return string(digest)
}

var sha256Rounds = [64]uint32{
	0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
	0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
	0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
	0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
	0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
	0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
	0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
	0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
}

// sha256Blocks adds whole blocks of 64 bytes to the state h.
func sha256Blocks(h *[8]uint32, bytes []byte) {
	var w [64]uint32
	for ; len(bytes) >= 64; bytes = bytes[64:] {
		for i := range 16 {
			w[i] = binary.BigEndian.Uint32(bytes[4*i:])
		}
		for i := 16; i < 64; i++ {
			x, y := w[i-15], w[i-2]
			w[i] = w[i-16] + w[i-7] +
				(bits.RotateLeft32(x, -7) ^ bits.RotateLeft32(x, -18) ^ x>>3) +
				(bits.RotateLeft32(y, -17) ^ bits.RotateLeft32(y, -19) ^ y>>10)
		}
		s := *h
		for i, k := range sha256Rounds {
			a, e := s[0], s[4]
			t := s[7] + k + w[i] + (e&s[5] ^ ^e&s[6]) +
				(bits.RotateLeft32(e, -6) ^ bits.RotateLeft32(e, -11) ^ bits.RotateLeft32(e, -25))
			u := (a&s[1] ^ a&s[2] ^ s[1]&s[2]) +
				(bits.RotateLeft32(a, -2) ^ bits.RotateLeft32(a, -13) ^ bits.RotateLeft32(a, -22))
			s = [8]uint32{t + u, a, s[1], s[2], s[3] + t, e, s[5], s[6]}
		}
		for i := range h {
			h[i] += s[i]
		}
	}
}
