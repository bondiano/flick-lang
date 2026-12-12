package flickrt

// The order of a served request's headers, which net/http does not keep
// and Node's `req.headers` does: each connection's bytes are marked as
// net/http reads them, splitting the stream into request heads and
// bodies by the framing rules net/http applies (Content-Length, chunked
// with its trailers, nothing), and each head is kept until its handler
// takes it. A head net/http answers itself (`OPTIONS *`) is skipped by
// the next one's method and target. On anything the marking cannot
// follow (an upgrade, CONNECT, a framing net/http rejects) it stops for
// the connection, and the headers come in the old order.
// shortcut: only plain TCP HTTP/1.x is marked; TLS, h2 or hijacked connections, when the server has them, need the marking to step aside

import (
	"bytes"
	"context"
	"net"
	"net/http"
	"net/textproto"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
)

var orderConnShards atomic.Uint32

type orderListener struct{ net.Listener }

func (l orderListener) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if tcp, ok := c.(*net.TCPConn); ok {
		return &orderConn{
			TCPConn: tcp,
			shard:   uint8(orderConnShards.Add(1) & (httpRequestShards - 1)),
		}, nil
	}
	return c, err
}

type orderConnKey struct{}

// orderContext puts the connection in its requests' context.
func orderContext(ctx context.Context, c net.Conn) context.Context {
	if oc, ok := c.(*orderConn); ok {
		return context.WithValue(ctx, orderConnKey{}, oc)
	}
	return ctx
}

func orderConnOf(r *http.Request) *orderConn {
	c, _ := r.Context().Value(orderConnKey{}).(*orderConn)
	return c
}

// orderSlot holds one marked request head in a reusable byte slice so
// non-pipelined HTTP/1.1 keep-alive requests allocate neither a string copy
// nor a queue slice.
type orderSlot struct {
	buf    []byte
	mEnd   int
	tStart int
	tEnd   int
}

func (s *orderSlot) matches(method, target string) bool {
	return string(s.buf[:s.mEnd]) == method && string(s.buf[s.tStart:s.tEnd]) == target
}

// orderConn is a TCP connection whose reads are marked; the embedded
// connection keeps ReadFrom and CloseWrite for net/http.
type orderConn struct {
	*net.TCPConn
	shard       uint8
	slot        atomic.Pointer[orderSlot] // lock-free single-request fast handoff
	recycle     atomic.Pointer[orderSlot] // single recycled slot for the marker to reuse
	hasOverflow atomic.Bool               // true while pipelined heads live in `heads`
	mu          sync.Mutex
	heads       []*orderSlot // overflow queue when pipelining or skipping heads
	qHead       int
	inline      [2]orderSlot // ping-pong buffers embedded directly in the connection
	marker      orderMarker  // of the reading goroutine alone
}

func (c *orderConn) Read(p []byte) (int, error) {
	n, err := c.TCPConn.Read(p)
	if n > 0 && c.marker.state != orderDone {
		c.marker.feed(c, p[:n])
	}
	return n, err
}

func (c *orderConn) push(s *orderSlot) {
	if !c.hasOverflow.Load() && c.slot.CompareAndSwap(nil, s) {
		return
	}
	c.mu.Lock()
	c.hasOverflow.Store(true)
	if prev := c.slot.Swap(nil); prev != nil {
		c.heads = append(c.heads, prev)
	}
	c.heads = append(c.heads, s)
	c.mu.Unlock()
}

// take returns the marked head slot matching method and target, skipping any
// earlier heads that reached no handler (such as `OPTIONS *`), or nil.
func (c *orderConn) take(method, target string) *orderSlot {
	if !c.hasOverflow.Load() {
		if s := c.slot.Swap(nil); s != nil {
			if s.matches(method, target) {
				return s
			}
			c.release(s)
		}
		if !c.hasOverflow.Load() {
			return nil
		}
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	if prev := c.slot.Swap(nil); prev != nil {
		c.heads = append(c.heads, prev)
	}
	for i := c.qHead; i < len(c.heads); i++ {
		s := c.heads[i]
		if s.matches(method, target) {
			for j := c.qHead; j < i; j++ {
				skipped := c.heads[j]
				c.heads[j] = nil
				c.release(skipped)
			}
			c.heads[i] = nil
			c.qHead = i + 1
			if c.qHead == len(c.heads) {
				c.heads = c.heads[:0]
				c.qHead = 0
				c.hasOverflow.Store(false)
			}
			return s
		}
	}
	return nil
}

// release recycles a head slot after its request ends.
func (c *orderConn) release(s *orderSlot) {
	if s == nil {
		return
	}
	s.buf = s.buf[:0]
	c.recycle.CompareAndSwap(nil, s)
}

// takeRequestHead returns the connection and marked head slot for a served
// HTTP/1.x request, or (nil, nil) when unmarked.
func takeRequestHead(c *orderConn, r *http.Request) (*orderConn, *orderSlot) {
	if c == nil || r.ProtoMajor != 1 {
		return nil, nil
	}
	slot := c.take(r.Method, r.RequestURI)
	if slot == nil {
		return nil, nil
	}
	return c, slot
}

const (
	orderHeadLines = iota // the request line and header lines
	orderBody             // `left` bytes of a body
	orderChunkLine        // a chunk's size line
	orderChunkData        // `left` bytes of a chunk
	orderChunkEnd         // the CRLF after a chunk, `left` bytes of it
	orderTrailer          // the trailer lines
	orderDone             // not followed any more
)

// orderLimit is the most of a head net/http reads, MaxHeaderBytes and its
// slop.
const orderLimit = http.DefaultMaxHeaderBytes + 4096

type orderMarker struct {
	state   int
	left    int64
	slot    *orderSlot // buffer holding the current head, chunk line, or trailer line
	inlined int        // how many of c.inline have been claimed
	line    int        // where the head's current line starts inside slot.buf
	// the framing headers of the head
	lengthBuf [20]byte
	lengthLen uint8
	lengthStr string // fallback only if Content-Length exceeds 20 bytes
	lengths   int
	codings   int
	chunked   bool
	upgrade   bool
}

func (m *orderMarker) ensureSlot(c *orderConn) {
	if m.slot != nil {
		return
	}
	if s := c.recycle.Swap(nil); s != nil {
		m.slot = s
		return
	}
	if m.inlined < len(c.inline) {
		m.slot = &c.inline[m.inlined]
		m.inlined++
		return
	}
	m.slot = &orderSlot{}
}

func (m *orderMarker) inspectHeaderLine(line []byte) {
	// only three names frame the body: the others are not looked into
	colon := bytes.IndexByte(line, ':')
	if colon != len("content-length") && colon != len("transfer-encoding") && colon != len("upgrade") {
		return
	}
	name, value := line[:colon], bytes.Trim(line[colon+1:], " \t")
	switch {
	case orderIs(name, "content-length"):
		if m.lengths > 0 {
			same := false
			if m.lengthStr != "" {
				same = m.lengthStr == string(value)
			} else {
				same = len(value) == int(m.lengthLen) && string(m.lengthBuf[:m.lengthLen]) == string(value)
			}
			if !same {
				m.state = orderDone
				return
			}
		} else if len(value) <= len(m.lengthBuf) {
			m.lengthLen = uint8(copy(m.lengthBuf[:], value))
		} else {
			m.lengthStr = string(value)
		}
		m.lengths++
	case orderIs(name, "transfer-encoding"):
		m.chunked = orderIs(value, "chunked")
		m.codings++
	case orderIs(name, "upgrade"):
		m.upgrade = true
	}
}

func (m *orderMarker) feed(c *orderConn, p []byte) {
	for len(p) > 0 && m.state != orderDone {
		switch m.state {
		case orderBody, orderChunkData:
			n := min(int64(len(p)), m.left)
			p, m.left = p[n:], m.left-n
			if m.left == 0 && m.state == orderBody {
				m.state = orderHeadLines
			} else if m.left == 0 {
				m.state, m.left = orderChunkEnd, 2
			}
		case orderChunkEnd:
			if p[0] != "\r\n"[2-m.left] {
				m.state = orderDone
				return
			}
			p, m.left = p[1:], m.left-1
			if m.left == 0 {
				m.state = orderChunkLine
			}
		case orderHeadLines:
			m.ensureSlot(c)
			buf := m.slot.buf
			// Complete a partial line already sitting in buf before batching.
			if len(buf) > m.line {
				i := bytes.IndexByte(p, '\n')
				if i < 0 {
					if len(buf)+len(p) > orderLimit {
						m.state = orderDone
						return
					}
					m.slot.buf = append(buf, p...)
					return
				}
				if len(buf)+i+1 > orderLimit {
					m.state = orderDone
					return
				}
				m.slot.buf, p = append(buf, p[:i+1]...), p[i+1:]
				m.headLineEnded(c)
				continue
			}
			// Batch complete lines from p and copy once when the head ends or p runs out.
			start := 0
			ended := false
			for start < len(p) && m.state == orderHeadLines {
				rel := bytes.IndexByte(p[start:], '\n')
				if rel < 0 {
					if len(buf)+len(p) > orderLimit {
						m.state = orderDone
						return
					}
					m.slot.buf = append(buf, p...)
					m.line = len(buf) + start
					return
				}
				end := start + rel + 1
				if len(buf)+end > orderLimit {
					m.state = orderDone
					return
				}
				if m.line+start > 0 {
					line := orderTrim(p[start:end])
					if len(line) == 0 {
						m.slot.buf = append(buf, p[:end]...)
						p = p[end:]
						m.headEnded(c)
						ended = true
						break
					}
					m.inspectHeaderLine(line)
				}
				start = end
			}
			if ended {
				continue
			}
			if m.state == orderDone {
				return
			}
			m.slot.buf = append(buf, p...)
			m.line = len(m.slot.buf)
			return
		default:
			m.ensureSlot(c)
			i := bytes.IndexByte(p, '\n')
			if i < 0 {
				m.slot.buf = append(m.slot.buf, p...)
				p = nil
			} else {
				m.slot.buf, p = append(m.slot.buf, p[:i+1]...), p[i+1:]
			}
			if len(m.slot.buf) > orderLimit {
				m.state = orderDone
				return
			}
			if i >= 0 {
				m.lineEnded()
			}
		}
	}
}

func (m *orderMarker) headLineEnded(c *orderConn) {
	line := orderTrim(m.slot.buf[m.line:])
	switch {
	case m.line > 0 && len(line) == 0:
		m.headEnded(c)
		return
	case m.line > 0:
		m.inspectHeaderLine(line)
	}
	m.line = len(m.slot.buf)
}

// lineEnded takes the chunk or trailer line that ends `slot.buf`.
func (m *orderMarker) lineEnded() {
	switch m.state {
	case orderChunkLine:
		m.chunkLine(m.slot.buf)
		m.slot.buf = m.slot.buf[:0]
	case orderTrailer:
		if len(orderTrim(m.slot.buf)) == 0 {
			m.state = orderHeadLines
		}
		m.slot.buf = m.slot.buf[:0]
	}
}

// headEnded keeps the head in `slot` and follows its body as net/http
// frames it (transfer.go).
func (m *orderMarker) headEnded(c *orderConn) {
	slot := m.slot
	buf := slot.buf
	first, _, _ := bytes.Cut(buf, []byte("\n"))
	method, rest, ok1 := bytes.Cut(orderTrim(first), []byte(" "))
	target, proto, ok2 := bytes.Cut(rest, []byte(" "))
	lengthBuf, lengthLen, lengthStr := m.lengthBuf, m.lengthLen, m.lengthStr
	lengths, codings, chunked, upgrade := m.lengths, m.codings, m.chunked, m.upgrade
	inlined, state := m.inlined, m.state
	*m = orderMarker{inlined: inlined, state: state}
	if !ok1 || !ok2 || len(proto) < 7 || string(proto[:7]) != "HTTP/1." {
		slot.buf = buf[:0]
		m.slot = slot
		m.state = orderDone
		return
	}
	slot.mEnd = len(method)
	slot.tStart = len(method) + 1
	slot.tEnd = slot.tStart + len(target)
	http11 := string(proto) != "HTTP/1.0"
	isConnect := string(method) == "CONNECT"
	c.push(slot)
	switch {
	case upgrade || isConnect:
		m.state = orderDone
	case http11 && codings > 0:
		if codings > 1 || !chunked {
			m.state = orderDone
		} else {
			m.state = orderChunkLine
		}
	case lengths > 0:
		var n uint64
		var ok bool
		if lengthStr != "" {
			var err error
			n, err = strconv.ParseUint(lengthStr, 10, 63)
			ok = err == nil
		} else {
			n, ok = parseContentLengthBytes(lengthBuf[:lengthLen])
		}
		if !ok {
			m.state = orderDone
		} else if n > 0 {
			m.state, m.left = orderBody, int64(n)
		}
	}
}

func parseContentLengthBytes(b []byte) (uint64, bool) {
	if len(b) == 0 {
		return 0, false
	}
	var n uint64
	const maxInt64 = 1<<63 - 1
	for _, c := range b {
		if c < '0' || c > '9' {
			return 0, false
		}
		d := uint64(c - '0')
		if n > (maxInt64-d)/10 {
			return 0, false
		}
		n = n*10 + d
	}
	return n, true
}

// chunkLine follows a chunk's size line, as net/http's chunked reader
// reads it.
func (m *orderMarker) chunkLine(line []byte) {
	// CRLF, and no CR before it
	if len(line) < 2 || bytes.IndexByte(line, '\r') != len(line)-2 || len(line)-2 >= 4096 {
		m.state = orderDone
		return
	}
	size, _, _ := bytes.Cut(bytes.TrimRight(line[:len(line)-2], " \t"), []byte(";"))
	n, err := strconv.ParseUint(string(size), 16, 64)
	switch {
	case err != nil || len(size) > 16:
		m.state = orderDone
	case n == 0:
		m.state = orderTrailer
	default:
		m.state, m.left = orderChunkData, int64(n)
	}
}

func orderTrim(line []byte) []byte {
	if n := len(line); n > 0 && line[n-1] == '\n' {
		line = line[:n-1]
	}
	if n := len(line); n > 0 && line[n-1] == '\r' {
		line = line[:n-1]
	}
	return line
}

func orderIs(name []byte, want string) bool {
	if len(name) != len(want) {
		return false
	}
	for i := 0; i < len(want); i++ {
		c := name[i]
		if c >= 'A' && c <= 'Z' {
			c += 'a' - 'A'
		}
		if c != want[i] {
			return false
		}
	}
	return true
}

// orderedHeaders are the headers in the order of the raw head, values
// from net/http's request; nil unless they are all the request has.
func orderedHeaders(r *http.Request, head []byte) *Record {
	h := newRecord(len(r.Header) + 1)
	found := 0
	_, lines, _ := bytes.Cut(head, []byte("\n"))
	for len(lines) > 0 {
		var line []byte
		line, lines, _ = bytes.Cut(lines, []byte("\n"))
		raw, _, ok := bytes.Cut(line, []byte(":"))
		if !ok || len(raw) == 0 || raw[0] == ' ' || raw[0] == '\t' {
			continue
		}
		rawName := string(raw)
		name := strings.ToLower(rawName)
		if h.index(name) >= 0 {
			continue
		}
		switch name {
		case "host":
			if r.Host != "" {
				h.put(name, r.Host)
			}
		case "transfer-encoding":
			if len(r.TransferEncoding) > 0 {
				h.put(name, strings.Join(r.TransferEncoding, ", "))
			}
		default:
			values, ok := r.Header[textproto.CanonicalMIMEHeaderKey(rawName)]
			if !ok {
				continue // dropped by net/http, as Content-Length beside chunked
			}
			sep := ", "
			if name == "cookie" {
				sep = "; "
			}
			h.put(name, strings.Join(values, sep))
			found++
		}
	}
	if found != len(r.Header) {
		return nil
	}
	return h
}
