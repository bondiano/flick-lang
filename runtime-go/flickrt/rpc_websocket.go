package flickrt

import (
	"bufio"
	"context"
	"crypto/rand"
	"crypto/sha1"
	"crypto/tls"
	"encoding/base64"
	"encoding/binary"
	"errors"
	"io"
	"net"
	"net/http"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode/utf8"
)

// WebSockets as RFC 6455 has them, enough for the messages of RPC: text
// and binary messages, fragmented or not, pings answered, a close
// answered and sent with its code. A client masks what it sends.

const wsGUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

// wsMaxMessage is the largest message read: 16 MiB and room for a frame's
// own bytes. The JS runtime's WEB_SOCKET_MAX_PAYLOAD is the same limit, and
// a test keeps the RPC parser's buffer within it.
const wsMaxMessage = 16<<20 + 1<<16

var errTooBig = errors.New("the message is too big")

var errBadFrame = errors.New("a WebSocket frame the protocol does not allow")

// errTooManyFrames bounds the frames one message may be read in, so that a
// peer cannot hold the reader in a loop of empty fragments or control frames.
var errTooManyFrames = errors.New("too many frames in one message")

// maxFramesPerMessage is far above what a real client sends: `ws` fragments a
// message by its own chunking, and a faithful one pings far less often.
const maxFramesPerMessage = 1 << 16

// closeFailure is a close frame whose code reports that the connection
// failed, as `WebSocketReceive` reports it: an orderly close is `None`.
type closeFailure uint16

func (e closeFailure) Error() string {
	return "the connection failed with the close code " + strconv.Itoa(int(e))
}

// orderlyClose is whether a close of `code` ends the connection normally, so
// that `receive` answers `None`. The JS runtime's `orderlyClose` has the same
// table: 1000 and 1001 are a close, 1005 and 1006 a connection that went
// without one, and 3000-4999 are the application's own.
func orderlyClose(code uint16) bool {
	switch {
	case code == 1000 || code == 1001 || code == 1005 || code == 1006:
		return true
	case code >= 3000 && code <= 4999:
		return true
	default:
		return false
	}
}

type wsConn struct {
	conn   net.Conn
	r      *bufio.Reader
	client bool // a client masks its frames
	wmu    sync.Mutex
	closed bool
}

func wsAccept(key string) string {
	h := sha1.Sum([]byte(key + wsGUID))
	return base64.StdEncoding.EncodeToString(h[:])
}

// writeFrame writes one frame of `op` with `payload`.
func (c *wsConn) writeFrame(op byte, payload []byte) error {
	c.wmu.Lock()
	defer c.wmu.Unlock()
	return c.writeFrameLocked(op, payload)
}

// writeFrameLocked is [`writeFrame`] under a lock the caller holds.
func (c *wsConn) writeFrameLocked(op byte, payload []byte) error {
	if c.closed {
		return net.ErrClosed
	}
	head := make([]byte, 2, 14)
	head[0] = 0x80 | op
	n := len(payload)
	switch {
	case n < 126:
		head[1] = byte(n)
	case n <= 0xFFFF:
		head[1] = 126
		head = binary.BigEndian.AppendUint16(head, uint16(n))
	default:
		head[1] = 127
		head = binary.BigEndian.AppendUint64(head, uint64(n))
	}
	if c.client {
		head[1] |= 0x80
		var mask [4]byte
		if _, err := rand.Read(mask[:]); err != nil {
			return err
		}
		head = append(head, mask[:]...)
		masked := make([]byte, n)
		for i := range payload {
			masked[i] = payload[i] ^ mask[i%4]
		}
		payload = masked
	}
	if op == 8 {
		c.closed = true
	}
	_, err := c.conn.Write(append(head, payload...))
	return err
}

// writeControl writes a control frame — a pong — with a deadline, so a peer
// that does not read its replies cannot hold the reader. The deadline is set
// and cleared under the write lock, so it is never another frame's.
func (c *wsConn) writeControl(op byte, payload []byte) error {
	c.wmu.Lock()
	defer c.wmu.Unlock()
	c.conn.SetWriteDeadline(time.Now().Add(time.Second))
	defer c.conn.SetWriteDeadline(time.Time{})
	return c.writeFrameLocked(op, payload)
}

// write sends a message: text for JSON, binary for bytes.
func (c *wsConn) write(data []byte, text bool) error {
	if text {
		return c.writeFrame(1, data)
	}
	return c.writeFrame(2, data)
}

// shut sends a close frame of `code` and closes the connection.
func (c *wsConn) shut(code uint16) {
	// A peer that stopped reading cannot hold owner shutdown indefinitely.
	// The deadline is set twice: before the write's lock, so a write already
	// stalled on the peer is ended too, and again under it, since that
	// write's own cleanup may have cleared it before the close went out.
	c.conn.SetWriteDeadline(time.Now().Add(time.Second))
	c.wmu.Lock()
	c.conn.SetWriteDeadline(time.Now().Add(time.Second))
	c.writeFrameLocked(8, binary.BigEndian.AppendUint16(nil, code))
	c.wmu.Unlock()
	c.conn.Close()
}

// read is the next message, after the control frames before it.
func (c *wsConn) read() ([]byte, error) {
	_, data, err := c.readMessage()
	return data, err
}

// readMessage is the next message and the op of its first frame: text (1)
// or binary (2), after the control frames before it.
func (c *wsConn) readMessage() (byte, []byte, error) {
	var message []byte
	opening := byte(0)
	text := false
	var pending []byte
	for frames := 0; ; {
		frames++
		if frames > maxFramesPerMessage {
			c.shut(1008)
			return 0, nil, errTooManyFrames
		}
		var head [2]byte
		if _, err := io.ReadFull(c.r, head[:]); err != nil {
			if err == io.EOF && opening != 0 {
				// The peer went in the middle of a message: not a close.
				return 0, nil, io.ErrUnexpectedEOF
			}
			return 0, nil, err
		}
		fin := head[0]&0x80 != 0
		op, n := head[0]&0x0F, uint64(head[1]&0x7F)
		if head[0]&0x70 != 0 {
			// No extension is negotiated, so RSV1-3 must be clear (5.2).
			c.shut(1002)
			return 0, nil, errBadFrame
		}
		// A client masks every frame it sends, and a server none (5.1).
		masked := head[1]&0x80 != 0
		if masked == c.client {
			c.shut(1002)
			return 0, nil, errBadFrame
		}
		switch n {
		case 126:
			var b [2]byte
			if _, err := io.ReadFull(c.r, b[:]); err != nil {
				return 0, nil, err
			}
			length := uint64(binary.BigEndian.Uint16(b[:]))
			if length < 126 {
				c.shut(1002)
				return 0, nil, errBadFrame
			}
			n = length
		case 127:
			var b [8]byte
			if _, err := io.ReadFull(c.r, b[:]); err != nil {
				return 0, nil, err
			}
			length := binary.BigEndian.Uint64(b[:])
			// The top bit is reserved, and 64-bit lengths are only for the
			// values 16-bit ones cannot hold (5.2).
			if length&(1<<63) != 0 || length < 1<<16 {
				c.shut(1002)
				return 0, nil, errBadFrame
			}
			n = length
		}
		if op >= 8 && (!fin || n > 125 || op > 10) {
			// A control frame is unfragmented, at most 125 bytes, and one
			// of close, ping or pong (5.5).
			c.shut(1002)
			return 0, nil, errBadFrame
		}
		if n > wsMaxMessage || uint64(len(message))+n > wsMaxMessage {
			c.shut(1009)
			return 0, nil, errTooBig
		}
		var mask [4]byte
		if masked {
			if _, err := io.ReadFull(c.r, mask[:]); err != nil {
				return 0, nil, err
			}
		}
		payload := make([]byte, n)
		if _, err := io.ReadFull(c.r, payload); err != nil {
			return 0, nil, err
		}
		if masked {
			for i := range payload {
				payload[i] ^= mask[i%4]
			}
		}
		switch op {
		case 8:
			code, ok := closeCode(payload)
			if !ok {
				c.shut(1002)
				return 0, nil, errBadFrame
			}
			var reason []byte
			if len(payload) > 2 {
				reason = payload[2:]
			}
			if !utf8.Valid(reason) {
				c.shut(1007)
				return 0, nil, errBadFrame
			}
			c.shut(code)
			if !orderlyClose(code) {
				return 0, nil, closeFailure(code)
			}
			return 0, nil, io.EOF
		case 9:
			// A peer that pings and does not read cannot hold this read for
			// longer than a pong takes to go out.
			if err := c.writeControl(10, payload); err != nil {
				return 0, nil, err
			}
			continue
		case 10:
			continue
		}
		if opening == 0 {
			// The first data frame opens a message: text (1) or binary (2).
			if op != 1 && op != 2 {
				c.shut(1002)
				return 0, nil, errBadFrame
			}
			opening = op
			text = op == 1
		} else if op != 0 {
			// The frames after it continue that message (5.4).
			c.shut(1002)
			return 0, nil, errBadFrame
		}
		if text {
			var ok bool
			pending, ok = textChunk(pending, payload, fin)
			if !ok {
				c.shut(1007)
				return 0, nil, errBadFrame
			}
		}
		message = append(message, payload...)
		if fin {
			return opening, message, nil
		}
	}
}

// textChunk checks the next fragment of a text message: `pending` is the
// incomplete rune the fragment before left, and `final` whether this one
// ends the message. It returns the bytes still incomplete, or false when
// the message is not UTF-8 (8.1).
func textChunk(pending, fragment []byte, final bool) ([]byte, bool) {
	buf := make([]byte, 0, len(pending)+len(fragment))
	buf = append(buf, pending...)
	buf = append(buf, fragment...)
	for len(buf) > 0 {
		if !utf8.FullRune(buf) {
			if final {
				return nil, false
			}
			return buf, true
		}
		r, size := utf8.DecodeRune(buf)
		if r == utf8.RuneError && size == 1 {
			return nil, false
		}
		buf = buf[size:]
	}
	return nil, true
}

// closeCode is the code of a close frame's body, 1000 when it has none, and
// whether the endpoint may send it (5.5.1, 7.4).
func closeCode(body []byte) (uint16, bool) {
	switch len(body) {
	case 0:
		return 1000, true
	case 1:
		return 0, false
	}
	code := binary.BigEndian.Uint16(body)
	return code, validCloseCode(code)
}

// validCloseCode is whether `code` may go in a close frame: the protocol's
// codes, the registered ones, and the application ranges (7.4).
func validCloseCode(code uint16) bool {
	switch {
	case code >= 1000 && code <= 1003:
		return true
	case code >= 1007 && code <= 1014:
		return true
	case code >= 3000 && code <= 4999:
		return true
	default:
		return false
	}
}

// websocket answers a GET with the request's connection taken over as a
// WebSocket whose messages carry the calls of its client; the server's
// stopping closes it.
func (s *rpcServer) websocket(ser *rpcSerialization, q *ServerRequest) Value {
	var hr *http.Request
	if q.src != nil {
		hr = q.src.r
	}
	key, refused := wsRequest(hr)
	if refused != nil {
		return refused
	}
	headers := headerPairs(q.headerRecord())
	resp := newResponse(101, "", false, nil, nil, nil, false)
	resp.upgrade = func(conn net.Conn, rw *bufio.ReadWriter, stopping <-chan struct{}) {
		accept := wsAccept(key)
		rw.WriteString("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: " + accept + "\r\n\r\n")
		if rw.Flush() != nil {
			return
		}
		ws := &wsConn{conn: conn, r: rw.Reader}
		ended := make(chan struct{})
		defer close(ended)
		go func() {
			select {
			case <-stopping:
				ws.shut(1000)
			case <-ended:
			}
		}()
		s.serveSocket(ser, headers, ws)
	}
	return resp
}

func (s *rpcServer) websocketHandler(ser *rpcSerialization) Value {
	return Fn(func(fb *Fiber, r Value) Value {
		return Eff(func(*Fiber) Value { return s.websocket(ser, requestOf(r)) })
	})
}

// rpcSocket is a connection whose messages carry calls: a WebSocket, or
// TCP whose bytes the serialization frames.
type rpcSocket interface {
	read() ([]byte, error)
	write(data []byte, text bool) error
	shut(code uint16)
}

type tcpSocket struct {
	conn net.Conn
	buf  []byte
	wmu  sync.Mutex
}

func (t *tcpSocket) read() ([]byte, error) {
	n, err := t.conn.Read(t.buf)
	if n > 0 {
		return append([]byte(nil), t.buf[:n]...), nil
	}
	return nil, err
}

func (t *tcpSocket) write(data []byte, _ bool) error {
	t.wmu.Lock()
	defer t.wmu.Unlock()
	_, err := t.conn.Write(data)
	return err
}

func (t *tcpSocket) shut(uint16) { t.conn.Close() }

// lockedParser is a parser a socket's reader and its writers share.
type lockedParser struct {
	mu sync.Mutex
	p  rpcParser
}

func (l *lockedParser) decode(data []byte) ([]Value, error) {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.p.decode(data)
}

func (l *lockedParser) encode(msgs []Value, many bool) []byte {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.p.encode(msgs, many)
}

// serveSocket answers the calls of the socket's messages until it closes,
// each message written as one of its own.
func (s *rpcServer) serveSocket(ser *rpcSerialization, headers []Value, sock rpcSocket) {
	parser := &lockedParser{p: ser.parser()}
	text := !ser.binary
	send := func(m Value) {
		if b := parser.encode([]Value{m}, false); b != nil {
			sock.write(b, text)
		}
	}
	conn := s.connect(ser, headers, true, send, func() { sock.shut(1000) })
	// the calls end, those that cannot be interrupted at their end, before the socket goes
	defer func() {
		conn.abort()
		<-conn.done
	}()
	for {
		data, err := sock.read()
		if err != nil {
			return
		}
		msgs, err := parser.decode(data)
		if errors.Is(err, errMaxBuffer) {
			sock.shut(1009)
			return
		}
		if err != nil {
			conn.defect(errorDefect(err))
		}
		for _, m := range msgs {
			conn.receive(m)
		}
	}
}

// dialSocket opens a client's connection to `url`: `ws://`, `wss://` or
// `tcp://`, in a fiber whose interruption stops it.
func dialSocket(fb *Fiber, transport rpcTransport, rawURL string) (rpcSocket, error) {
	u, ok := parseURL(rawURL)
	if !ok || !u.hasHost {
		return nil, errors.New("Invalid URL: " + rawURL)
	}
	secure := u.scheme == "wss" || u.scheme == "https"
	port := u.port
	if port == "" {
		port = map[bool]string{true: "443", false: "80"}[secure]
	}
	address := net.JoinHostPort(strings.Trim(u.host, "[]"), port)
	return acquireRPCSocket(fb, func(ctx Context) (rpcSocket, error) {
		var d net.Dialer
		conn, err := d.DialContext(ctx, "tcp", address)
		if err != nil {
			return nil, err
		}
		if transport == "tcp" {
			return &tcpSocket{conn: conn, buf: make([]byte, 64<<10)}, nil
		}
		stop := context.AfterFunc(ctx, func() { conn.Close() })
		defer stop()
		if secure {
			tc := tls.Client(conn, &tls.Config{ServerName: strings.Trim(u.host, "[]")})
			if err := tc.HandshakeContext(ctx); err != nil {
				conn.Close()
				return nil, err
			}
			conn = tc
		}
		ws, err := wsHandshake(conn, u)
		if err != nil {
			conn.Close()
			return nil, err
		}
		return ws, nil
	})
}

// wsHandshake asks the server at `u` for a WebSocket over `conn`.
func wsHandshake(conn net.Conn, u *webURL) (*wsConn, error) {
	var nonce [16]byte
	rand.Read(nonce[:])
	key := base64.StdEncoding.EncodeToString(nonce[:])
	path, host := u.path, u.host
	if path == "" {
		path = "/"
	}
	if u.hasQuery {
		path += "?" + u.query
	}
	if u.port != "" {
		host += ":" + u.port
	}
	req := "GET " + path + " HTTP/1.1\r\nHost: " + host + "\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" +
		"Sec-WebSocket-Key: " + key + "\r\nSec-WebSocket-Version: 13\r\n\r\n"
	if _, err := io.WriteString(conn, req); err != nil {
		return nil, err
	}
	r := bufio.NewReader(conn)
	res, err := http.ReadResponse(r, &http.Request{Method: "GET"})
	if err != nil {
		return nil, err
	}
	if res.StatusCode != 101 ||
		!headerHasToken(strings.Join(res.Header.Values("Upgrade"), ","), "websocket") ||
		!headerHasToken(strings.Join(res.Header.Values("Connection"), ","), "upgrade") ||
		res.Header.Get("Sec-WebSocket-Accept") != wsAccept(key) ||
		res.Header.Get("Sec-WebSocket-Extensions") != "" ||
		res.Header.Get("Sec-WebSocket-Protocol") != "" {
		return nil, errors.New("Unexpected server response: " + strconv.Itoa(res.StatusCode))
	}
	return &wsConn{conn: conn, r: r, client: true}, nil
}

// RpcListenTcp serves the group on TCP until the innermost owner closes.
func RpcListenTcp(fb *Fiber, options, group, handlers Value) Value {
	o := record(options)
	ser := serializationOf(o.Get("serialization"))
	if !ser.framed {
		return Fail(rpcServeError("TCP needs a serialization that frames its messages, such as `Rpc.ndjson`"))
	}
	srv := newRPCServer(fb, groupOf(group), rpcHandlers(groupOf(group), handlers))
	host, port := o.Get("host").(string), int(o.Get("port").(float64))
	l, err := net.Listen("tcp", net.JoinHostPort(host, strconv.Itoa(port)))
	if err != nil {
		return Fail(rpcServeError(err.Error()))
	}
	concurrent.Store(true)
	go func() {
		for {
			conn, err := l.Accept()
			if err != nil {
				return
			}
			go srv.serveSocket(ser, nil, &tcpSocket{conn: conn, buf: make([]byte, 64<<10)})
		}
	}()
	fb.owner.onClose(fb, func(*Fiber) { l.Close() })
	return &rpcListening{float64(l.Addr().(*net.TCPAddr).Port)}
}
