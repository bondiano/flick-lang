package flickrt

import (
	"bufio"
	"encoding/base64"
	"errors"
	"io"
	"net"
	"net/http"
	"strings"
	"sync/atomic"
)

// WebSockets of a server's own handlers: `Http.ServerResponse.websocket`
// answers a request that asks for one with the connection taken over (as
// `upgrades` does for RPC), and its handler runs in a fiber of its own, so
// that a defect ends one connection and leaves the server serving the rest.
// The message operations block their fiber, and the server's stopping closes
// the socket, which ends whatever the handler waits for.

var (
	wsErrorTag   = Tag("Http.WebSocket.WebSocketError.WebSocketError")
	wsTextTag    = Tag("Http.WebSocket.Message.Text")
	wsBinaryTag  = Tag("Http.WebSocket.Message.Binary")
	wsNotSocket  = errors.New("not a WebSocket request")
	wsBusySocket = errors.New("another fiber of the handler reads this connection")
	wsClosed     = errors.New("the connection is closed")
)

// wsSocket is a WebSocket a handler serves.
type wsSocket struct {
	ws *wsConn
	// reading is held while a fiber reads a message, so that two fibers of a
	// handler never interleave frames.
	reading atomic.Bool
	// closed is set once a close frame went out; sending then fails.
	closed atomic.Bool
	// pending holds an in-flight readMessage goroutine across fiber interruptions,
	// so a second reader never races on ws.r. Protected by reading.
	pending chan wsRead
}

type wsRead struct {
	op   byte
	data []byte
	err  error
}

func newSocket(conn net.Conn, r *bufio.Reader) *wsSocket {
	return &wsSocket{ws: &wsConn{conn: conn, r: r}}
}

// next is the next message, the error of a connection that failed, and
// `io.EOF` once the peer closed the connection. It blocks the fiber, and
// fails with the fiber's interruption when the fiber is asked to stop.
func (s *wsSocket) next(fb *Fiber) ([]byte, byte, error) {
	if !s.reading.CompareAndSwap(false, true) {
		return nil, 0, wsBusySocket
	}
	defer s.reading.Store(false)
	if s.pending == nil {
		read := make(chan wsRead, 1)
		s.pending = read
		go func() {
			op, data, err := s.ws.readMessage()
			read <- wsRead{op, data, err}
		}()
	}
	signal := signalOf(fb)
	done := park(fb, nil)
	select {
	case r := <-s.pending:
		s.pending = nil
		done()
		return r.data, r.op, r.err
	case <-signal:
		done()
		panic(fb.state.stopped())
	}
}

// send writes a message: text for text, binary otherwise.
func (s *wsSocket) send(data []byte, text bool) error {
	if s.closed.Load() {
		return wsClosed
	}
	op := byte(2)
	if text {
		op = 1
	}
	return s.ws.writeFrame(op, data)
}

// shut closes the connection with `code`, and asks the peer to close too.
// Only the first close goes out.
func (s *wsSocket) shut(code uint16) {
	if s.closed.Swap(true) {
		return
	}
	s.ws.shut(code)
}

func wsFail(message string) Value { return Fail(NewData(wsErrorTag, message)) }

// headerHasToken reports whether a comma-separated header lists `token`.
func headerHasToken(header, token string) bool {
	for _, part := range strings.Split(header, ",") {
		if strings.EqualFold(strings.TrimSpace(part), token) {
			return true
		}
	}
	return false
}

// wsRequest checks the handshake of a request that asks for a WebSocket, the
// way RFC 6455, 4.2.1 has it, and gives its key. It answers with the refusal
// otherwise: 400 for a request that is not one, 426 for a version it does
// not speak. Both paths that take a connection over - `websocket` of a
// response and of RPC's sockets - come through here, so neither is weaker.
//
// Upgrade and Connection may list other protocols, and a header may come in
// more than one line, so both are read as token lists.
func wsRequest(request *http.Request) (string, *ServerResponse) {
	refuse := func() (string, *ServerResponse) {
		return "", bodyResponse(noOptions, 400, nil, *textBody(wsNotSocket.Error(), "text/plain"))
	}
	if request == nil || request.Method != http.MethodGet || request.ProtoMajor != 1 || request.ProtoMinor != 1 {
		return refuse()
	}
	upgrade := strings.Join(request.Header.Values("Upgrade"), ",")
	connection := strings.Join(request.Header.Values("Connection"), ",")
	// Exactly one key (4.2.1): a request with two cannot be answered with
	// one accept.
	keys := request.Header.Values("Sec-WebSocket-Key")
	if len(keys) != 1 || !headerHasToken(upgrade, "websocket") || !headerHasToken(connection, "upgrade") {
		return refuse()
	}
	key := keys[0]
	if versions := strings.Join(request.Header.Values("Sec-WebSocket-Version"), ","); !headerHasToken(versions, "13") {
		headers := record(Rec("Sec-WebSocket-Version", "13"))
		return "", bodyResponse(noOptions, 426, headers, *textBody("unsupported WebSocket version", "text/plain"))
	}
	if decoded, err := base64.StdEncoding.DecodeString(key); err != nil || len(decoded) != 16 {
		return refuse()
	}
	// The body of the request before the upgrade is not a WebSocket frame:
	// read it, so none of it is left for the socket's reader.
	if request.Body != nil {
		n, err := io.Copy(io.Discard, io.LimitReader(request.Body, wsMaxMessage+1))
		if err != nil {
			return refuse()
		}
		if n > wsMaxMessage {
			return "", bodyResponse(noOptions, 413, nil, *textBody("the request body is too big", "text/plain"))
		}
	}
	return key, nil
}

// WebSocketResponse is `Http.ServerResponse.websocket`: the response that
// takes the request's connection over. A request that asks for no WebSocket
// is answered with 400, as RPC's sockets are.
func WebSocketResponse(fb *Fiber, handler Value) Value {
	var request *http.Request
	if v, ok := fb.env.get(serverRequestKey); ok {
		request = requestOf(v).src.r
	}
	key, refused := wsRequest(request)
	if refused != nil {
		return refused
	}
	resp := newResponse(101, "", false, nil, nil, nil, true)
	resp.upgrade = func(conn net.Conn, rw *bufio.ReadWriter, stopping <-chan struct{}) {
		handshake := "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: " + wsAccept(key) + "\r\n\r\n"
		if _, err := rw.WriteString(handshake); err != nil || rw.Flush() != nil {
			return
		}
		socket := newSocket(conn, rw.Reader)
		// The handler is a fiber of its own: a defect it dies of is that
		// connection's, and the request's fiber only waits for it.
		served := fork(fb, fb.owner, Eff(func(inner *Fiber) Value {
			return Run(inner, Apply(inner, handler, socket))
		}), nil)
		ended := make(chan struct{})
		defer close(ended)
		go func() {
			select {
			case <-stopping:
				// the server stops: the socket goes first, so a fiber that
				// waits for a message ends
				socket.shut(1000)
				served.state.interrupt(fb.state.id)
			case <-ended:
			}
		}()
		// The request's fiber waits here, as it waits for a response to go
		// out: its interruption ends the connection too.
		defer func() {
			socket.shut(1000)
			// The handler's outcome is its own; a reader it left blocked is woken
			// by the close, and the fiber is joined before the connection is.
			stop(fb, served)
		}()
		wait(fb, served.done)
	}
	return resp
}

// WebSocketSendText sends a text message.
func WebSocketSendText(fb *Fiber, socket, text Value) Value {
	if err := socket.(*wsSocket).send([]byte(text.(string)), true); err != nil {
		return wsFail(err.Error())
	}
	return Unit
}

// WebSocketSendBytes sends a binary message.
func WebSocketSendBytes(fb *Fiber, socket, bytes Value) Value {
	if err := socket.(*wsSocket).send(bytesOf(bytes), false); err != nil {
		return wsFail(err.Error())
	}
	return Unit
}

// WebSocketReceive is the next message, `None` once the peer closed.
func WebSocketReceive(fb *Fiber, socket Value) Value {
	data, op, err := socket.(*wsSocket).next(fb)
	if err != nil {
		if errors.Is(err, io.EOF) || errors.Is(err, net.ErrClosed) {
			return None
		}
		return wsFail(err.Error())
	}
	if op == 1 {
		return Some(NewData(wsTextTag, string(data)))
	}
	return Some(NewData(wsBinaryTag, byteList(data)))
}

// WebSocketClose closes the connection with 1000.
func WebSocketClose(fb *Fiber, socket Value) Value {
	socket.(*wsSocket).shut(1000)
	return Unit
}
