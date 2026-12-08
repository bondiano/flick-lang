package flickrt

import (
	"bufio"
	"bytes"
	"encoding/binary"
	"fmt"
	"io"
	"net"
	"net/http"
	"strconv"
	"strings"
	"testing"
	"time"
)

// The key and the accept of RFC 6455, 1.3: the handshake of every test
// client, so that a wrong `wsAccept` never passes.
const (
	rfcKey    = "dGhlIHNhbXBsZSBub25jZQ=="
	rfcAccept = "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
)

// wsTestClient dials the server's address and completes the handshake by
// hand, so the test says what a client sends.
func wsTestClient(t *testing.T, addr string) *wsConn {
	t.Helper()
	conn, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatalf("dial: %v", err)
	}
	request := "GET /ws HTTP/1.1\r\nHost: " + addr + "\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" +
		"Sec-WebSocket-Key: " + rfcKey + "\r\nSec-WebSocket-Version: 13\r\n\r\n"
	if _, err := conn.Write([]byte(request)); err != nil {
		conn.Close()
		t.Fatalf("write handshake: %v", err)
	}
	r := bufio.NewReader(conn)
	head, err := http.ReadResponse(r, nil)
	if err != nil {
		conn.Close()
		t.Fatalf("read handshake: %v", err)
	}
	if head.StatusCode != http.StatusSwitchingProtocols {
		conn.Close()
		t.Fatalf("handshake answered %d", head.StatusCode)
	}
	// The RFC's example key and the accept it must be answered with, so a
	// wrong wsAccept fails here and not only in a browser.
	if accept := head.Header.Get("Sec-WebSocket-Accept"); accept != rfcAccept {
		conn.Close()
		t.Fatalf("Sec-WebSocket-Accept %q, want %q", accept, rfcAccept)
	}
	return &wsConn{conn: conn, r: r, client: true}
}

// serveSockets starts a server that answers with `handler` in the scope of a
// fiber of its own, and gives the address, the way to stop it, and the
// fiber the request's handler runs in.
func serveSockets(t *testing.T, handler Value) (address string, stop func()) {
	t.Helper()
	ready := make(chan string, 1)
	stopping := make(chan struct{})
	stopped := make(chan struct{})
	go func() {
		defer close(stopped)
		owned(rootFiber(), func(fb *Fiber, _ *Owner) Value {
			server := HttpServe(fb, Rec("host", "127.0.0.1", "port", 0.0, "gracefulShutdownTimeout", None), handler).(*HttpServer)
			ready <- server.listener.Addr().String()
			wait(fb, stopping)
			return Unit
		})
	}()
	address = <-ready
	return address, func() {
		close(stopping)
		<-stopped
	}
}

// A handler of a WebSocket echoes what it gets, text or bytes, and `None`
// ends it once the client closes the connection.
func echoSocket(fb *Fiber, socket Value) Value {
	for {
		next := WebSocketReceive(fb, socket)
		message, ok := some(next)
		if !ok {
			return Unit
		}
		if d := message.(*Data); d.Tag == wsTextTag {
			WebSocketSendText(fb, socket, d.Fields()[0])
		} else {
			WebSocketSendBytes(fb, socket, d.Fields()[0])
		}
	}
}

// socketHandler answers every request with a WebSocket whose handler is
// `socketHandler`.
func socketHandler(serve func(fb *Fiber, socket Value) Value) Value {
	return Fn(func(fb *Fiber, _ Value) Value {
		return Eff(func(fb *Fiber) Value {
			return WebSocketResponse(fb, Fn(func(fb *Fiber, socket Value) Value {
				return Eff(func(fb *Fiber) Value { return serve(fb, socket) })
			}))
		})
	})
}

// A handler sends and receives messages, and the connection ends when the
// client closes it.
func TestWebSocketEchoAndClose(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	if err := client.write([]byte("hello"), true); err != nil {
		t.Fatalf("write text: %v", err)
	}
	if text, err := client.read(); err != nil || string(text) != "hello" {
		t.Fatalf("echo: %q %v", text, err)
	}
	if err := client.write([]byte{1, 2, 3}, false); err != nil {
		t.Fatalf("write bytes: %v", err)
	}
	if binary, err := client.read(); err != nil || len(binary) != 3 || binary[0] != 1 {
		t.Fatalf("echo bytes: %v %v", binary, err)
	}
	client.shut(1000)
	if _, err := client.read(); err == nil {
		t.Fatal("a closed connection read on")
	}
}

// A text message keeps its own op, which the handler sees.
func TestWebSocketMessageOps(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(func(fb *Fiber, socket Value) Value {
		message, _ := some(WebSocketReceive(fb, socket))
		kind := "binary"
		if d := message.(*Data); d.Tag == wsTextTag {
			kind = "text"
		}
		WebSocketSendText(fb, socket, kind)
		WebSocketClose(fb, socket)
		return Unit
	}))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	if err := client.write([]byte("é"), true); err != nil {
		t.Fatalf("write: %v", err)
	}
	if kind, err := client.read(); err != nil || string(kind) != "text" {
		t.Fatalf("kind: %q %v", kind, err)
	}
	if _, err := client.read(); err == nil {
		t.Fatal("the close frame did not end the connection")
	}
}

// A defect of one connection's handler ends that connection alone: the
// server keeps serving sockets and plain requests.
func TestWebSocketHandlerDefectLeavesTheServerServing(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(func(fb *Fiber, socket Value) Value {
		panic("a defect of one socket")
	}))
	defer stop()
	first := wsTestClient(t, address)
	defer first.conn.Close()
	if _, err := first.read(); err == nil {
		t.Fatal("the defect did not close the connection")
	}
	response, err := http.Get("http://" + address + "/elsewhere")
	if err != nil {
		t.Fatalf("the server stopped serving: %v", err)
	}
	response.Body.Close()
	// the handler ran again and refused a plain request, so the server serves
	if response.StatusCode != http.StatusBadRequest {
		t.Fatalf("status %d", response.StatusCode)
	}
	second := wsTestClient(t, address)
	defer second.conn.Close()
	if err := second.write([]byte("still here"), true); err != nil {
		t.Fatalf("write to the next connection: %v", err)
	}
}

// Stopping the server with a connection open closes it, runs the handler's
// cleanup and finishes, without an uncaught interruption.
func TestWebSocketServerStopClosesConnections(t *testing.T) {
	serving := make(chan struct{})
	cleaned := make(chan struct{})
	address, stop := serveSockets(t, socketHandler(func(fb *Fiber, socket Value) Value {
		return owned(fb, func(fb *Fiber, owner *Owner) Value {
			owner.add(fb, func(*Fiber, *Cause) Value {
				close(cleaned)
				return Unit
			})
			close(serving)
			WebSocketReceive(fb, socket)
			return Unit
		})
	}))
	client := wsTestClient(t, address)
	defer client.conn.Close()
	<-serving
	stopped := make(chan struct{})
	go func() {
		defer close(stopped)
		stop()
	}()
	if _, err := client.read(); err == nil {
		t.Fatal("the connection read on after the server stopped")
	}
	select {
	case <-stopped:
	case <-time.After(10 * time.Second):
		t.Fatal("stopping the server did not finish")
	}
	select {
	case <-cleaned:
	default:
		t.Fatal("the connection's cleanup did not run")
	}
}

// A request that asks for no WebSocket is answered with 400.
func TestWebSocketResponseRefusesAPlainRequest(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(func(fb *Fiber, socket Value) Value { return Unit }))
	defer stop()
	response, err := http.Get("http://" + address + "/")
	if err != nil {
		t.Fatalf("get: %v", err)
	}
	defer response.Body.Close()
	if response.StatusCode != http.StatusBadRequest {
		t.Fatalf("status %d", response.StatusCode)
	}
}

// readFrame is the next frame of a connection, as a client reads one.
func readFrame(t *testing.T, r *bufio.Reader) (byte, []byte) {
	t.Helper()
	var head [2]byte
	if _, err := io.ReadFull(r, head[:]); err != nil {
		t.Fatalf("read frame head: %v", err)
	}
	n := uint64(head[1] & 0x7f)
	switch n {
	case 126:
		var b [2]byte
		if _, err := io.ReadFull(r, b[:]); err != nil {
			t.Fatalf("read frame length: %v", err)
		}
		n = uint64(binary.BigEndian.Uint16(b[:]))
	case 127:
		var b [8]byte
		if _, err := io.ReadFull(r, b[:]); err != nil {
			t.Fatalf("read frame length: %v", err)
		}
		n = binary.BigEndian.Uint64(b[:])
	}
	payload := make([]byte, n)
	if _, err := io.ReadFull(r, payload); err != nil {
		t.Fatalf("read frame payload: %v", err)
	}
	return head[0] & 0x0f, payload
}

// expectClose is a frame that closes the connection with `code`.
func expectClose(t *testing.T, r *bufio.Reader, code uint16) {
	t.Helper()
	op, payload := readFrame(t, r)
	if op != 8 {
		t.Fatalf("frame op %d, want a close", op)
	}
	if len(payload) < 2 || binary.BigEndian.Uint16(payload) != code {
		t.Fatalf("close %v, want code %d", payload, code)
	}
}

// expectClientClose is [`expectClose`] with a deadline, so a frame the server
// never sends fails the test instead of hanging it.
func expectClientClose(t *testing.T, client *wsConn, code uint16) {
	t.Helper()
	client.conn.SetReadDeadline(time.Now().Add(5 * time.Second))
	expectClose(t, client.r, code)
}

// writeClientFrame writes one frame of `op` with `payload`, optionally final
// and masked as a client's frames are.
func writeClientFrame(t *testing.T, conn net.Conn, op byte, payload []byte, fin, masked bool) {
	t.Helper()
	first := op
	if fin {
		first |= 0x80
	}
	head := []byte{first}
	switch n := len(payload); {
	case n < 126:
		head = append(head, byte(n))
	case n <= 0xffff:
		head = append(head, 126, byte(n>>8), byte(n))
	default:
		head = append(head, 127)
		head = binary.BigEndian.AppendUint64(head, uint64(n))
	}
	if masked {
		mask := [4]byte{1, 2, 3, 4}
		head[1] |= 0x80
		head = append(head, mask[:]...)
		masked := make([]byte, len(payload))
		for i := range payload {
			masked[i] = payload[i] ^ mask[i%4]
		}
		payload = masked
	}
	if _, err := conn.Write(append(head, payload...)); err != nil {
		t.Fatalf("write frame: %v", err)
	}
}

// A client frame that does not mask its payload is a protocol error.
func TestWebSocketServerRejectsAnUnmaskedFrame(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	if _, err := client.conn.Write([]byte{0x81, 0x01, 'x'}); err != nil {
		t.Fatalf("write: %v", err)
	}
	expectClose(t, client.r, 1002)
}

// A first data frame whose op is reserved is a protocol error, not a message.
func TestWebSocketServerRejectsAReservedOpcode(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	mask := [4]byte{1, 2, 3, 4}
	frame := []byte{0x83, 0x80 | 1}
	frame = append(frame, mask[:]...)
	frame = append(frame, 'x'^mask[0])
	if _, err := client.conn.Write(frame); err != nil {
		t.Fatalf("write: %v", err)
	}
	expectClose(t, client.r, 1002)
}

// A data frame of another op while a message is open is a protocol error.
func TestWebSocketServerRejectsAnInterleavedDataFrame(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	mask := [4]byte{1, 2, 3, 4}
	// text, FIN clear, "A", then binary, FIN set, "B"
	frame := []byte{0x01, 0x80 | 1}
	frame = append(frame, mask[:]...)
	frame = append(frame, 'A'^mask[0])
	frame = append(frame, 0x82, 0x80|1)
	frame = append(frame, mask[:]...)
	frame = append(frame, 'B'^mask[0])
	if _, err := client.conn.Write(frame); err != nil {
		t.Fatalf("write: %v", err)
	}
	expectClose(t, client.r, 1002)
}

// A text message that is not UTF-8 fails the connection with 1007.
func TestWebSocketServerRejectsInvalidText(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	writeClientFrame(t, client.conn, 1, []byte{0xff, 0xfe}, true, true)
	expectClientClose(t, client, 1007)
}

// A rune split between fragments is still valid text.
func TestWebSocketServerAcceptsASplitRune(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	// "é" is 0xc3 0xa9, one byte in each fragment
	writeClientFrame(t, client.conn, 1, []byte{0xc3}, false, true)
	writeClientFrame(t, client.conn, 0, []byte{0xa9}, true, true)
	client.conn.SetReadDeadline(time.Now().Add(5 * time.Second))
	op, payload := readFrame(t, client.r)
	if op != 1 || string(payload) != "é" {
		t.Fatalf("echo %d %q, want text %q", op, payload, "é")
	}
}

// A ping is unfragmented and at most 125 bytes.
func TestWebSocketServerRejectsAFragmentedPing(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	writeClientFrame(t, client.conn, 9, []byte("x"), false, true)
	expectClientClose(t, client, 1002)
}

func TestWebSocketServerRejectsAnOversizedPing(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	writeClientFrame(t, client.conn, 9, make([]byte, 126), true, true)
	expectClientClose(t, client, 1002)
}

// A close body of one byte, or a code an endpoint may not send, is a
// protocol error.
func TestWebSocketServerRejectsAOneByteClose(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	writeClientFrame(t, client.conn, 8, []byte{0x03}, true, true)
	expectClientClose(t, client, 1002)
}

func TestWebSocketServerRejectsAReservedCloseCode(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	writeClientFrame(t, client.conn, 8, binary.BigEndian.AppendUint16(nil, 1005), true, true)
	expectClientClose(t, client, 1002)
}

// The reason of a close is text too.
func TestWebSocketServerRejectsAnInvalidCloseReason(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	body := append(binary.BigEndian.AppendUint16(nil, 1000), 0xff)
	writeClientFrame(t, client.conn, 8, body, true, true)
	expectClientClose(t, client, 1007)
}

// RSV1-3 are reserved until an extension is negotiated.
func TestWebSocketServerRejectsRSV(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	mask := [4]byte{1, 2, 3, 4}
	frame := []byte{0xC1, 0x81}
	frame = append(frame, mask[:]...)
	frame = append(frame, 'A'^mask[0])
	if _, err := client.conn.Write(frame); err != nil {
		t.Fatalf("write: %v", err)
	}
	expectClientClose(t, client, 1002)
}

// The accept key is the RFC's, byte for byte.
func TestTheAcceptKeyMatchesRFC6455(t *testing.T) {
	if accept := wsAccept(rfcKey); accept != rfcAccept {
		t.Fatalf("accept %q, want %q", accept, rfcAccept)
	}
}

// A message of 126 or 65536 bytes echoes whole: both extended lengths of a
// frame are written and read.
func TestWebSocketServerEchoesExtendedLengths(t *testing.T) {
	for _, size := range []int{125, 126, 65535, 65536} {
		t.Run(strconv.Itoa(size), func(t *testing.T) {
			address, stop := serveSockets(t, socketHandler(echoSocket))
			defer stop()
			client := wsTestClient(t, address)
			defer client.conn.Close()
			payload := bytes.Repeat([]byte("a"), size)
			writeClientFrame(t, client.conn, 1, payload, true, true)
			client.conn.SetReadDeadline(time.Now().Add(10 * time.Second))
			op, echoed := readFrame(t, client.r)
			if op != 1 || !bytes.Equal(echoed, payload) {
				t.Fatalf("echo op %d, %d bytes, want text of %d", op, len(echoed), size)
			}
		})
	}
}

// The application close codes are the endpoint's to send.
func TestWebSocketServerAcceptsAnApplicationCloseCode(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	writeClientFrame(t, client.conn, 8, binary.BigEndian.AppendUint16(nil, 3000), true, true)
	expectClientClose(t, client, 3000)
}

// Only close, ping and pong are control opcodes.
func TestWebSocketServerRejectsAReservedControlOpcode(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	writeClientFrame(t, client.conn, 11, []byte("x"), true, true)
	expectClientClose(t, client, 1002)
}

// A rune that the last fragment leaves unfinished is not text (8.1).
func TestWebSocketServerRejectsATruncatedRuneInTheFinalFragment(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	// "€" is 0xe2 0x82 0xac: the last fragment ends after its second byte
	writeClientFrame(t, client.conn, 1, []byte{0xe2}, false, true)
	writeClientFrame(t, client.conn, 0, []byte{0x82}, true, true)
	expectClientClose(t, client, 1007)
}

// The body of the upgrade request is not a frame: the handler reads the
// message that follows it.
func TestWebSocketResponseDrainsTheRequestBody(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	conn, err := net.Dial("tcp", address)
	if err != nil {
		t.Fatalf("dial: %v", err)
	}
	defer conn.Close()
	body := "\x81\x83\x00\x00\x00\x00abc"
	request := "GET /ws HTTP/1.1\r\nHost: " + address + "\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" +
		"Sec-WebSocket-Key: " + rfcKey + "\r\nSec-WebSocket-Version: 13\r\n" +
		"Content-Length: " + strconv.Itoa(len(body)) + "\r\n\r\n" + body
	if _, err := conn.Write([]byte(request)); err != nil {
		t.Fatalf("write: %v", err)
	}
	r := bufio.NewReader(conn)
	if _, err := http.ReadResponse(r, nil); err != nil {
		t.Fatalf("read handshake: %v", err)
	}
	client := &wsConn{conn: conn, r: r, client: true}
	if err := client.write([]byte("real"), true); err != nil {
		t.Fatalf("write: %v", err)
	}
	conn.SetReadDeadline(time.Now().Add(5 * time.Second))
	op, echoed := readFrame(t, r)
	if op != 1 || string(echoed) != "real" {
		t.Fatalf("echo %d %q, want the message after the body", op, echoed)
	}
}

// A client masks what it writes, and the mask it announces restores the
// payload: checked with no reader of the package in between.
func TestTheClientMasksItsFrames(t *testing.T) {
	local, peer := net.Pipe()
	defer peer.Close()
	wire := make(chan []byte, 1)
	go func() {
		var head [2]byte
		if _, err := io.ReadFull(peer, head[:]); err != nil {
			wire <- nil
			return
		}
		// a client's frame carries a four-byte mask before its payload
		rest := make([]byte, 4+int(head[1]&0x7f))
		if _, err := io.ReadFull(peer, rest); err != nil {
			wire <- nil
			return
		}
		wire <- append(head[:], rest...)
	}()
	client := &wsConn{conn: local, client: true}
	if err := client.write([]byte("hi"), true); err != nil {
		t.Fatalf("write: %v", err)
	}
	frame := <-wire
	if len(frame) != 8 {
		t.Fatalf("frame %v, want a head and two masked bytes", frame)
	}
	if frame[1]&0x80 == 0 {
		t.Fatal("a client's frame is unmasked")
	}
	mask := frame[2:6]
	unmasked := []byte{frame[6] ^ mask[0], frame[7] ^ mask[1]}
	if string(unmasked) != "hi" {
		t.Fatalf("the mask restored %q, want %q", unmasked, "hi")
	}
}

// A server never masks its frames: a masked one is a protocol error.
func TestWebSocketClientRejectsAMaskedFrame(t *testing.T) {
	local, peer := net.Pipe()
	defer local.Close()
	defer peer.Close()
	go io.Copy(io.Discard, peer)
	c := &wsConn{conn: local, r: bufio.NewReader(strings.NewReader("\x81\x81")), client: true}
	if _, _, err := c.readMessage(); err == nil {
		t.Fatal("a masked frame from the server was accepted")
	}
}

// The length uses the fewest bytes, and its top bit is reserved.
func TestWebSocketServerRejectsABadLength(t *testing.T) {
	cases := []struct {
		name string
		head []byte
	}{
		{"a 16-bit length below 126", []byte{0x81, 0x80 | 126, 0, 5}},
		{"a 64-bit length below 65536", []byte{0x81, 0x80 | 127, 0, 0, 0, 0, 0, 0, 0, 1}},
		{"a 64-bit length with the top bit", []byte{0x81, 0x80 | 127, 0x80, 0, 0, 0, 0, 0, 0, 1}},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			address, stop := serveSockets(t, socketHandler(echoSocket))
			defer stop()
			client := wsTestClient(t, address)
			defer client.conn.Close()
			if _, err := client.conn.Write(c.head); err != nil {
				t.Fatalf("write: %v", err)
			}
			expectClientClose(t, client, 1002)
		})
	}
}

// A client checks the server's handshake, and takes no extension or
// subprotocol it did not ask for.
func TestWebSocketClientChecksTheHandshake(t *testing.T) {
	cases := []struct {
		name    string
		headers string
		ok      bool
	}{
		{"a missing Upgrade", "Connection: Upgrade\r\n", false},
		{"an unsolicited extension", "Upgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Extensions: permessage-deflate\r\n", false},
		{"an unsolicited subprotocol", "Upgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Protocol: chat\r\n", false},
		{"a WebSocket", "Upgrade: websocket\r\nConnection: Upgrade\r\n", true},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			local, remote := net.Pipe()
			defer local.Close()
			defer remote.Close()
			go func() {
				request, err := http.ReadRequest(bufio.NewReader(remote))
				if err != nil {
					return
				}
				accept := wsAccept(request.Header.Get("Sec-WebSocket-Key"))
				io.WriteString(remote, "HTTP/1.1 101 Switching Protocols\r\n"+c.headers+"Sec-WebSocket-Accept: "+accept+"\r\n\r\n")
			}()
			socket, err := wsHandshake(local, &webURL{host: "example.com", path: "/"})
			if c.ok && err != nil {
				t.Fatalf("refused a WebSocket: %v", err)
			}
			if !c.ok && err == nil {
				t.Fatal("accepted a handshake it did not ask for")
			}
			if socket != nil {
				socket.conn.Close()
			}
		})
	}
}

// askServer sends `request` to the server and gives its response.
func askServer(t *testing.T, address, request string) *http.Response {
	t.Helper()
	conn, err := net.Dial("tcp", address)
	if err != nil {
		t.Fatalf("dial: %v", err)
	}
	t.Cleanup(func() { conn.Close() })
	if _, err := conn.Write([]byte(request)); err != nil {
		t.Fatalf("write: %v", err)
	}
	response, err := http.ReadResponse(bufio.NewReader(conn), nil)
	if err != nil {
		t.Fatalf("read: %v", err)
	}
	t.Cleanup(func() { response.Body.Close() })
	return response
}

// The handshake checks the method, HTTP version, key and version, and reads
// Upgrade and Connection as token lists.
func TestWebSocketResponseChecksTheHandshake(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(func(fb *Fiber, socket Value) Value { return Unit }))
	defer stop()
	ws := "Upgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n"
	cases := []struct {
		name    string
		request string
		status  int
		version string
	}{
		{"a POST", "POST /ws HTTP/1.1\r\nHost: " + address + "\r\n" + ws + "\r\n", 400, ""},
		{"HTTP/1.0", "GET /ws HTTP/1.0\r\nHost: " + address + "\r\n" + ws + "\r\n", 400, ""},
		{"version 8", "GET /ws HTTP/1.1\r\nHost: " + address + "\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 8\r\n\r\n", 426, "13"},
		{"a short key", "GET /ws HTTP/1.1\r\nHost: " + address + "\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: c2hvcnQ=\r\nSec-WebSocket-Version: 13\r\n\r\n", 400, ""},
		{"a token list", "GET /ws HTTP/1.1\r\nHost: " + address + "\r\nUpgrade: h2c, websocket\r\nConnection: keep-alive\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n", 101, ""},
		{"a version list", "GET /ws HTTP/1.1\r\nHost: " + address + "\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13, 8\r\n\r\n", 101, ""},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			response := askServer(t, address, c.request)
			if response.StatusCode != c.status {
				t.Fatalf("status %d, want %d", response.StatusCode, c.status)
			}
			if got := response.Header.Get("Sec-WebSocket-Version"); got != c.version {
				t.Fatalf("Sec-WebSocket-Version %q, want %q", got, c.version)
			}
		})
	}
}

// The RPC socket checks the same handshake the HTTP one does: a request
// that is not a GET, or whose key is not 16 base64 bytes, is refused.
func TestRPCWebSocketResponseChecksTheHandshake(t *testing.T) {
	request := func(method, key string) *http.Request {
		return &http.Request{
			Method:     method,
			ProtoMajor: 1,
			ProtoMinor: 1,
			Header: http.Header{
				"Upgrade":               {"websocket"},
				"Connection":            {"Upgrade"},
				"Sec-Websocket-Key":     {key},
				"Sec-Websocket-Version": {"13"},
			},
		}
	}
	cases := []struct {
		name   string
		req    *http.Request
		status int32
	}{
		{"a POST", request("POST", rfcKey), 400},
		{"a short key", request("GET", "c2hvcnQ="), 400},
		{"a key that is not base64", request("GET", "not base 64 at all!!"), 400},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			srv := &rpcServer{}
			response := srv.websocket(nil, &ServerRequest{src: &requestSource{r: c.req}}).(*ServerResponse)
			if response.status != c.status {
				t.Fatalf("status %d, want %d", response.status, c.status)
			}
		})
	}
}

// The RPC parser's buffer fits in a WebSocket message.
func TestTheRPCBufferFitsInAWebSocketMessage(t *testing.T) {
	if rpcMaxBuffer > wsMaxMessage {
		t.Fatalf("the RPC buffer %d is larger than the WebSocket message %d", rpcMaxBuffer, wsMaxMessage)
	}
}

// A request that carries the key but does not ask to upgrade is answered
// with 400, not taken over.
func TestWebSocketResponseNeedsAnUpgradeRequest(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(func(fb *Fiber, socket Value) Value { return Unit }))
	defer stop()
	conn, err := net.Dial("tcp", address)
	if err != nil {
		t.Fatalf("dial: %v", err)
	}
	defer conn.Close()
	request := "GET /ws HTTP/1.1\r\nHost: " + address + "\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n\r\n"
	if _, err := conn.Write([]byte(request)); err != nil {
		t.Fatalf("write: %v", err)
	}
	response, err := http.ReadResponse(bufio.NewReader(conn), nil)
	if err != nil {
		t.Fatalf("read: %v", err)
	}
	defer response.Body.Close()
	if response.StatusCode != http.StatusBadRequest {
		t.Fatalf("status %d", response.StatusCode)
	}
}

// A frame cut short is an error the handler sees, not the peer's close.
func TestWebSocketReceiveFailsOnATruncatedFrame(t *testing.T) {
	socket := &wsSocket{ws: &wsConn{r: bufio.NewReader(strings.NewReader("\x81\x85\x01\x02\x03\x04ab"))}}
	failed := false
	func() {
		defer func() { failed = recover() != nil }()
		WebSocketReceive(rootFiber(), socket)
	}()
	if !failed {
		t.Fatal("a truncated frame read as a close")
	}
}

// A clean peer close is still `None`.
func TestWebSocketReceiveNoneOnAPeerClose(t *testing.T) {
	socket := &wsSocket{ws: &wsConn{r: bufio.NewReader(strings.NewReader(""))}}
	if v := WebSocketReceive(rootFiber(), socket); v != None {
		t.Fatalf("got %v, want None", v)
	}
}

// isInterruption is whether a recovered panic is the runtime's interruption
// of a fiber, not a defect of the handler. A test that lets an interruption
// pass has to say so, or a real panic reads as one.
func isInterruption(r any) bool {
	failure, ok := r.(*Failure)
	return ok && failure != nil && causeInterrupted(failure.Cause)
}

// The server's shutdown closes the connection, so a handler waiting for a
// message ends instead of leaking. Its stop closes the socket and interrupts
// the handler's fiber, which races: a waiting receive ends with the close
// (`None`) or with the interruption, and both are the contract. Any other
// panic is a defect, and so is a message that arrives instead.
func TestWebSocketShutdownWakesAWaitingHandler(t *testing.T) {
	waking := make(chan string, 1)
	started := make(chan struct{})
	address, stop := serveSockets(t, socketHandler(func(fb *Fiber, socket Value) Value {
		outcome := ""
		// the shutdown must not beat the handler into its body, or there is
		// nothing to wake and this test would wait for a fiber never started
		close(started)
		func() {
			defer func() {
				r := recover()
				switch {
				case r == nil:
					waking <- outcome
				case isInterruption(r):
					waking <- ""
				default:
					waking <- fmt.Sprintf("the handler panicked: %v", r)
				}
				if r != nil {
					// the runtime ends the fiber as it would have
					panic(r)
				}
			}()
			if WebSocketReceive(fb, socket) != None {
				outcome = "the handler got a message instead of a close"
			}
		}()
		return Unit
	}))
	client := wsTestClient(t, address)
	defer client.conn.Close()
	select {
	case <-started:
	case <-time.After(10 * time.Second):
		t.Fatal("the handler never ran")
	}
	stop()
	select {
	case outcome := <-waking:
		if outcome != "" {
			t.Fatal(outcome)
		}
	case <-time.After(10 * time.Second):
		t.Fatal("the handler was left waiting for a message")
	}
}

// receiveFailed runs a receive and gives the panic's cause, nil when the
// receive failed with nothing: `None` or a message.
func receiveFailed(t *testing.T, socket Value) *Failure {
	t.Helper()
	var panicked any
	func() {
		defer func() { panicked = recover() }()
		WebSocketReceive(rootFiber(), socket)
	}()
	if panicked == nil {
		return nil
	}
	failure, ok := panicked.(*Failure)
	if !ok {
		t.Fatalf("a receive panicked with %v, want a failure", panicked)
	}
	return failure
}

// socketReading is a socket whose next message is read from `wire`.
func socketReading(t *testing.T, wire string) Value {
	t.Helper()
	local, remote := net.Pipe()
	t.Cleanup(func() { remote.Close(); local.Close() })
	go io.Copy(io.Discard, remote)
	return &wsSocket{ws: &wsConn{conn: local, r: bufio.NewReader(strings.NewReader(wire))}}
}

// A peer that goes in the middle of a fragmented message closed nothing: the
// message is lost, which is a failure, not `None`.
func TestWebSocketReceiveFailsOnEOFInsideAMessage(t *testing.T) {
	// text, not final, "a": the connection ends after it
	socket := socketReading(t, "\x01\x81\x01\x02\x03\x04a")
	if receiveFailed(t, socket) == nil {
		t.Fatal("a connection that ended mid-message read as a close")
	}
}

// A close frame whose code reports a failure is a failure, not `None`.
func TestWebSocketReceiveFailsOnAFailureCloseCode(t *testing.T) {
	for _, code := range []uint16{1002, 1003, 1007, 1008, 1009, 1011, 1015} {
		t.Run(strconv.Itoa(int(code)), func(t *testing.T) {
			// masked close frame with the code and no reason
			body := append([]byte{0x88, 0x82}, 1, 2, 3, 4)
			body = append(body, byte(code>>8)^1, byte(code)^2)
			socket := socketReading(t, string(body))
			failure := receiveFailed(t, socket)
			if failure == nil {
				t.Fatalf("a close of %d read as an orderly close", code)
			}
			reason := failure.Cause.firstOf(causeFail)
			if reason == nil {
				t.Fatalf("a close of %d failed with %v, want a typed failure", code, failure)
			}
			if data, ok := reason.err.(*Data); !ok || data.Tag != wsErrorTag {
				t.Fatalf("a close of %d failed with %v, want a WebSocketError", code, reason.err)
			}
		})
	}
}

// An orderly close is still `None`.
func TestWebSocketReceiveNoneOnAnOrderlyCloseCode(t *testing.T) {
	for _, code := range []uint16{1000, 1001, 3000, 4999} {
		t.Run(strconv.Itoa(int(code)), func(t *testing.T) {
			body := append([]byte{0x88, 0x82}, 1, 2, 3, 4)
			body = append(body, byte(code>>8)^1, byte(code)^2)
			socket := socketReading(t, string(body))
			if failure := receiveFailed(t, socket); failure != nil {
				t.Fatalf("a close of %d failed with %v, want None", code, failure)
			}
		})
	}
}

// A peer cannot hold the reader in a loop of frames that add nothing.
func TestWebSocketServerBoundsTheFramesOfOneMessage(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(echoSocket))
	defer stop()
	client := wsTestClient(t, address)
	defer client.conn.Close()
	var wire []byte
	head := []byte{0x01, 0x80 | 1, 1, 2, 3, 4}
	wire = append(wire, head...)
	wire = append(wire, 'a'^1)
	// empty continuation fragments, one after another, with no end
	empty := []byte{0x00, 0x80 | 0, 1, 2, 3, 4}
	for i := 0; i < maxFramesPerMessage+2; i++ {
		wire = append(wire, empty...)
	}
	if _, err := client.conn.Write(wire); err != nil {
		t.Fatalf("write: %v", err)
	}
	expectClientClose(t, client, 1008)
}

// A pong in flight must not take the close's write deadline with it: a peer
// that stopped reading cannot hold the shutdown either.
func TestWebSocketShutdownOutlivesAPongInFlight(t *testing.T) {
	local, remote := net.Pipe()
	defer remote.Close()
	ws := &wsConn{conn: local}
	ponging := make(chan struct{})
	go func() {
		close(ponging)
		// blocks in the write, holding the lock
		ws.writeControl(10, []byte("pong"))
	}()
	<-ponging
	// wait until the pong holds the lock, so the close meets it there
	holding := time.Now().Add(5 * time.Second)
	for ws.wmu.TryLock() {
		ws.wmu.Unlock()
		if time.Now().After(holding) {
			t.Fatal("the pong never took the write lock")
		}
		time.Sleep(time.Millisecond)
	}
	closed := make(chan struct{})
	go func() { ws.shut(1000); close(closed) }()
	select {
	case <-closed:
	case <-time.After(5 * time.Second):
		local.Close()
		t.Fatal("the close waited forever for a peer that read no pong")
	}
}

// A request with two Sec-WebSocket-Key headers cannot be answered.
func TestWebSocketResponseRefusesTwoKeys(t *testing.T) {
	address, stop := serveSockets(t, socketHandler(func(fb *Fiber, socket Value) Value { return Unit }))
	defer stop()
	request := "GET /ws HTTP/1.1\r\nHost: " + address + "\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" +
		"Sec-WebSocket-Key: " + rfcKey + "\r\nSec-WebSocket-Key: " + rfcKey + "\r\n" +
		"Sec-WebSocket-Version: 13\r\n\r\n"
	if response := askServer(t, address, request); response.StatusCode != http.StatusBadRequest {
		t.Fatalf("status %d, want 400", response.StatusCode)
	}
}

// A send after the close frame went out fails, as it does on Go's socket.
func TestWebSocketSendAfterCloseFails(t *testing.T) {
	local, remote := net.Pipe()
	defer remote.Close()
	go io.Copy(io.Discard, remote)
	socket := newSocket(local, bufio.NewReader(strings.NewReader("")))
	socket.shut(1000)
	var panicked any
	func() {
		defer func() { panicked = recover() }()
		WebSocketSendText(rootFiber(), socket, "late")
	}()
	if panicked == nil {
		t.Fatal("a send after the close went out succeeded")
	}
	// The failure is the socket's own `WebSocketError`, not a defect.
	failure, ok := panicked.(*Failure)
	if !ok {
		t.Fatalf("a send after the close panicked with %v, want a failure", panicked)
	}
	reason := failure.Cause.firstOf(causeFail)
	if reason == nil {
		t.Fatalf("a send after the close failed with %v, want a typed failure", failure)
	}
	if data, ok := reason.err.(*Data); !ok || data.Tag != wsErrorTag {
		t.Fatalf("a send after the close failed with %v, want a WebSocketError", reason.err)
	}
}
