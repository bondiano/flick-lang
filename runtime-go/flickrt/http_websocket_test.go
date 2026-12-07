package flickrt

import (
	"bufio"
	"net"
	"net/http"
	"testing"
	"time"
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
		"Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n"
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

// The server's shutdown closes the connection, so a handler waiting for a
// message ends instead of leaking.
func TestWebSocketShutdownWakesAWaitingHandler(t *testing.T) {
	writing := make(chan struct{}, 1)
	address, stop := serveSockets(t, socketHandler(func(fb *Fiber, socket Value) Value {
		defer func() { writing <- struct{}{} }()
		WebSocketReceive(fb, socket)
		return Unit
	}))
	client := wsTestClient(t, address)
	defer client.conn.Close()
	stop()
	select {
	case <-writing:
	case <-time.After(10 * time.Second):
		t.Fatal("the handler was left waiting for a message")
	}
}
