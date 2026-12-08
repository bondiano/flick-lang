package main

import (
	"bufio"
	"context"
	"crypto/rand"
	"encoding/base64"
	"encoding/binary"
	"io"
	"net"
	"net/http"
	"net/url"
	"strconv"
	"strings"

	"flick.app/flickrt"
)

// Requests the client of HttpApi would never send.

func fetch(ctx flickrt.Context, method, url, body string) (*http.Response, string, error) {
	var reader io.Reader
	if body != "" {
		reader = strings.NewReader(body)
	}
	req, err := http.NewRequestWithContext(ctx, method, url, reader)
	if err != nil {
		return nil, "", err
	}
	if body != "" {
		req.Header.Set("Content-Type", "application/json")
	}
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		return nil, "", err
	}
	defer resp.Body.Close()
	text, err := io.ReadAll(resp.Body)
	return resp, string(text), err
}

func post(ctx flickrt.Context, url, body flickrt.Value) flickrt.Value {
	resp, text, _ := fetch(ctx, "POST", url.(string), body.(string))
	return strconv.Itoa(resp.StatusCode) + " " + text
}

func get(ctx flickrt.Context, url flickrt.Value) flickrt.Value {
	resp, text, _ := fetch(ctx, "GET", url.(string), "")
	contentType := "null"
	if t := resp.Header.Values("Content-Type"); len(t) > 0 {
		contentType = t[0]
	}
	return strconv.Itoa(resp.StatusCode) + " " + contentType + " " + strconv.FormatBool(len(text) > 0)
}

func text(ctx flickrt.Context, url flickrt.Value) flickrt.Value {
	_, body, _ := fetch(ctx, "GET", url.(string), "")
	return body
}

// start starts a request without waiting for it; `wait` gives its outcome.
func start(_ *flickrt.Fiber, url flickrt.Value) flickrt.Value {
	done := make(chan string, 1)
	go func() {
		resp, body, err := fetch(context.Background(), "GET", url.(string), "")
		if err != nil {
			done <- "failed: " + err.Error()
			return
		}
		done <- strconv.Itoa(resp.StatusCode) + " " + body
	}()
	return done
}

func wait(ctx flickrt.Context, pending flickrt.Value) flickrt.Value {
	select {
	case s := <-pending.(chan string):
		return s
	case <-ctx.Done():
		return "cancelled"
	}
}

func head(ctx flickrt.Context, url flickrt.Value) flickrt.Value {
	resp, _, _ := fetch(ctx, "HEAD", url.(string), "")
	return strconv.Itoa(resp.StatusCode)
}

// A WebSocket client of the raw connection, whose handshake carries a token.

// wsClient is a WebSocket client: its frames are masked, as a client's are.
type wsClient struct {
	conn   net.Conn
	r      *bufio.Reader
	status int
	body   string
}

// writeFrame writes one frame of `op` with `payload`, masked.
func (c *wsClient) writeFrame(op byte, payload []byte) error {
	head := []byte{0x80 | op}
	switch n := len(payload); {
	case n < 126:
		head = append(head, 0x80|byte(n))
	case n <= 0xFFFF:
		head = append(head, 0x80|126, byte(n>>8), byte(n))
	default:
		head = append(head, 0x80|127)
		head = binary.BigEndian.AppendUint64(head, uint64(n))
	}
	var mask [4]byte
	rand.Read(mask[:])
	masked := make([]byte, len(payload))
	for i := range payload {
		masked[i] = payload[i] ^ mask[i%4]
	}
	_, err := c.conn.Write(append(append(head, mask[:]...), masked...))
	return err
}

// readFrame is the next frame, op 8 once the connection closed.
func (c *wsClient) readFrame() (byte, []byte, error) {
	var head [2]byte
	if _, err := io.ReadFull(c.r, head[:]); err != nil {
		return 8, nil, err
	}
	op, n := head[0]&0x0F, uint64(head[1]&0x7F)
	switch n {
	case 126:
		var b [2]byte
		if _, err := io.ReadFull(c.r, b[:]); err != nil {
			return 8, nil, err
		}
		n = uint64(binary.BigEndian.Uint16(b[:]))
	case 127:
		var b [8]byte
		if _, err := io.ReadFull(c.r, b[:]); err != nil {
			return 8, nil, err
		}
		n = binary.BigEndian.Uint64(b[:])
	}
	payload := make([]byte, n)
	if _, err := io.ReadFull(c.r, payload); err != nil {
		return 8, nil, err
	}
	return op, payload, nil
}

func clientOf(v flickrt.Value) *wsClient { return v.(*wsClient) }

// connect asks the server at `url` for a WebSocket, with `token` as the
// `authorization` header when it is not empty.
func connect(ctx flickrt.Context, urlValue, token flickrt.Value) flickrt.Value {
	u, err := url.Parse(urlValue.(string))
	if err != nil {
		return &wsClient{body: err.Error()}
	}
	host := u.Host
	if u.Port() == "" {
		host += ":80"
	}
	conn, err := (&net.Dialer{}).DialContext(ctx, "tcp", host)
	if err != nil {
		return &wsClient{body: err.Error()}
	}
	var nonce [16]byte
	rand.Read(nonce[:])
	key := base64.StdEncoding.EncodeToString(nonce[:])
	path := u.Path
	if path == "" {
		path = "/"
	}
	if u.RawQuery != "" {
		path += "?" + u.RawQuery
	}
	head := "GET " + path + " HTTP/1.1\r\nHost: " + u.Host + "\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" +
		"Sec-WebSocket-Key: " + key + "\r\nSec-WebSocket-Version: 13\r\n"
	if t := token.(string); t != "" {
		head += "Authorization: " + t + "\r\n"
	}
	if _, err := io.WriteString(conn, head+"\r\n"); err != nil {
		conn.Close()
		return &wsClient{body: err.Error()}
	}
	r := bufio.NewReader(conn)
	res, err := http.ReadResponse(r, &http.Request{Method: "GET"})
	if err != nil {
		conn.Close()
		return &wsClient{body: err.Error()}
	}
	client := &wsClient{conn: conn, r: r, status: res.StatusCode}
	if res.StatusCode != http.StatusSwitchingProtocols {
		body, _ := io.ReadAll(res.Body)
		res.Body.Close()
		client.body = string(body)
	}
	return client
}

func status(_ *flickrt.Fiber, client flickrt.Value) flickrt.Value {
	return strconv.Itoa(clientOf(client).status)
}

func body(_ *flickrt.Fiber, client flickrt.Value) flickrt.Value {
	return clientOf(client).body
}

func sendText(_ flickrt.Context, client, text flickrt.Value) flickrt.Value {
	clientOf(client).writeFrame(1, []byte(text.(string)))
	return flickrt.Unit
}

func sendBytes(_ flickrt.Context, client, bytes flickrt.Value) flickrt.Value {
	xs := flickrt.List(bytes)
	payload := make([]byte, len(xs))
	for i, x := range xs {
		payload[i] = byte(x.(int32))
	}
	clientOf(client).writeFrame(2, payload)
	return flickrt.Unit
}

// receive is the next message: its kind and content, or `closed`.
func receive(_ flickrt.Context, client flickrt.Value) flickrt.Value {
	c := clientOf(client)
	for {
		op, payload, err := c.readFrame()
		if err != nil {
			return "closed"
		}
		if op == 8 {
			if len(payload) < 2 {
				return "closed"
			}
			return "closed " + strconv.Itoa(int(binary.BigEndian.Uint16(payload)))
		}
		switch op {
		case 9:
			c.writeFrame(10, payload)
		case 10:
		default:
			if op == 1 {
				return "text " + string(payload)
			}
			parts := make([]string, len(payload))
			for i, b := range payload {
				parts[i] = strconv.Itoa(int(b))
			}
			return "bytes " + strings.Join(parts, ",")
		}
	}
}

// watchReceive starts a read of the next message, whose result `wait` gives.
func watchReceive(ctx flickrt.Context, client flickrt.Value) flickrt.Value {
	done := make(chan string, 1)
	c := clientOf(client)
	go func() { done <- receive(ctx, c).(string) }()
	return done
}

// closeClient closes the connection from the client side.
func closeClient(_ flickrt.Context, client flickrt.Value) flickrt.Value {
	c := clientOf(client)
	c.writeFrame(8, binary.BigEndian.AppendUint16(nil, 1000))
	c.conn.Close()
	return flickrt.Unit
}

// crash is a defect of the handler's connection.
func crash(_ *flickrt.Fiber, _ flickrt.Value) flickrt.Value {
	panic("a defect of one socket")
}
