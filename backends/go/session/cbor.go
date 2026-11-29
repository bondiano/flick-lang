package main

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"math"
	"sort"
)

const maxFrameBytes = 64 * 1024 * 1024

func readFrame(r io.Reader) (any, error) {
	var hdr [4]byte
	if _, err := io.ReadFull(r, hdr[:]); err != nil {
		return nil, err
	}
	n := binary.BigEndian.Uint32(hdr[:])
	if n == 0 || n > maxFrameBytes {
		return nil, fmt.Errorf("invalid frame length %d", n)
	}
	buf := make([]byte, n)
	if _, err := io.ReadFull(r, buf); err != nil {
		return nil, err
	}
	dec := &cborDecoder{data: buf}
	val, err := dec.decode()
	if err != nil {
		return nil, err
	}
	return val, nil
}

func writeFrame(w io.Writer, v any) error {
	var payload bytes.Buffer
	if err := encodeCBOR(&payload, v); err != nil {
		return err
	}
	if payload.Len() == 0 || payload.Len() > maxFrameBytes {
		return fmt.Errorf("encoded frame length %d out of range", payload.Len())
	}
	var hdr [4]byte
	binary.BigEndian.PutUint32(hdr[:], uint32(payload.Len()))
	if _, err := w.Write(hdr[:]); err != nil {
		return err
	}
	_, err := w.Write(payload.Bytes())
	return err
}

func writeHead(b *bytes.Buffer, major byte, n uint64) {
	hi := major << 5
	switch {
	case n < 24:
		b.WriteByte(hi | byte(n))
	case n <= 0xff:
		b.WriteByte(hi | 24)
		b.WriteByte(byte(n))
	case n <= 0xffff:
		b.WriteByte(hi | 25)
		var buf [2]byte
		binary.BigEndian.PutUint16(buf[:], uint16(n))
		b.Write(buf[:])
	case n <= 0xffffffff:
		b.WriteByte(hi | 26)
		var buf [4]byte
		binary.BigEndian.PutUint32(buf[:], uint32(n))
		b.Write(buf[:])
	default:
		b.WriteByte(hi | 27)
		var buf [8]byte
		binary.BigEndian.PutUint64(buf[:], n)
		b.Write(buf[:])
	}
}

func encodeCBOR(b *bytes.Buffer, v any) error {
	switch x := v.(type) {
	case nil:
		b.WriteByte(0xf6)
	case bool:
		if x {
			b.WriteByte(0xf5)
		} else {
			b.WriteByte(0xf4)
		}
	case int:
		if x >= 0 {
			writeHead(b, 0, uint64(x))
		} else {
			writeHead(b, 1, uint64(-1-x))
		}
	case int32:
		if x >= 0 {
			writeHead(b, 0, uint64(x))
		} else {
			writeHead(b, 1, uint64(-1-int64(x)))
		}
	case int64:
		if x >= 0 {
			writeHead(b, 0, uint64(x))
		} else {
			writeHead(b, 1, uint64(-1-x))
		}
	case uint32:
		writeHead(b, 0, uint64(x))
	case uint64:
		writeHead(b, 0, x)
	case float64:
		b.WriteByte(0xfb)
		var buf [8]byte
		binary.BigEndian.PutUint64(buf[:], math.Float64bits(x))
		b.Write(buf[:])
	case string:
		writeHead(b, 3, uint64(len(x)))
		b.WriteString(x)
	case []byte:
		writeHead(b, 2, uint64(len(x)))
		b.Write(x)
	case []any:
		writeHead(b, 4, uint64(len(x)))
		for _, item := range x {
			if err := encodeCBOR(b, item); err != nil {
				return err
			}
		}
	case map[string]any:
		keys := make([]string, 0, len(x))
		for k := range x {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		writeHead(b, 5, uint64(len(keys)))
		for _, k := range keys {
			writeHead(b, 3, uint64(len(k)))
			b.WriteString(k)
			if err := encodeCBOR(b, x[k]); err != nil {
				return err
			}
		}
	default:
		return fmt.Errorf("unsupported CBOR value type %T", v)
	}
	return nil
}

type cborDecoder struct {
	data []byte
	pos  int
}

func (d *cborDecoder) readByte() (byte, error) {
	if d.pos >= len(d.data) {
		return 0, io.ErrUnexpectedEOF
	}
	b := d.data[d.pos]
	d.pos++
	return b, nil
}

func (d *cborDecoder) readBytes(n int) ([]byte, error) {
	if n < 0 || d.pos+n > len(d.data) {
		return nil, io.ErrUnexpectedEOF
	}
	out := d.data[d.pos : d.pos+n]
	d.pos += n
	return out, nil
}

func (d *cborDecoder) readArg(ai byte) (uint64, error) {
	switch {
	case ai < 24:
		return uint64(ai), nil
	case ai == 24:
		b, err := d.readByte()
		return uint64(b), err
	case ai == 25:
		bs, err := d.readBytes(2)
		if err != nil {
			return 0, err
		}
		return uint64(binary.BigEndian.Uint16(bs)), nil
	case ai == 26:
		bs, err := d.readBytes(4)
		if err != nil {
			return 0, err
		}
		return uint64(binary.BigEndian.Uint32(bs)), nil
	case ai == 27:
		bs, err := d.readBytes(8)
		if err != nil {
			return 0, err
		}
		return binary.BigEndian.Uint64(bs), nil
	default:
		return 0, fmt.Errorf("invalid CBOR additional info %d", ai)
	}
}

func (d *cborDecoder) decode() (any, error) {
	ib, err := d.readByte()
	if err != nil {
		return nil, err
	}
	major := ib >> 5
	ai := ib & 0x1f
	switch major {
	case 0:
		n, err := d.readArg(ai)
		if err != nil {
			return nil, err
		}
		return n, nil
	case 1:
		n, err := d.readArg(ai)
		if err != nil {
			return nil, err
		}
		return -1 - int64(n), nil
	case 2:
		if ai == 31 {
			var out bytes.Buffer
			for {
				if d.pos < len(d.data) && d.data[d.pos] == 0xff {
					d.pos++
					return out.Bytes(), nil
				}
				chunk, err := d.decode()
				if err != nil {
					return nil, err
				}
				bs, ok := chunk.([]byte)
				if !ok {
					return nil, errors.New("expected bytes chunk")
				}
				out.Write(bs)
			}
		}
		n, err := d.readArg(ai)
		if err != nil {
			return nil, err
		}
		bs, err := d.readBytes(int(n))
		if err != nil {
			return nil, err
		}
		cp := make([]byte, len(bs))
		copy(cp, bs)
		return cp, nil
	case 3:
		if ai == 31 {
			var out bytes.Buffer
			for {
				if d.pos < len(d.data) && d.data[d.pos] == 0xff {
					d.pos++
					return out.String(), nil
				}
				chunk, err := d.decode()
				if err != nil {
					return nil, err
				}
				s, ok := chunk.(string)
				if !ok {
					return nil, errors.New("expected text chunk")
				}
				out.WriteString(s)
			}
		}
		n, err := d.readArg(ai)
		if err != nil {
			return nil, err
		}
		bs, err := d.readBytes(int(n))
		if err != nil {
			return nil, err
		}
		return string(bs), nil
	case 4:
		if ai == 31 {
			out := []any{}
			for {
				if d.pos < len(d.data) && d.data[d.pos] == 0xff {
					d.pos++
					return out, nil
				}
				item, err := d.decode()
				if err != nil {
					return nil, err
				}
				out = append(out, item)
			}
		}
		n, err := d.readArg(ai)
		if err != nil {
			return nil, err
		}
		out := make([]any, 0, n)
		for i := uint64(0); i < n; i++ {
			item, err := d.decode()
			if err != nil {
				return nil, err
			}
			out = append(out, item)
		}
		return out, nil
	case 5:
		out := map[string]any{}
		if ai == 31 {
			for {
				if d.pos < len(d.data) && d.data[d.pos] == 0xff {
					d.pos++
					return out, nil
				}
				k, err := d.decode()
				if err != nil {
					return nil, err
				}
				v, err := d.decode()
				if err != nil {
					return nil, err
				}
				out[fmt.Sprint(k)] = v
			}
		}
		n, err := d.readArg(ai)
		if err != nil {
			return nil, err
		}
		for i := uint64(0); i < n; i++ {
			k, err := d.decode()
			if err != nil {
				return nil, err
			}
			v, err := d.decode()
			if err != nil {
				return nil, err
			}
			out[fmt.Sprint(k)] = v
		}
		return out, nil
	case 6:
		if _, err := d.readArg(ai); err != nil {
			return nil, err
		}
		return d.decode()
	case 7:
		switch ai {
		case 20:
			return false, nil
		case 21:
			return true, nil
		case 22, 23:
			return nil, nil
		case 25:
			bs, err := d.readBytes(2)
			if err != nil {
				return nil, err
			}
			return float64(decodeFloat16(binary.BigEndian.Uint16(bs))), nil
		case 26:
			bs, err := d.readBytes(4)
			if err != nil {
				return nil, err
			}
			return float64(math.Float32frombits(binary.BigEndian.Uint32(bs))), nil
		case 27:
			bs, err := d.readBytes(8)
			if err != nil {
				return nil, err
			}
			return math.Float64frombits(binary.BigEndian.Uint64(bs)), nil
		default:
			return nil, fmt.Errorf("unsupported CBOR simple value %d", ai)
		}
	default:
		return nil, fmt.Errorf("unsupported CBOR major type %d", major)
	}
}

func decodeFloat16(h uint16) float32 {
	sign := uint32((h >> 15) & 1)
	exp := int((h >> 10) & 0x1f)
	frac := uint32(h & 0x3ff)
	switch exp {
	case 0:
		if frac == 0 {
			return math.Float32frombits(sign << 31)
		}
		v := float32(frac) * float32(math.Ldexp(1, -24))
		if sign == 1 {
			return -v
		}
		return v
	case 31:
		if frac == 0 {
			if sign == 1 {
				return float32(math.Inf(-1))
			}
			return float32(math.Inf(1))
		}
		return float32(math.NaN())
	default:
		bits := (sign << 31) | (uint32(exp-15+127) << 23) | (frac << 13)
		return math.Float32frombits(bits)
	}
}
