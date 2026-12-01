// FLN AST, canonicalizer, single-line formatter and recursive-descent parser
// for tools/bench/native/fln.
package main

import (
	"cmp"
	"errors"
	"fmt"
	"math"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

type flnKind uint8

const (
	kindUnit flnKind = iota
	kindBool
	kindInt
	kindFloat
	kindString
	kindList
	kindRecord
	kindCon
)

type flnField struct {
	key string
	val flnValue
}

type flnValue struct {
	kind   flnKind
	boolV  bool
	intV   int64
	floatV float64
	strV   string
	items  []flnValue
	fields []flnField
	con    string
}

func canonicalize(v flnValue) flnValue {
	switch v.kind {
	case kindList:
		out := make([]flnValue, len(v.items))
		for i, elem := range v.items {
			out[i] = canonicalize(elem)
		}
		return flnValue{kind: kindList, items: out}
	case kindRecord:
		out := make([]flnField, len(v.fields))
		for i, f := range v.fields {
			out[i] = flnField{key: f.key, val: canonicalize(f.val)}
		}
		slices.SortStableFunc(out, func(a, b flnField) int {
			return cmp.Compare(a.key, b.key)
		})
		return flnValue{kind: kindRecord, fields: out}
	case kindCon:
		out := make([]flnValue, len(v.items))
		for i, elem := range v.items {
			out[i] = canonicalize(elem)
		}
		return flnValue{kind: kindCon, con: v.con, items: out}
	default:
		return v
	}
}

func escapeString(s string) string {
	var b strings.Builder
	b.Grow(len(s) + 2)
	b.WriteByte('"')
	for i := 0; i < len(s); i++ {
		ch := s[i]
		switch ch {
		case '\\':
			b.WriteString(`\\`)
		case '"':
			b.WriteString(`\"`)
		case '\n':
			b.WriteString(`\n`)
		case '\r':
			b.WriteString(`\r`)
		case '\t':
			b.WriteString(`\t`)
		case 0:
			if i+1 < len(s) && s[i+1] >= '0' && s[i+1] <= '9' {
				b.WriteString(`\u{0}`)
			} else {
				b.WriteString(`\0`)
			}
		default:
			if ch < 32 || ch == 127 {
				fmt.Fprintf(&b, `\u{%x}`, ch)
			} else {
				b.WriteByte(ch)
			}
		}
	}
	b.WriteByte('"')
	return b.String()
}

func formatFloat(x float64) (string, error) {
	if math.IsNaN(x) || math.IsInf(x, 0) {
		return "", errors.New("non-finite float has no FLN representation")
	}
	abs := math.Abs(x)
	var base string
	if abs != 0 && (abs >= 1e21 || abs < 1e-6) {
		base = strconv.FormatFloat(x, 'e', -1, 64)
	} else {
		base = strconv.FormatFloat(x, 'f', -1, 64)
	}
	if !strings.ContainsAny(base, ".eE") {
		base += ".0"
	}
	return base, nil
}

func argNeedsParens(v flnValue) bool {
	switch v.kind {
	case kindInt:
		return v.intV < 0
	case kindFloat:
		return v.floatV < 0
	case kindCon:
		return len(v.items) > 0
	default:
		return false
	}
}

func stringifyValue(v flnValue) (string, error) {
	switch v.kind {
	case kindUnit:
		return "()", nil
	case kindBool:
		if v.boolV {
			return "true", nil
		}
		return "false", nil
	case kindInt:
		return strconv.FormatInt(v.intV, 10), nil
	case kindFloat:
		return formatFloat(v.floatV)
	case kindString:
		return escapeString(v.strV), nil
	case kindList:
		parts := make([]string, len(v.items))
		for i, elem := range v.items {
			s, err := stringifyValue(elem)
			if err != nil {
				return "", err
			}
			parts[i] = s
		}
		return "[" + strings.Join(parts, ", ") + "]", nil
	case kindRecord:
		if len(v.fields) == 0 {
			return "{}", nil
		}
		parts := make([]string, len(v.fields))
		for i, f := range v.fields {
			s, err := stringifyValue(f.val)
			if err != nil {
				return "", err
			}
			parts[i] = f.key + " = " + s
		}
		return "{ " + strings.Join(parts, "; ") + " }", nil
	case kindCon:
		if len(v.items) == 0 {
			return v.con, nil
		}
		parts := make([]string, len(v.items))
		for i, arg := range v.items {
			s, err := stringifyValue(arg)
			if err != nil {
				return "", err
			}
			if argNeedsParens(arg) {
				s = "(" + s + ")"
			}
			parts[i] = s
		}
		return v.con + " " + strings.Join(parts, " "), nil
	default:
		return "", errors.New("unsupported FLN node")
	}
}

type parser struct {
	src   string
	pos   int
	nodes int
}

const (
	maxDepth         = 200
	maxNodes         = 100000
	maxCollectionLen = 10000
	maxInputSize     = 16777216
)

func isIdentStart(ch byte) bool {
	return (ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z') || ch == '_'
}

func isIdentCont(ch byte) bool {
	return isIdentStart(ch) || (ch >= '0' && ch <= '9')
}

func (p *parser) bumpNode() error {
	if p.nodes >= maxNodes {
		return errors.New("node count exceeds limit")
	}
	p.nodes++
	return nil
}

func (p *parser) skipTrivia() (bool, error) {
	sawNL := false
	for p.pos < len(p.src) {
		ch := p.src[p.pos]
		if ch == ' ' {
			p.pos++
		} else if ch == '\n' {
			p.pos++
			sawNL = true
		} else if ch == '\r' && p.pos+1 < len(p.src) && p.src[p.pos+1] == '\n' {
			p.pos += 2
			sawNL = true
		} else if ch == '\t' {
			return false, errors.New("tabs are not allowed")
		} else if ch == '/' && p.pos+1 < len(p.src) && p.src[p.pos+1] == '/' {
			p.pos += 2
			for p.pos < len(p.src) && p.src[p.pos] != '\n' {
				p.pos++
			}
		} else {
			break
		}
	}
	return sawNL, nil
}

func (p *parser) scanIdent() string {
	start := p.pos
	for p.pos < len(p.src) && isIdentCont(p.src[p.pos]) {
		p.pos++
	}
	return p.src[start:p.pos]
}

func (p *parser) isFieldAssignAhead() bool {
	saved := p.pos
	defer func() { p.pos = saved }()
	if p.pos >= len(p.src) || !isIdentStart(p.src[p.pos]) {
		return false
	}
	p.scanIdent()
	if _, err := p.skipTrivia(); err != nil {
		return false
	}
	return p.pos < len(p.src) && p.src[p.pos] == '=' && (p.pos+1 >= len(p.src) || p.src[p.pos+1] != '=')
}

func (p *parser) canStartConArg() bool {
	if p.pos >= len(p.src) {
		return false
	}
	ch := p.src[p.pos]
	if ch == '(' || ch == '[' || ch == '{' || ch == '"' || (ch >= '0' && ch <= '9') {
		return true
	}
	if ch >= 'A' && ch <= 'Z' {
		return !p.isFieldAssignAhead()
	}
	if ch >= 'a' && ch <= 'z' {
		saved := p.pos
		w := p.scanIdent()
		p.pos = saved
		return (w == "true" || w == "false") && !p.isFieldAssignAhead()
	}
	return false
}

func (p *parser) parseQuotedString() (string, error) {
	p.pos++
	start := p.pos
	var b *strings.Builder
	for p.pos < len(p.src) {
		ch := p.src[p.pos]
		if ch == '\n' || ch == '\r' {
			return "", errors.New("unterminated string literal")
		}
		if ch == '"' {
			if b == nil {
				s := p.src[start:p.pos]
				p.pos++
				return s, nil
			}
			b.WriteString(p.src[start:p.pos])
			p.pos++
			return b.String(), nil
		}
		if ch == '\\' {
			if b == nil {
				b = &strings.Builder{}
			}
			b.WriteString(p.src[start:p.pos])
			p.pos++
			if p.pos >= len(p.src) {
				return "", errors.New("unterminated escape")
			}
			esc := p.src[p.pos]
			p.pos++
			switch esc {
			case 'n':
				b.WriteByte('\n')
			case 't':
				b.WriteByte('\t')
			case 'r':
				b.WriteByte('\r')
			case '\\':
				b.WriteByte('\\')
			case '"':
				b.WriteByte('"')
			case '0':
				b.WriteByte(0)
			case 'u':
				if p.pos >= len(p.src) || p.src[p.pos] != '{' {
					return "", errors.New("expected { after \\u")
				}
				p.pos++
				hexStart := p.pos
				for p.pos < len(p.src) && p.src[p.pos] != '}' {
					p.pos++
				}
				if p.pos >= len(p.src) {
					return "", errors.New("unterminated unicode escape")
				}
				cp, err := strconv.ParseUint(p.src[hexStart:p.pos], 16, 32)
				if err != nil || !utf8.ValidRune(rune(cp)) {
					return "", errors.New("invalid unicode escape")
				}
				p.pos++
				b.WriteRune(rune(cp))
			default:
				return "", errors.New("invalid escape sequence")
			}
			start = p.pos
			continue
		}
		p.pos++
	}
	return "", errors.New("unterminated string literal")
}

func (p *parser) parseNumber() (flnValue, error) {
	start := p.pos
	if p.pos < len(p.src) && p.src[p.pos] == '-' {
		p.pos++
	}
	if p.pos >= len(p.src) || p.src[p.pos] < '0' || p.src[p.pos] > '9' {
		return flnValue{}, errors.New("expected digit")
	}
	for p.pos < len(p.src) && ((p.src[p.pos] >= '0' && p.src[p.pos] <= '9') || p.src[p.pos] == '_') {
		p.pos++
	}
	isFloat := false
	if p.pos+1 < len(p.src) && p.src[p.pos] == '.' && p.src[p.pos+1] >= '0' && p.src[p.pos+1] <= '9' {
		isFloat = true
		p.pos++
		for p.pos < len(p.src) && ((p.src[p.pos] >= '0' && p.src[p.pos] <= '9') || p.src[p.pos] == '_') {
			p.pos++
		}
	}
	if p.pos < len(p.src) && (p.src[p.pos] == 'e' || p.src[p.pos] == 'E') {
		isFloat = true
		p.pos++
		if p.pos < len(p.src) && (p.src[p.pos] == '+' || p.src[p.pos] == '-') {
			p.pos++
		}
		if p.pos >= len(p.src) || p.src[p.pos] < '0' || p.src[p.pos] > '9' {
			return flnValue{}, errors.New("expected exponent digits")
		}
		for p.pos < len(p.src) && ((p.src[p.pos] >= '0' && p.src[p.pos] <= '9') || p.src[p.pos] == '_') {
			p.pos++
		}
	}
	raw := strings.ReplaceAll(p.src[start:p.pos], "_", "")
	if isFloat {
		f, err := strconv.ParseFloat(raw, 64)
		if err != nil || math.IsNaN(f) || math.IsInf(f, 0) {
			return flnValue{}, errors.New("invalid float literal")
		}
		return flnValue{kind: kindFloat, floatV: f}, nil
	}
	n, err := strconv.ParseInt(raw, 10, 64)
	if err != nil {
		return flnValue{}, errors.New("invalid int literal")
	}
	return flnValue{kind: kindInt, intV: n}, nil
}

func (p *parser) parseAtom(depth int) (flnValue, error) {
	if depth > maxDepth {
		return flnValue{}, errors.New("nesting depth exceeds limit")
	}
	if p.pos >= len(p.src) {
		return flnValue{}, errors.New("unexpected end of input")
	}
	ch := p.src[p.pos]
	switch {
	case ch == '(':
		p.pos++
		if _, err := p.skipTrivia(); err != nil {
			return flnValue{}, err
		}
		if p.pos < len(p.src) && p.src[p.pos] == ')' {
			if err := p.bumpNode(); err != nil {
				return flnValue{}, err
			}
			p.pos++
			return flnValue{kind: kindUnit}, nil
		}
		inner, err := p.parseValue(depth + 1)
		if err != nil {
			return flnValue{}, err
		}
		if _, err := p.skipTrivia(); err != nil {
			return flnValue{}, err
		}
		if p.pos >= len(p.src) || p.src[p.pos] != ')' {
			return flnValue{}, errors.New("expected )")
		}
		p.pos++
		return inner, nil
	case ch == '[':
		return p.parseList(depth)
	case ch == '{':
		return p.parseRecord(depth)
	case ch == '"':
		if err := p.bumpNode(); err != nil {
			return flnValue{}, err
		}
		s, err := p.parseQuotedString()
		if err != nil {
			return flnValue{}, err
		}
		return flnValue{kind: kindString, strV: s}, nil
	case ch >= '0' && ch <= '9':
		if err := p.bumpNode(); err != nil {
			return flnValue{}, err
		}
		return p.parseNumber()
	case ch >= 'A' && ch <= 'Z':
		if err := p.bumpNode(); err != nil {
			return flnValue{}, err
		}
		name := p.scanIdent()
		return flnValue{kind: kindCon, con: name}, nil
	case ch >= 'a' && ch <= 'z':
		w := p.scanIdent()
		if w == "true" || w == "false" {
			if err := p.bumpNode(); err != nil {
				return flnValue{}, err
			}
			return flnValue{kind: kindBool, boolV: w == "true"}, nil
		}
		return flnValue{}, errors.New("unexpected identifier")
	default:
		return flnValue{}, errors.New("unexpected character")
	}
}

func (p *parser) parseValue(depth int) (flnValue, error) {
	if depth > maxDepth {
		return flnValue{}, errors.New("nesting depth exceeds limit")
	}
	if p.pos >= len(p.src) {
		return flnValue{}, errors.New("unexpected end of input")
	}
	ch := p.src[p.pos]
	if ch == '-' {
		if err := p.bumpNode(); err != nil {
			return flnValue{}, err
		}
		return p.parseNumber()
	}
	if ch >= 'A' && ch <= 'Z' {
		name := p.scanIdent()
		if err := p.bumpNode(); err != nil {
			return flnValue{}, err
		}
		var args []flnValue
		for {
			if _, err := p.skipTrivia(); err != nil {
				return flnValue{}, err
			}
			if !p.canStartConArg() {
				break
			}
			if len(args) >= maxCollectionLen {
				return flnValue{}, errors.New("collection length exceeds limit")
			}
			arg, err := p.parseAtom(depth + 1)
			if err != nil {
				return flnValue{}, err
			}
			args = append(args, arg)
		}
		return flnValue{kind: kindCon, con: name, items: args}, nil
	}
	return p.parseAtom(depth)
}

func (p *parser) parseList(depth int) (flnValue, error) {
	if err := p.bumpNode(); err != nil {
		return flnValue{}, err
	}
	p.pos++
	var items []flnValue
	for {
		if _, err := p.skipTrivia(); err != nil {
			return flnValue{}, err
		}
		if p.pos < len(p.src) && p.src[p.pos] == ']' {
			p.pos++
			return flnValue{kind: kindList, items: items}, nil
		}
		if len(items) >= maxCollectionLen {
			return flnValue{}, errors.New("collection length exceeds limit")
		}
		elem, err := p.parseValue(depth + 1)
		if err != nil {
			return flnValue{}, err
		}
		items = append(items, elem)
		if _, err := p.skipTrivia(); err != nil {
			return flnValue{}, err
		}
		if p.pos < len(p.src) && p.src[p.pos] == ',' {
			p.pos++
		} else if p.pos < len(p.src) && p.src[p.pos] == ']' {
			p.pos++
			return flnValue{kind: kindList, items: items}, nil
		} else {
			return flnValue{}, errors.New("expected , or ] in list")
		}
	}
}

func (p *parser) parseRecord(depth int) (flnValue, error) {
	if err := p.bumpNode(); err != nil {
		return flnValue{}, err
	}
	p.pos++
	var fields []flnField
	for {
		if _, err := p.skipTrivia(); err != nil {
			return flnValue{}, err
		}
		if p.pos < len(p.src) && p.src[p.pos] == '}' {
			p.pos++
			return flnValue{kind: kindRecord, fields: fields}, nil
		}
		if p.pos >= len(p.src) || !isIdentStart(p.src[p.pos]) {
			return flnValue{}, errors.New("expected field name")
		}
		if len(fields) >= maxCollectionLen {
			return flnValue{}, errors.New("collection length exceeds limit")
		}
		key := p.scanIdent()
		for _, prev := range fields {
			if prev.key == key {
				return flnValue{}, errors.New("duplicate record field")
			}
		}
		if _, err := p.skipTrivia(); err != nil {
			return flnValue{}, err
		}
		if p.pos >= len(p.src) || p.src[p.pos] != '=' {
			return flnValue{}, errors.New("expected = after field")
		}
		p.pos++
		if _, err := p.skipTrivia(); err != nil {
			return flnValue{}, err
		}
		val, err := p.parseValue(depth + 1)
		if err != nil {
			return flnValue{}, err
		}
		fields = append(fields, flnField{key: key, val: val})
		sawNL, err := p.skipTrivia()
		if err != nil {
			return flnValue{}, err
		}
		if p.pos < len(p.src) && p.src[p.pos] == '}' {
			p.pos++
			return flnValue{kind: kindRecord, fields: fields}, nil
		}
		if p.pos < len(p.src) && p.src[p.pos] == ';' {
			p.pos++
		} else if !sawNL {
			return flnValue{}, errors.New("expected ;, newline, or }")
		}
	}
}

func parseFln(text string) (flnValue, error) {
	if len(text) > maxInputSize {
		return flnValue{}, errors.New("input size exceeds limit")
	}
	p := &parser{src: text}
	if _, err := p.skipTrivia(); err != nil {
		return flnValue{}, err
	}
	val, err := p.parseValue(0)
	if err != nil {
		return flnValue{}, err
	}
	if _, err := p.skipTrivia(); err != nil {
		return flnValue{}, err
	}
	if p.pos != len(p.src) {
		return flnValue{}, errors.New("unexpected trailing tokens")
	}
	return val, nil
}
