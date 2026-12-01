// Hand-written Go counterpart of tools/bench/fln.fl.
// Algorithm differences: Go has no standard FLN package, so canonical single-line
// FLN formatting, recursive-descent FLN parsing and strict typed `item`
// encoding/decoding are written over Go structs, slices, `strconv` and `strings`
// (see fln.go in this package).
package main

import (
	"errors"
	"fmt"
	"math"
	"strconv"
	"strings"
)

type item struct {
	id     int32
	name   string
	tags   []string
	price  float64
	active bool
	note   *string
}

func encodeItems(xs []item) (string, error) {
	elems := make([]flnValue, len(xs))
	for i, it := range xs {
		tags := make([]flnValue, len(it.tags))
		for j, t := range it.tags {
			tags[j] = flnValue{kind: kindString, strV: t}
		}
		note := flnValue{kind: kindCon, con: "None"}
		if it.note != nil {
			note = flnValue{kind: kindCon, con: "Some", items: []flnValue{{kind: kindString, strV: *it.note}}}
		}
		elems[i] = flnValue{
			kind: kindRecord,
			fields: []flnField{
				{key: "id", val: flnValue{kind: kindInt, intV: int64(it.id)}},
				{key: "name", val: flnValue{kind: kindString, strV: it.name}},
				{key: "tags", val: flnValue{kind: kindList, items: tags}},
				{key: "price", val: flnValue{kind: kindFloat, floatV: it.price}},
				{key: "active", val: flnValue{kind: kindBool, boolV: it.active}},
				{key: "note", val: note},
			},
		}
	}
	return stringifyValue(canonicalize(flnValue{kind: kindList, items: elems}))
}

func decodeItem(v flnValue) (item, error) {
	if v.kind != kindRecord {
		return item{}, errors.New("expected record")
	}
	if len(v.fields) != 6 {
		return item{}, errors.New("unexpected field count")
	}
	var out item
	var seen uint8
	for _, f := range v.fields {
		switch f.key {
		case "id":
			if f.val.kind != kindInt || f.val.intV < math.MinInt32 || f.val.intV > math.MaxInt32 {
				return item{}, errors.New("invalid id")
			}
			out.id = int32(f.val.intV)
			seen |= 1 << 0
		case "name":
			if f.val.kind != kindString {
				return item{}, errors.New("invalid name")
			}
			out.name = f.val.strV
			seen |= 1 << 1
		case "tags":
			if f.val.kind != kindList {
				return item{}, errors.New("invalid tags")
			}
			tags := make([]string, len(f.val.items))
			for i, elem := range f.val.items {
				if elem.kind != kindString {
					return item{}, errors.New("invalid tag")
				}
				tags[i] = elem.strV
			}
			out.tags = tags
			seen |= 1 << 2
		case "price":
			if f.val.kind == kindFloat {
				out.price = f.val.floatV
			} else if f.val.kind == kindInt {
				out.price = float64(f.val.intV)
			} else {
				return item{}, errors.New("invalid price")
			}
			seen |= 1 << 3
		case "active":
			if f.val.kind != kindBool {
				return item{}, errors.New("invalid active")
			}
			out.active = f.val.boolV
			seen |= 1 << 4
		case "note":
			if f.val.kind != kindCon {
				return item{}, errors.New("invalid note")
			}
			if f.val.con == "None" && len(f.val.items) == 0 {
				out.note = nil
			} else if f.val.con == "Some" && len(f.val.items) == 1 && f.val.items[0].kind == kindString {
				s := f.val.items[0].strV
				out.note = &s
			} else {
				return item{}, errors.New("invalid note variant")
			}
			seen |= 1 << 5
		default:
			return item{}, errors.New("unknown field")
		}
	}
	if seen != 0x3f {
		return item{}, errors.New("missing required field")
	}
	return out, nil
}

func decodeItems(text string) ([]item, error) {
	root, err := parseFln(text)
	if err != nil {
		return nil, err
	}
	if root.kind != kindList {
		return nil, errors.New("expected list")
	}
	out := make([]item, len(root.items))
	for i, elem := range root.items {
		it, err := decodeItem(elem)
		if err != nil {
			return nil, err
		}
		out[i] = it
	}
	return out, nil
}

func makeItems(round int32) []item {
	out := make([]item, 500)
	five := "five"
	rTag := "r" + strconv.Itoa(int(round))
	for i := int32(0); i < 500; i++ {
		var note *string
		if i%5 == 0 {
			s := five
			note = &s
		}
		out[i] = item{
			id:     i,
			name:   "item " + strconv.Itoa(int(i)),
			tags:   []string{"t" + strconv.Itoa(int(i%7)), rTag},
			price:  float64(i) * 1.25,
			active: i%3 == 0,
			note:   note,
		}
	}
	return out
}

func roundTrip(round int32) (int32, int32) {
	text, err := encodeItems(makeItems(round))
	if err != nil {
		return 0, 0
	}
	back, err := decodeItems(text)
	if err != nil {
		return int32(len(text)), 0
	}
	return int32(len(text)), int32(len(back))
}

func main() {
	parts := make([]string, 5)
	for idx, r := range []int32{1, 2, 3, 4, 5} {
		a, b := roundTrip(r)
		parts[idx] = fmt.Sprintf("(%d, %d)", a, b)
	}
	fmt.Printf("[%s]\n", strings.Join(parts, ", "))
}
