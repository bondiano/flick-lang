// Hand-written Go counterpart of tools/bench/json.fl.
// Algorithm differences: uses Go's standard `encoding/json` (`json.Marshal` and
// `json.Unmarshal` directly on `[]item`) instead of encoding to an intermediate
// `Json` value before stringifying and parsing to `Json` before decoding.
package main

import (
	"encoding/json"
	"fmt"
	"strconv"
	"strings"
)

type item struct {
	Active bool     `json:"active"`
	ID     int32    `json:"id"`
	Name   string   `json:"name"`
	Note   *string  `json:"note"`
	Price  float64  `json:"price"`
	Tags   []string `json:"tags"`
}

func makeItems(round int32) []item {
	out := make([]item, 5000)
	five := "five"
	rTag := "r" + strconv.Itoa(int(round))
	for i := int32(0); i < 5000; i++ {
		var note *string
		if i%5 == 0 {
			s := five
			note = &s
		}
		out[i] = item{
			ID:     i,
			Name:   "item " + strconv.Itoa(int(i)),
			Tags:   []string{"t" + strconv.Itoa(int(i%7)), rTag},
			Price:  float64(i) * 1.25,
			Active: i%3 == 0,
			Note:   note,
		}
	}
	return out
}

func roundTrip(round int32) (int32, int32) {
	data, err := json.Marshal(makeItems(round))
	if err != nil {
		return 0, 0
	}
	text := string(data)
	var back []item
	if err := json.Unmarshal([]byte(text), &back); err != nil {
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
