// Hand-written Go counterpart of tools/bench/scan.fl.
// Algorithm differences: `count` is written as a Go `for` loop (no tail-call
// elimination in Go), `byChars` uses `strings.Split(text, "")`, and `byPlaces`
// indexes `text[at]` bytes directly rather than UTF-16 code units.
package main

import (
	"fmt"
	"strconv"
	"strings"
)

func byChars(text string) bool {
	if len(text) == 0 {
		return false
	}
	for _, c := range strings.Split(text, "") {
		if !(c >= "0" && c <= "9") {
			return false
		}
	}
	return true
}

func byPlaces(text string) bool {
	length := int32(len(text))
	var at int32
	ok := length > 0
	for ok && at < length {
		code := int32(text[at])
		ok = code >= 48 && code <= 57
		at++
	}
	return ok
}

func count(i, acc int32) int32 {
	for i != 0 {
		text := "12345678" + strconv.Itoa(int(i))
		if byChars(text) {
			acc++
		}
		if byPlaces(text) {
			acc++
		}
		i--
	}
	return acc
}

func main() {
	fmt.Println(count(1000000, 0))
}
