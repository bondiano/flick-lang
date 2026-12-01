// Hand-written Go counterpart of tools/bench/classes.fl.
// Algorithm differences: uses Go struct equality, direct typed comparisons with
// `slices.Equal` and `slices.CompareFunc`, and a mutated `map[keyPair]int32`
// for `keyed` (20 000 entries) instead of runtime class dictionaries and a
// persistent HAMT `HashMap`.
package main

import (
	"fmt"
	"slices"
	"strconv"
)

type point struct {
	x     int32
	y     int32
	label string
}

type optInt struct {
	val int32
	ok  bool
}

type keyPair struct {
	bucket int32
	opt    optInt
}

const size int32 = 200000

func makePoint(i int32) point {
	label := "odd"
	if i%2 == 0 {
		label = "even"
	}
	return point{x: i % 97, y: i % 31, label: label}
}

func makeOption(i int32) optInt {
	if i%3 == 0 {
		return optInt{}
	}
	return optInt{val: i % 1000, ok: true}
}

func showOptInt(o optInt) string {
	if !o.ok {
		return "None"
	}
	return "Some " + strconv.Itoa(int(o.val))
}

func cmpOptInt(a, b optInt) int {
	if !a.ok && !b.ok {
		return 0
	}
	if !a.ok {
		return -1
	}
	if !b.ok {
		return 1
	}
	if a.val < b.val {
		return -1
	}
	if a.val > b.val {
		return 1
	}
	return 0
}

func main() {
	numbers := make([]int32, size)
	for i := int32(0); i < size; i++ {
		numbers[i] = i
	}
	options := make([]optInt, len(numbers))
	for i, n := range numbers {
		options[i] = makeOption(n)
	}
	points := make([]point, len(numbers))
	for i, n := range numbers {
		points[i] = makePoint(n)
	}

	var shown int32
	for _, o := range options {
		shown += int32(len(showOptInt(o)))
	}

	third := makePoint(3)
	var equal int32
	for _, p := range points {
		if p == third {
			equal++
		}
	}

	some500 := optInt{val: 500, ok: true}
	var below int32
	for _, o := range options {
		if cmpOptInt(o, some500) < 0 {
			below++
		}
	}

	var lists int32
	for _, i := range numbers {
		left := []optInt{makeOption(i), {}}
		right := []optInt{makeOption(i + 1500), {}}
		if slices.Equal(left, right) {
			lists++
		}
	}

	var ordered int32
	for _, i := range numbers {
		left := []optInt{makeOption(i)}
		right := []optInt{makeOption(i + 1)}
		if slices.CompareFunc(left, right, cmpOptInt) > 0 {
			ordered++
		}
	}

	keyed := make(map[keyPair]int32)
	for i := int32(0); i < size/10; i++ {
		keyed[keyPair{bucket: i % 500, opt: makeOption(i)}] = i
	}

	fmt.Printf("[%d, %d, %d, %d, %d, %d]\n", shown, equal, below, lists, ordered, len(keyed))
}
