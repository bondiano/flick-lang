// Hand-written Go counterpart of tools/bench/projection_depth8.fl.
// Algorithm differences: uses a Go slice of nested structs and a `for` loop in
// `rounds` (Go has no tail-call elimination).
package main

import (
	"fmt"
	"os"
	"strconv"
)

type levelH struct{ h int32 }
type levelG struct{ g levelH }
type levelF struct{ f levelG }
type levelE struct{ e levelF }
type levelD struct{ d levelE }
type levelC struct{ c levelD }
type levelB struct{ b levelC }
type row struct{ a levelB }

const total int32 = 4000000

func sum(xs []int32) int32 {
	var acc int32
	for _, x := range xs {
		acc = (acc + x) % 1000003
	}
	return acc
}

func mapABCDEFGH(rows []row) []int32 {
	out := make([]int32, len(rows))
	for i := range rows {
		out[i] = rows[i].a.b.c.d.e.f.g.h
	}
	return out
}

func makeRow(i int32) row {
	return row{a: levelB{b: levelC{c: levelD{d: levelE{e: levelF{f: levelG{g: levelH{h: i}}}}}}}}
}

func rounds(rows []row, left, acc int32) int32 {
	for left != 0 {
		acc = (acc*31 + sum(mapABCDEFGH(rows))) % 1000003
		left--
	}
	return acc
}

func main() {
	size := int32(100000)
	if len(os.Args) > 1 {
		if parsed, err := strconv.ParseInt(os.Args[1], 10, 32); err == nil {
			size = int32(parsed)
		}
	}
	rows := make([]row, size)
	for i := int32(0); i < size; i++ {
		rows[i] = makeRow(i)
	}
	fmt.Println(rounds(rows, total/size, 0))
}
