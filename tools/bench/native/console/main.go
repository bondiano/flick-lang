// Hand-written Go counterpart of tools/bench/console.fl.
// Algorithm differences: writes buffered lines with bufio.Writer over os.Stdout
// directly instead of dispatching each line through the Host.Console service.
package main

import (
	"bufio"
	"os"
)

func main() {
	w := bufio.NewWriterSize(os.Stdout, 64<<10)
	for i := int32(0); i < 100000; i++ {
		w.WriteString("line\n")
	}
	w.Flush()
}
