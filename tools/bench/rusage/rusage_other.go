//go:build !unix

package main

import "os"

func maxRssKiB(_ *os.ProcessState) int64 {
	return 0
}
