//go:build !unix

package main

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"strings"
	"time"
)

func maxRssKiB(_ *os.ProcessState) int64 {
	return 0
}

func cleanupRssShim() {}

func runOncePlatform(bin string, args []string, env []string) ([]byte, float64, float64, int64, error) {
	var stdout, stderr bytes.Buffer
	cmd := exec.Command(bin, args...)
	cmd.Env = env
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	started := time.Now()
	err := cmd.Run()
	wall := time.Since(started)
	if err != nil {
		return nil, 0, 0, 0, fmt.Errorf("%s %s failed (%v):\n%s", bin, strings.Join(args, " "), err, stderr.String())
	}
	cpu := cmd.ProcessState.UserTime() + cmd.ProcessState.SystemTime()
	rss := maxRssKiB(cmd.ProcessState)
	return stdout.Bytes(), float64(cpu.Nanoseconds()) / 1e6, float64(wall.Nanoseconds()) / 1e6, rss, nil
}
