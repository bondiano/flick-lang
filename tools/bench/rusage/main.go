// Times one executable or an alternated pair of executables, reporting least
// user+sys CPU time from os.ProcessState and least/median wall time after one
// warm-up per executable.
package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"slices"
	"strconv"
	"strings"
	"time"
)

type stats struct {
	Stdout        string    `json:"stdout"`
	CPUMinMs      float64   `json:"cpuMinMs"`
	WallMinMs     float64   `json:"wallMinMs"`
	WallMedianMs  float64   `json:"wallMedianMs"`
	WallMaxMs     float64   `json:"wallMaxMs"`
	WallSpreadMs  float64   `json:"wallSpreadMs"`
	WallSamplesMs []float64 `json:"wallSamplesMs,omitempty"`
	MaxRssKb      int64     `json:"maxRssKb"`
}

type pairReport struct {
	Go     stats `json:"go"`
	Native stats `json:"native"`
}

type groupReport struct {
	Items []stats `json:"items"`
}

func withEnv(gogc string) []string {
	base := os.Environ()
	if gogc == "" {
		return base
	}
	out := make([]string, 0, len(base)+1)
	for _, kv := range base {
		if !strings.HasPrefix(kv, "GOGC=") {
			out = append(out, kv)
		}
	}
	return append(out, "GOGC="+gogc)
}

func runOnce(bin string, args []string, env []string) ([]byte, float64, float64, int64, error) {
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

func summarize(stdout []byte, cpu, wall []float64, rss []int64) stats {
	rawWall := slices.Clone(wall)
	slices.Sort(cpu)
	slices.Sort(wall)
	var peakRss int64
	for _, r := range rss {
		if r > peakRss {
			peakRss = r
		}
	}
	return stats{
		Stdout:        string(stdout),
		CPUMinMs:      cpu[0],
		WallMinMs:     wall[0],
		WallMedianMs:  wall[len(wall)/2],
		WallMaxMs:     wall[len(wall)-1],
		WallSpreadMs:  wall[len(wall)-1] - wall[0],
		WallSamplesMs: rawWall,
		MaxRssKb:      peakRss,
	}
}

func measureSingle(bin string, args []string, runs int, env []string) (stats, error) {
	want, _, _, _, err := runOnce(bin, args, env)
	if err != nil {
		return stats{}, err
	}
	cpu := make([]float64, 0, runs)
	wall := make([]float64, 0, runs)
	rss := make([]int64, 0, runs)
	for i := 0; i < runs; i++ {
		got, c, w, r, err := runOnce(bin, args, env)
		if err != nil {
			return stats{}, err
		}
		if !bytes.Equal(got, want) {
			return stats{}, fmt.Errorf("%s stdout changed across runs", bin)
		}
		cpu = append(cpu, c)
		wall = append(wall, w)
		rss = append(rss, r)
	}
	return summarize(want, cpu, wall, rss), nil
}

func measurePair(goBin, nativeBin string, args []string, runs int, env []string) (pairReport, error) {
	goWant, _, _, _, err := runOnce(goBin, args, env)
	if err != nil {
		return pairReport{}, err
	}
	nativeWant, _, _, _, err := runOnce(nativeBin, args, env)
	if err != nil {
		return pairReport{}, err
	}
	goCPU := make([]float64, 0, runs)
	goWall := make([]float64, 0, runs)
	goRss := make([]int64, 0, runs)
	nativeCPU := make([]float64, 0, runs)
	nativeWall := make([]float64, 0, runs)
	nativeRss := make([]int64, 0, runs)

	step := func(bin string, want []byte, cpu, wall *[]float64, rss *[]int64) error {
		got, c, w, r, err := runOnce(bin, args, env)
		if err != nil {
			return err
		}
		if !bytes.Equal(got, want) {
			return fmt.Errorf("%s stdout changed across runs", bin)
		}
		*cpu = append(*cpu, c)
		*wall = append(*wall, w)
		*rss = append(*rss, r)
		return nil
	}

	for i := 0; i < runs; i++ {
		if i%2 == 0 {
			if err := step(goBin, goWant, &goCPU, &goWall, &goRss); err != nil {
				return pairReport{}, err
			}
			if err := step(nativeBin, nativeWant, &nativeCPU, &nativeWall, &nativeRss); err != nil {
				return pairReport{}, err
			}
		} else {
			if err := step(nativeBin, nativeWant, &nativeCPU, &nativeWall, &nativeRss); err != nil {
				return pairReport{}, err
			}
			if err := step(goBin, goWant, &goCPU, &goWall, &goRss); err != nil {
				return pairReport{}, err
			}
		}
	}
	return pairReport{
		Go:     summarize(goWant, goCPU, goWall, goRss),
		Native: summarize(nativeWant, nativeCPU, nativeWall, nativeRss),
	}, nil
}

func measureGroup(cmds [][]string, runs int, env []string) (groupReport, error) {
	k := len(cmds)
	if k == 0 {
		return groupReport{}, fmt.Errorf("empty command group")
	}
	wants := make([][]byte, k)
	cpus := make([][]float64, k)
	walls := make([][]float64, k)
	rsses := make([][]int64, k)
	for idx, cmd := range cmds {
		if len(cmd) == 0 {
			return groupReport{}, fmt.Errorf("empty command at index %d", idx)
		}
		want, _, _, _, err := runOnce(cmd[0], cmd[1:], env)
		if err != nil {
			return groupReport{}, err
		}
		wants[idx] = want
		cpus[idx] = make([]float64, 0, runs)
		walls[idx] = make([]float64, 0, runs)
		rsses[idx] = make([]int64, 0, runs)
	}
	for r := 0; r < runs; r++ {
		for offset := 0; offset < k; offset++ {
			idx := (r + offset) % k
			cmd := cmds[idx]
			got, c, w, m, err := runOnce(cmd[0], cmd[1:], env)
			if err != nil {
				return groupReport{}, err
			}
			if !bytes.Equal(got, wants[idx]) {
				return groupReport{}, fmt.Errorf("%s stdout changed across runs", strings.Join(cmd, " "))
			}
			cpus[idx] = append(cpus[idx], c)
			walls[idx] = append(walls[idx], w)
			rsses[idx] = append(rsses[idx], m)
		}
	}
	items := make([]stats, k)
	for idx := range cmds {
		items[idx] = summarize(wants[idx], cpus[idx], walls[idx], rsses[idx])
	}
	return groupReport{Items: items}, nil
}

func usage() {
	fmt.Fprintln(os.Stderr, "usage: rusage --runs <n> [--gogc <val>] (--pair <go> <native> [-- args...] | --group <json> | -- <cmd> [args...])")
	os.Exit(2)
}

func main() {
	runs := 7
	gogc := ""
	pair := false
	groupJSON := ""
	var goBin, nativeBin string
	var rest []string

	args := os.Args[1:]
	for i := 0; i < len(args); i++ {
		switch args[i] {
		case "--runs":
			i++
			if i >= len(args) {
				usage()
			}
			n, err := strconv.Atoi(args[i])
			if err != nil || n < 1 {
				usage()
			}
			runs = n
		case "--gogc":
			i++
			if i >= len(args) {
				usage()
			}
			gogc = args[i]
		case "--pair":
			if i+2 >= len(args) {
				usage()
			}
			pair = true
			goBin = args[i+1]
			nativeBin = args[i+2]
			i += 2
		case "--group":
			i++
			if i >= len(args) {
				usage()
			}
			groupJSON = args[i]
		case "--":
			rest = args[i+1:]
			i = len(args)
		default:
			usage()
		}
	}

	env := withEnv(gogc)
	enc := json.NewEncoder(os.Stdout)
	if groupJSON != "" {
		var cmds [][]string
		if err := json.Unmarshal([]byte(groupJSON), &cmds); err != nil {
			fmt.Fprintf(os.Stderr, "invalid --group JSON: %v\n", err)
			os.Exit(2)
		}
		rep, err := measureGroup(cmds, runs, env)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		if err := enc.Encode(rep); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		return
	}
	if pair {
		rep, err := measurePair(goBin, nativeBin, rest, runs, env)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		if err := enc.Encode(rep); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		return
	}
	if len(rest) == 0 {
		usage()
	}
	rep, err := measureSingle(rest[0], rest[1:], runs, env)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	if err := enc.Encode(rep); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
