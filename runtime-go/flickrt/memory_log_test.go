package flickrt

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

func TestFileDigest(t *testing.T) {
	path := filepath.Join(t.TempDir(), "file")
	for _, size := range []int{0, 1, 55, 56, 63, 64, 65, 119, 120, 128, 70_000} {
		bytes := make([]byte, size)
		for i := range bytes {
			bytes[i] = byte(i * 7)
		}
		if err := os.WriteFile(path, bytes, 0o600); err != nil {
			t.Fatal(err)
		}
		want := sha256.Sum256(bytes)
		if got := fileDigest(path); got != hex.EncodeToString(want[:]) {
			t.Errorf("%d bytes: %s", size, got)
		}
	}
	if got := fileDigest(filepath.Join(t.TempDir(), "none")); got != "" {
		t.Errorf("a file that is not there: %q", got)
	}
}

type memoryLog struct {
	Schema      int
	Target      string
	Artifact    string
	Peaks       map[string]int64
	Allocations uint64
	Retained    uint64
}

// runLogged runs `body` as the program of a process of its own, and returns
// what its log says.
func runLogged(t *testing.T, body func(fb *Fiber)) memoryLog {
	t.Helper()
	if measuring {
		Main(body)
	}
	path := filepath.Join(t.TempDir(), "memory.json")
	run := exec.Command(os.Args[0], "-test.run=^"+t.Name()+"$")
	run.Env = append(os.Environ(), "FLICK_MEMORY="+path)
	if out, err := run.CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	var log memoryLog
	if text, err := os.ReadFile(path); err != nil {
		t.Fatal(err)
	} else if err := json.Unmarshal(text, &log); err != nil {
		t.Fatalf("%v: %s", err, text)
	}
	if log.Schema != 1 || log.Target != "go" || log.Artifact != fileDigest(os.Args[0]) {
		t.Errorf("the log is about another program: %+v", log)
	}
	return log
}

// Reservations count from the moment they are made until their scope closes.
func TestMemoryLogCountsReservations(t *testing.T) {
	const budget = 4096
	log := runLogged(t, func(fb *Fiber) {
		StaticArea(specU8, int32(100), uint8(0))
		for range 3 {
			region(fb, func(fb *Fiber, _ *Owner) Value {
				ArenaMakeIn(fb, int32(0), int32(budget))
				return ArenaMakeIn(fb, int32(0), int32(budget))
			})
		}
	})
	if got := log.Peaks["buffers"]; got != 2*budget {
		t.Errorf("buffers at most: %d", got)
	}
	if got := log.Peaks["static"]; got != 100+2*arenaSlotBytes {
		t.Errorf("static areas: %d", got)
	}
	if log.Peaks["heap"] < int64(log.Retained) || log.Retained == 0 {
		t.Errorf("heap: %+v", log)
	}
}

var kept [][]byte

// Allocations are those of Flick's main, and what it keeps is what the heap
// holds at its end.
func TestMemoryLogCountsAllocations(t *testing.T) {
	const blocks, size = 1000, 10_000
	log := runLogged(t, func(*Fiber) {
		for range blocks {
			kept = append(kept, make([]byte, size))
		}
	})
	if log.Allocations < blocks || log.Allocations > blocks+200 {
		t.Errorf("allocations: %d", log.Allocations)
	}
	if log.Retained < blocks*size || log.Peaks["heap"] < blocks*size {
		t.Errorf("retained: %+v", log)
	}
}

// A run that fails is measured too, and a process it starts writes no log.
func TestMemoryLogOfAFailedRun(t *testing.T) {
	path := filepath.Join(t.TempDir(), "memory.json")
	if measuring {
		Main(func(*Fiber) {
			if os.Getenv("FLICK_MEMORY") != "" {
				os.Exit(3)
			}
			panic(Defect{"stopped"})
		})
	}
	run := exec.Command(os.Args[0], "-test.run=^"+t.Name()+"$")
	run.Env = append(os.Environ(), "FLICK_MEMORY="+path)
	_ = run.Run()
	if code := run.ProcessState.ExitCode(); code != 1 {
		t.Errorf("exit code %d", code)
	}
	if _, err := os.Stat(path); err != nil {
		t.Error(err)
	}
}
