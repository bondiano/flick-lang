package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"sync"
	"time"
)

const protocolVersion uint64 = 1

type incomingMsg struct {
	msg map[string]any
	err error
}

func main() {
	goBin := os.Getenv("FLICK_GO_BIN")
	if goBin == "" {
		goBin = "go"
	}
	workDir, err := os.Getwd()
	if err != nil {
		os.Exit(2)
	}
	if filepath.Base(workDir) == "runner" {
		workDir = filepath.Dir(workDir)
	}

	var cancelMu sync.Mutex
	var activeCancel context.CancelFunc
	setCancel := func(fn context.CancelFunc) {
		cancelMu.Lock()
		activeCancel = fn
		cancelMu.Unlock()
	}
	triggerInterrupt := func() {
		cancelMu.Lock()
		fn := activeCancel
		cancelMu.Unlock()
		if fn != nil {
			fn()
		}
	}

	frames := make(chan incomingMsg, 16)
	go func() {
		defer close(frames)
		for {
			raw, err := readFrame(os.Stdin)
			if err != nil {
				frames <- incomingMsg{err: err}
				return
			}
			m, ok := raw.(map[string]any)
			if !ok {
				frames <- incomingMsg{err: errors.New("expected CBOR map frame")}
				return
			}
			if strField(m, "op") == "interrupt" {
				triggerInterrupt()
				continue
			}
			frames <- incomingMsg{msg: m}
			if strField(m, "op") == "shutdown" {
				return
			}
		}
	}()

	loaded := map[uint32]*phraseManifest{}
	for item := range frames {
		if item.err != nil {
			if !errors.Is(item.err, io.EOF) && !errors.Is(item.err, io.ErrUnexpectedEOF) {
				_ = writeFrame(os.Stdout, map[string]any{
					"op":      "error",
					"message": item.err.Error(),
				})
			}
			break
		}
		m := item.msg
		switch strField(m, "op") {
		case "hello":
			if err := writeFrame(os.Stdout, map[string]any{
				"op":               "ready",
				"protocol_version": protocolVersion,
			}); err != nil {
				os.Exit(1)
			}
		case "ping":
			if err := writeFrame(os.Stdout, map[string]any{
				"op":  "pong",
				"seq": uintField(m, "seq"),
			}); err != nil {
				os.Exit(1)
			}
		case "load":
			pid := uint32(uintField(m, "phrase_id"))
			path := strField(m, "path")
			manifest, err := readManifest(workDir, path)
			if err != nil {
				_ = writeFrame(os.Stdout, map[string]any{
					"op":      "error",
					"message": err.Error(),
				})
				continue
			}
			loaded[pid] = manifest
			_ = writeFrame(os.Stdout, map[string]any{
				"op":        "loaded",
				"phrase_id": uint64(pid),
			})
		case "eval":
			pid := uint32(uintField(m, "phrase_id"))
			manifest, ok := loaded[pid]
			if !ok {
				_ = writeFrame(os.Stdout, map[string]any{
					"op":      "error",
					"message": fmt.Sprintf("phrase %d was not loaded before eval", pid),
				})
				continue
			}
			resp := handleEval(goBin, workDir, manifest, m, setCancel)
			_ = writeFrame(os.Stdout, resp)
		case "shutdown":
			return
		default:
			_ = writeFrame(os.Stdout, map[string]any{
				"op":      "error",
				"message": fmt.Sprintf("unsupported session op %q", strField(m, "op")),
			})
		}
	}
}

func handleEval(
	goBin string,
	workDir string,
	manifest *phraseManifest,
	evalMsg map[string]any,
	setCancel func(context.CancelFunc),
) map[string]any {
	ctx, cancel := context.WithCancel(context.Background())
	setCancel(cancel)
	defer func() {
		setCancel(nil)
		cancel()
	}()

	buildRes := buildPhraseBinary(ctx, goBin, workDir, manifest)
	if buildRes.interrupted {
		return map[string]any{
			"op":         "interrupted",
			"phrase_id":  uint64(manifest.PhraseID),
			"finalized":  false,
			"stdout":     "",
			"stderr":     "",
			"elapsed_ms": buildRes.buildMS,
		}
	}
	if buildRes.diagnostic != "" {
		return map[string]any{
			"op":        "result",
			"phrase_id": uint64(manifest.PhraseID),
			"outcome": map[string]any{
				"status":  "fault",
				"message": buildRes.diagnostic,
			},
			"stdout":     "",
			"stderr":     "",
			"elapsed_ms": buildRes.buildMS,
			"build_ms":   buildRes.buildMS,
			"run_ms":     uint64(0),
		}
	}

	reqFile := filepath.Join(workDir, fmt.Sprintf("req_p%d.json", manifest.PhraseID))
	resFile := filepath.Join(workDir, fmt.Sprintf("res_p%d.json", manifest.PhraseID))
	defer os.Remove(reqFile)
	defer os.Remove(resFile)

	reqBytes, err := json.Marshal(normalizeForJSON(evalMsg))
	if err != nil {
		return faultResponse(manifest.PhraseID, buildRes.buildMS, 0, "", "", err.Error())
	}
	if err := os.WriteFile(reqFile, reqBytes, 0o600); err != nil {
		return faultResponse(manifest.PhraseID, buildRes.buildMS, 0, "", "", err.Error())
	}

	cmd := exec.Command(buildRes.binPath)
	cmd.Dir = workDir
	cmd.Env = append(os.Environ(),
		"FLICK_REPL_REQUEST_FILE="+reqFile,
		"FLICK_REPL_RESULT_FILE="+resFile,
	)
	var outBuf, errBuf bytes.Buffer
	cmd.Stdout = &outBuf
	cmd.Stderr = &errBuf

	runStart := time.Now()
	if err := cmd.Start(); err != nil {
		return faultResponse(manifest.PhraseID, buildRes.buildMS, 0, "", "", err.Error())
	}
	waitCh := make(chan error, 1)
	go func() { waitCh <- cmd.Wait() }()

	interrupted := false
	var runErr error
	select {
	case runErr = <-waitCh:
	case <-ctx.Done():
		interrupted = true
		if cmd.Process != nil {
			_ = cmd.Process.Signal(os.Interrupt)
		}
		select {
		case runErr = <-waitCh:
		case <-time.After(1200 * time.Millisecond):
			if cmd.Process != nil {
				_ = cmd.Process.Kill()
			}
			runErr = <-waitCh
		}
	}
	runMS := uint64(time.Since(runStart).Milliseconds())
	totalMS := buildRes.buildMS + runMS
	stdoutStr := outBuf.String()
	stderrStr := errBuf.String()

	resBytes, readErr := os.ReadFile(resFile)
	if readErr != nil {
		if interrupted {
			return map[string]any{
				"op":         "interrupted",
				"phrase_id":  uint64(manifest.PhraseID),
				"finalized":  false,
				"stdout":     stdoutStr,
				"stderr":     stderrStr,
				"elapsed_ms": totalMS,
			}
		}
		msg := "Go session process exited without writing a result"
		if runErr != nil {
			msg = fmt.Sprintf("%s: %v", msg, runErr)
		}
		if s := string(bytes.TrimSpace(errBuf.Bytes())); s != "" {
			msg = msg + "\n" + s
		}
		return faultResponse(manifest.PhraseID, buildRes.buildMS, runMS, stdoutStr, stderrStr, msg)
	}

	var decoded map[string]any
	dec := json.NewDecoder(bytes.NewReader(resBytes))
	dec.UseNumber()
	if err := dec.Decode(&decoded); err != nil {
		return faultResponse(manifest.PhraseID, buildRes.buildMS, runMS, stdoutStr, stderrStr, err.Error())
	}
	decoded = normalizeFromJSON(decoded).(map[string]any)
	if strField(decoded, "op") == "interrupted" {
		finalized, _ := decoded["finalized"].(bool)
		return map[string]any{
			"op":         "interrupted",
			"phrase_id":  uint64(manifest.PhraseID),
			"finalized":  finalized,
			"stdout":     stdoutStr,
			"stderr":     stderrStr,
			"elapsed_ms": totalMS,
		}
	}
	outcome, ok := decoded["outcome"].(map[string]any)
	if !ok {
		return faultResponse(manifest.PhraseID, buildRes.buildMS, runMS, stdoutStr, stderrStr, "malformed result payload from Go session binary")
	}
	return map[string]any{
		"op":         "result",
		"phrase_id":  uint64(manifest.PhraseID),
		"outcome":    outcome,
		"stdout":     stdoutStr,
		"stderr":     stderrStr,
		"elapsed_ms": totalMS,
		"build_ms":   buildRes.buildMS,
		"run_ms":     runMS,
	}
}

func faultResponse(pid uint32, buildMS, runMS uint64, stdout, stderr, msg string) map[string]any {
	return map[string]any{
		"op":        "result",
		"phrase_id": uint64(pid),
		"outcome": map[string]any{
			"status":  "fault",
			"message": msg,
		},
		"stdout":     stdout,
		"stderr":     stderr,
		"elapsed_ms": buildMS + runMS,
		"build_ms":   buildMS,
		"run_ms":     runMS,
	}
}

func normalizeForJSON(v any) any {
	switch x := v.(type) {
	case map[string]any:
		out := make(map[string]any, len(x))
		for k, val := range x {
			out[k] = normalizeForJSON(val)
		}
		return out
	case []any:
		out := make([]any, len(x))
		for i, item := range x {
			out[i] = normalizeForJSON(item)
		}
		return out
	default:
		return v
	}
}

func normalizeFromJSON(v any) any {
	switch x := v.(type) {
	case map[string]any:
		out := make(map[string]any, len(x))
		for k, val := range x {
			out[k] = normalizeFromJSON(val)
		}
		return out
	case []any:
		out := make([]any, len(x))
		for i, item := range x {
			out[i] = normalizeFromJSON(item)
		}
		return out
	case json.Number:
		if u, err := x.Int64(); err == nil {
			return u
		}
		if f, err := x.Float64(); err == nil {
			return f
		}
		return x.String()
	default:
		return v
	}
}

func strField(m map[string]any, key string) string {
	s, _ := m[key].(string)
	return s
}

func uintField(m map[string]any, key string) uint64 {
	switch x := m[key].(type) {
	case uint64:
		return x
	case int64:
		if x >= 0 {
			return uint64(x)
		}
	case int:
		if x >= 0 {
			return uint64(x)
		}
	}
	return 0
}
