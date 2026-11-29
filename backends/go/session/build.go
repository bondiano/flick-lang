package main

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"time"
)

type phraseManifest struct {
	PhraseID    uint32   `json:"phrase_id"`
	Module      string   `json:"module"`
	ProgDir     string   `json:"prog_dir"`
	ActiveFiles []string `json:"active_files"`
	Cgo         bool     `json:"cgo"`
}

func readManifest(workDir, relPath string) (*phraseManifest, error) {
	full := relPath
	if !filepath.IsAbs(full) {
		full = filepath.Join(workDir, relPath)
	}
	data, err := os.ReadFile(full)
	if err != nil {
		return nil, fmt.Errorf("cannot read Go session manifest %q: %w", relPath, err)
	}
	var m phraseManifest
	if err := json.Unmarshal(data, &m); err != nil {
		return nil, fmt.Errorf("cannot decode Go session manifest %q: %w", relPath, err)
	}
	if m.ProgDir == "" {
		m.ProgDir = "prog"
	}
	return &m, nil
}

// cleanStaleGoFiles removes generated top-level `.go` files in progDir that are
// no longer part of activeFiles (e.g. after a rolled-back phrase) while leaving
// `repl_wire.go`, `go.mod`, `go.sum`, and `flickrt/` untouched.
func cleanStaleGoFiles(progDir string, activeFiles []string) error {
	keep := make(map[string]bool, len(activeFiles)+1)
	keep["repl_wire.go"] = true
	for _, f := range activeFiles {
		keep[filepath.Base(f)] = true
	}
	entries, err := os.ReadDir(progDir)
	if err != nil {
		return err
	}
	for _, entry := range entries {
		if entry.IsDir() {
			continue
		}
		name := entry.Name()
		if strings.HasSuffix(name, ".go") && !keep[name] {
			_ = os.Remove(filepath.Join(progDir, name))
		}
	}
	return nil
}

type buildOutcome struct {
	binPath     string
	buildMS     uint64
	interrupted bool
	diagnostic  string
}

func buildPhraseBinary(
	ctx context.Context,
	goBin string,
	workDir string,
	m *phraseManifest,
) buildOutcome {
	progDir := m.ProgDir
	if !filepath.IsAbs(progDir) {
		progDir = filepath.Join(workDir, progDir)
	}
	if err := cleanStaleGoFiles(progDir, m.ActiveFiles); err != nil {
		return buildOutcome{
			diagnostic: formatToolchainDiagnostic(m.PhraseID, err.Error()),
		}
	}
	ext := ""
	if runtime.GOOS == "windows" {
		ext = ".exe"
	}
	binDir := filepath.Join(workDir, "bin")
	_ = os.MkdirAll(binDir, 0o755)
	binPath := filepath.Join(binDir, fmt.Sprintf("session_p%d%s", m.PhraseID, ext))

	args := []string{"build", "-trimpath", "-buildvcs=false", "-o", binPath, "."}
	cmd := exec.CommandContext(ctx, goBin, args...)
	cmd.Dir = progDir
	env := append([]string{}, os.Environ()...)
	env = setEnv(env, "GOFLAGS", "-mod=mod")
	env = setEnv(env, "GOTOOLCHAIN", "local")
	if m.Cgo {
		env = setEnv(env, "CGO_ENABLED", "1")
	} else {
		env = setEnv(env, "CGO_ENABLED", "0")
	}
	cmd.Env = env
	var combined bytes.Buffer
	cmd.Stdout = &combined
	cmd.Stderr = &combined

	start := time.Now()
	err := cmd.Run()
	elapsed := uint64(time.Since(start).Milliseconds())
	if ctx.Err() != nil {
		return buildOutcome{
			buildMS:     elapsed,
			interrupted: true,
		}
	}
	if err != nil {
		detail := strings.TrimSpace(combined.String())
		if detail == "" {
			detail = err.Error()
		}
		return buildOutcome{
			buildMS:    elapsed,
			diagnostic: formatToolchainDiagnostic(m.PhraseID, detail),
		}
	}
	return buildOutcome{
		binPath: binPath,
		buildMS: elapsed,
	}
}

func formatToolchainDiagnostic(phraseID uint32, detail string) string {
	lines := strings.Split(strings.TrimSpace(detail), "\n")
	var indented strings.Builder
	for i, line := range lines {
		if i > 0 {
			indented.WriteByte('\n')
		}
		indented.WriteString("    ")
		indented.WriteString(line)
	}
	return fmt.Sprintf(
		"error[FLICK-P012]: Go toolchain build failed for phrase <repl:%d>\n  note: go build output:\n%s",
		phraseID,
		indented.String(),
	)
}

func setEnv(env []string, key, value string) []string {
	prefix := key + "="
	for i, kv := range env {
		if strings.HasPrefix(kv, prefix) {
			env[i] = prefix + value
			return env
		}
	}
	return append(env, prefix+value)
}
