import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { buildRusage, checkNativeCoverage, evaluateRow, formatReport, measurePair } from "./index.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));

test("every tools/bench/*.fl has a native Go counterpart, a header comment and a one-line budget", () => {
  const programs = readdirSync(here)
    .filter((f) => f.endsWith(".fl"))
    .map((f) => path.basename(f, ".fl"))
    .sort();
  assert.equal(programs.length >= 23, true);

  const nativeDir = path.join(here, "native");
  const nativeDirs = readdirSync(nativeDir, { withFileTypes: true })
    .filter((d) => d.isDirectory() && existsSync(path.join(nativeDir, d.name, "main.go")))
    .map((d) => d.name);

  const rawBudgets = readFileSync(path.join(here, "budgets.json"), "utf8");
  const budgets = JSON.parse(rawBudgets);
  assert.deepEqual(checkNativeCoverage(programs, nativeDirs, budgets), []);

  for (const name of programs) {
    const source = readFileSync(path.join(nativeDir, name, "main.go"), "utf8");
    assert.match(source, /^\/\/ Hand-written Go counterpart of tools\/bench\//, `${name}/main.go missing header comment`);
    assert.match(source, /Algorithm differences:/, `${name}/main.go missing algorithm differences note`);
    const budgetLines = rawBudgets.split("\n").filter((line) => line.includes(`"${name}":`));
    assert.equal(budgetLines.length, 1, `${name} budget must live on a single line in budgets.json`);
  }
});

test("rusage alternates two Go binaries at the requested GOGC and catches stdout mismatches", () => {
  const tmpParent = path.join(here, "../../target/tmp");
  mkdirSync(tmpParent, { recursive: true });
  const tmp = mkdtempSync(path.join(tmpParent, "flick-bench-test-"));
  try {
    const rusageBin = buildRusage(tmp);
    const binExt = process.platform === "win32" ? ".exe" : "";
    const buildProg = (name, body) => {
      const dir = path.join(tmp, `${name}-src`);
      mkdirSync(dir, { recursive: true });
      writeFileSync(path.join(dir, "go.mod"), "module testprog\n\ngo 1.23\n");
      writeFileSync(path.join(dir, "main.go"), body);
      const bin = path.join(tmp, `${name}-bin${binExt}`);
      execFileSync("go", ["build", "-o", bin, "."], { cwd: dir });
      return bin;
    };

    const progA = buildProg(
      "a",
      `package main
import ("fmt"; "os")
func main() {
	var s int
	for i := 0; i < 200000; i++ { s += i }
	fmt.Printf("%s:%d\\n", os.Getenv("GOGC"), s)
}
`,
    );
    const progB = buildProg(
      "b",
      `package main
import ("fmt"; "os")
func main() {
	var s int
	for i := 0; i < 200000; i++ { s += i }
	fmt.Printf("%s:%d\\n", os.Getenv("GOGC"), s)
}
`,
    );
    const progMismatch = buildProg(
      "bad",
      `package main
import "fmt"
func main() { fmt.Println("wrong") }
`,
    );

    const matched = measurePair(rusageBin, { runs: 2, gogc: "400", goBin: progA, nativeBin: progB });
    assert.equal(matched.go.stdout, "400:19999900000\n");
    assert.equal(matched.native.stdout, "400:19999900000\n");
    assert.equal(matched.go.wallMinMs > 0, true);
    assert.equal(matched.native.wallMinMs > 0, true);

    const mismatched = measurePair(rusageBin, { runs: 1, gogc: "400", goBin: progA, nativeBin: progMismatch });
    assert.throws(() =>
      evaluateRow(
        {
          name: "probe",
          jsMs: 10,
          jsOutput: mismatched.go.stdout,
          goStdout: mismatched.go.stdout,
          goWallMs: mismatched.go.wallMinMs,
          goCpuMs: Math.max(mismatched.go.cpuMinMs, 0.1),
          hasNative: true,
          nativeStdout: mismatched.native.stdout,
          nativeWallMs: mismatched.native.wallMinMs,
          nativeCpuMs: Math.max(mismatched.native.cpuMinMs, 0.1),
        },
        { probe: 2 },
      ),
    );
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
});

test("formatReport prints Go and native executable sizes in megabytes", () => {
  const paired = evaluateRow(
    {
      name: "startup",
      jsMs: 32,
      jsOutput: "ok\n",
      goStdout: "ok\n",
      goWallMs: 1.5,
      goCpuMs: 1.2,
      goBytes: 2_650_000,
      hasNative: true,
      nativeStdout: "ok\n",
      nativeWallMs: 1.4,
      nativeCpuMs: 1.1,
      nativeBytes: 2_355_228,
    },
    { startup: 1.3 },
  );
  const single = evaluateRow(
    {
      name: "exchange",
      jsMs: 40,
      jsOutput: "done\n",
      goStdout: "done\n",
      goWallMs: 5.0,
      goCpuMs: 4.5,
      goBytes: 5_100_000,
      hasNative: false,
    },
    {},
  );
  const report = formatReport([paired, single], {
    cpu: "Test CPU",
    node: "v24.22.3",
    go: "go1.27.3 linux/amd64",
    gogc: "400",
    jsRuns: 5,
    goRuns: 11,
    loadBefore: "0.10 0.10 0.10",
    loadAfter: "0.10 0.10 0.10",
  });
  assert.match(report, /\| Go, MB \| native, MB \|/);
  assert.match(report, /\| startup \| 32\.0 \| 1\.5 \| 1\.2 \| 1\.4 \| 1\.1 \| 2\.65 \| 2\.36 \| 0\.05 \| 1\.09 \| 1\.3 \|/);
  assert.match(report, /\| exchange \| 40\.0 \| 5\.0 \| 4\.5 \| — \| — \| 5\.10 \| — \| 0\.13 \| — \| — \|/);
});
