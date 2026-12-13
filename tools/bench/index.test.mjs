import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  buildRusage,
  checkNativeCoverage,
  discoverBenchPrograms,
  evaluateRow,
  formatReport,
  measureGroup,
  measurePair,
} from "./index.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));

test("every benchmark program has native Go and JS counterparts, header comments and a one-line budget", () => {
  const discovered = discoverBenchPrograms(here);
  const programs = discovered.map((p) => p.name).sort();
  assert.equal(programs.length >= 23, true);
  const streams = discovered.find((p) => p.name === "streams");
  assert.equal(streams?.kind, "project", "streams benchmark must be a project declaring stream dependency");
  const streamsManifest = readFileSync(path.join(here, "streams", "flick.toml"), "utf8");
  assert.match(streamsManifest, /^stream\s*=/m, "streams/flick.toml must declare the stream package");

  const nativeDir = path.join(here, "native");
  const nativeDirs = readdirSync(nativeDir, { withFileTypes: true })
    .filter((d) => d.isDirectory() && existsSync(path.join(nativeDir, d.name, "main.go")))
    .map((d) => d.name);

  const nativeJsDir = path.join(here, "native-js");
  const nativeJsFiles = readdirSync(nativeJsDir)
    .filter((f) => f.endsWith(".mjs"))
    .map((f) => path.basename(f, ".mjs"));

  const rawBudgets = readFileSync(path.join(here, "budgets.json"), "utf8");
  const budgets = JSON.parse(rawBudgets);
  assert.deepEqual(checkNativeCoverage(programs, nativeDirs, nativeJsFiles, budgets), []);

  for (const name of programs) {
    const goSource = readFileSync(path.join(nativeDir, name, "main.go"), "utf8");
    assert.match(goSource, /^\/\/ Hand-written Go counterpart of tools\/bench\//, `${name}/main.go missing header comment`);
    assert.match(goSource, /Algorithm differences:/, `${name}/main.go missing algorithm differences note`);

    const jsSource = readFileSync(path.join(nativeJsDir, `${name}.mjs`), "utf8");
    assert.match(jsSource, /^\/\/ Hand-written JavaScript counterpart of tools\/bench\//, `${name}.mjs missing header comment`);
    assert.match(jsSource, /Algorithm differences:/, `${name}.mjs missing algorithm differences note`);

    const budgetLines = rawBudgets.split("\n").filter((line) => line.includes(`"${name}":`));
    assert.equal(budgetLines.length, 1, `${name} budget must live on a single line in budgets.json`);
  }
});

test("rusage alternates binaries and command groups and catches stdout mismatches", () => {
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

    const group = measureGroup(rusageBin, { runs: 2, gogc: "400", cmds: [[progA], [progB]] });
    assert.equal(group.length, 2);
    assert.equal(group[0].stdout, "400:19999900000\n");
    assert.equal(group[1].stdout, "400:19999900000\n");

    const mismatched = measurePair(rusageBin, { runs: 1, gogc: "400", goBin: progA, nativeBin: progMismatch });
    assert.throws(() =>
      evaluateRow(
        {
          name: "probe",
          rtStdout: mismatched.go.stdout,
          rtCpuMs: 10,
          goStdout: mismatched.go.stdout,
          goWallMs: mismatched.go.wallMinMs,
          goCpuMs: Math.max(mismatched.go.cpuMinMs, 0.1),
          hasNative: true,
          nativeStdout: mismatched.native.stdout,
          nativeWallMs: mismatched.native.wallMinMs,
          nativeCpuMs: Math.max(mismatched.native.cpuMinMs, 0.1),
        },
        { probe: { go: 2, js: 2 } },
      ),
    );
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
});

test("formatReport prints JS rt/native, w/o startup, effect/native, Go/native and separates mutating rows", () => {
  const startup = evaluateRow(
    {
      name: "startup",
      rtStdout: "ok\n",
      rtWallMs: 40,
      rtCpuMs: 54,
      effectStdout: "ok\n",
      effectWallMs: 160,
      effectCpuMs: 200,
      hasNativeJs: true,
      nativeJsStdout: "ok\n",
      nativeJsWallMs: 14,
      nativeJsCpuMs: 20,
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
    { startup: { go: 1.3, js: 3.0 } },
    34,
  );
  const classes = evaluateRow(
    {
      name: "classes",
      rtStdout: "[1]\n",
      rtWallMs: 100,
      rtCpuMs: 104,
      effectStdout: "[1]\n",
      effectWallMs: 300,
      effectCpuMs: 310,
      hasNativeJs: true,
      nativeJsStdout: "[1]\n",
      nativeJsWallMs: 65,
      nativeJsCpuMs: 70,
      goStdout: "[1]\n",
      goWallMs: 10,
      goCpuMs: 10,
      goBytes: 2_800_000,
      hasNative: true,
      nativeStdout: "[1]\n",
      nativeWallMs: 5,
      nativeCpuMs: 5,
      nativeBytes: 2_400_000,
    },
    { classes: { go: 2.5, js: 1.6 } },
    34,
  );
  const single = evaluateRow(
    {
      name: "exchange",
      rtStdout: "done\n",
      rtWallMs: 40,
      rtCpuMs: 40,
      effectStdout: "done\n",
      effectWallMs: 80,
      effectCpuMs: 80,
      hasNativeJs: false,
      goStdout: "done\n",
      goWallMs: 5.0,
      goCpuMs: 4.5,
      goBytes: 5_100_000,
      hasNative: false,
    },
    {},
    34,
  );
  const report = formatReport([startup, classes, single], {
    cpu: "Test CPU",
    node: "v24.22.3",
    go: "go1.27.3 linux/amd64",
    gogc: "400",
    jsRuns: 5,
    goRuns: 11,
    startupModules: 22,
    loadBefore: "0.10 0.10 0.10",
    loadAfter: "0.10 0.10 0.10",
  });
  assert.match(report, /startup on rt: 22 ES modules/);
  assert.match(report, /\| rt \/ native \| w\/o startup \| effect \/ native \| JS budget \|/);
  assert.match(report, /\| startup \| 54\.0 \| 20\.0 \| 2\.70 \| 1\.00 \| 10\.00 \| 3 \| 1\.2 \| 1\.1 \| 1\.09 \| 1\.3 \| 2\.65 \| 2\.36 \|/);
  assert.match(report, /Mutated in place in native/);
  assert.match(report, /\| classes\* \| 104\.0 \| 70\.0 \| 1\.49 \| 1\.00 \| 4\.43 \| 1\.6 \|/);
  assert.match(report, /\| exchange \| 40\.0 \| — \| — \| — \| — \| — \| 4\.5 \| — \| — \| — \| 5\.10 \| — \|/);
});
