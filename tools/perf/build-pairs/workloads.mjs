// Paired idiomatic Flick + hand-written Go build workloads (#2547).
//
// Each workload matches useful work, dependency shape, exported boundaries,
// and externally observed stdout. Source synthesis always runs outside the
// build timer and reports exact source sizes, declarations, and package counts.
import { buildGenericsEffects, buildScale100k } from "./workloads_heavy.mjs";

const baseManifest = (deps = "") => `schema-version = 1

[project]
kind = "app"
entry = "Bench.Main"
source-dir = "src"

[build]
out-dir = "dist"
profile = "release"

[tools]
"flick/native" = ["opt", "llc", "clang"]

[dependencies]
std = "0.5.0"
${deps}`;

const libManifest = (name) => `schema-version = 1

[package]
name = "${name}"
version = "0.1.0"

[project]
kind = "lib"
source-dir = "src"

[dependencies]
std = "0.5.0"
`;

function flickMain(imports, expr) {
  return `module Bench.Main exposing (main)

import Host
import Int
${imports}

main : Unit ->{IO} Unit
let main () = Host.raw_stdout_line (Int.to_string (${expr}))
`;
}

function goMod(modulePath, replaceDep = false) {
  const extra = replaceDep
    ? `\nrequire example.com/pairdep v0.0.0\nreplace example.com/pairdep => ./dep\n`
    : "";
  return `module ${modulePath}\n\ngo 1.22\n${extra}`;
}

const helpers = { baseManifest, libManifest, flickMain, goMod };

export function countSnapshotStats(files, lang) {
  let bytes = 0;
  let lines = 0;
  let declarations = 0;
  const packages = new Set();
  for (const [rel, text] of Object.entries(files)) {
    const isCode = lang === "flick" ? rel.endsWith(".fl") : rel.endsWith(".go");
    if (!isCode) continue;
    bytes += Buffer.byteLength(text, "utf8");
    const split = text.split("\n");
    lines += split.length - (text.endsWith("\n") ? 1 : 0);
    if (lang === "flick") {
      const m = /^module\s+([A-Za-z0-9_.]+)/m.exec(text);
      if (m) packages.add(m[1]);
      for (const line of split) {
        if (/^(let|type|class|effect)\s+[A-Za-z_]/.test(line)) declarations++;
      }
    } else {
      const m = /^package\s+([A-Za-z0-9_]+)/m.exec(text);
      if (m) packages.add(rel.split("/").slice(0, -1).join("/") || m[1]);
      for (const line of split) {
        if (/^(func|type|var|const)\s+[A-Za-z_]/.test(line)) declarations++;
      }
    }
  }
  return {
    files: Object.keys(files).filter((f) => (lang === "flick" ? f.endsWith(".fl") : f.endsWith(".go"))).length,
    bytes,
    lines,
    declarations,
    packages: packages.size,
  };
}

function buildSmall() {
  const depFl = `module Dep exposing (offset)\n\noffset : Int -> Int\nlet offset x = x + 10\n`;
  const libFl = `module Bench.Lib exposing (compute)\n\nimport Dep\n\ncompute : Int -> Int\nlet compute n = Dep.offset (n * 3 + 2)\n`;
  const flickBase = {
    "flick.toml": baseManifest('dep = { path = "dep" }\n'),
    "dep/flick.toml": libManifest("dep"),
    "dep/src/Dep.fl": depFl,
    "src/Bench/Lib.fl": libFl,
    "src/Bench/Main.fl": flickMain("import Bench.Lib", "Bench.Lib.compute 10"),
  };

  const depGo = `package dep\n\nfunc Offset(x int) int {\n\treturn x + 10\n}\n`;
  const libGo = `package lib\n\nimport "example.com/pairdep"\n\nfunc Compute(n int) int {\n\treturn dep.Offset(n*3 + 2)\n}\n`;
  const mainGo = `package main\n\nimport (\n\t"fmt"\n\t"example.com/small/pkg/lib"\n)\n\nfunc main() {\n\tfmt.Println(lib.Compute(10))\n}\n`;
  const goBase = {
    "go.mod": goMod("example.com/small", true),
    "dep/go.mod": "module example.com/pairdep\n\ngo 1.22\n",
    "dep/dep.go": depGo,
    "pkg/lib/lib.go": libGo,
    "cmd/app/main.go": mainGo,
  };

  return {
    name: "small",
    description: "Small CLI tool with one local library dependency",
    expectedBase: "42",
    flick: { base: flickBase, entry: "src/Bench/Main.fl", outBinary: "dist/app" },
    go: { base: goBase, pkg: "./cmd/app", outBinary: "dist/app" },
    edits: {
      comment: {
        flick: { "src/Bench/Lib.fl": libFl + "// metadata-only trailing comment\n" },
        go: { "pkg/lib/lib.go": libGo + "// metadata-only trailing comment\n" },
        expected: "42",
      },
      body: {
        flick: { "src/Bench/Lib.fl": libFl.replace("n * 3 + 2", "n * 3 + 5") },
        go: { "pkg/lib/lib.go": libGo.replace("n*3 + 2", "n*3 + 5") },
        expected: "45",
      },
      "signature-effect": {
        flick: {
          "src/Bench/Lib.fl":
            "module Bench.Lib exposing (compute)\n\nimport Dep\n\ncompute : Int -> Int -> Int\nlet compute n k = Dep.offset (n * 3 + k)\n",
          "src/Bench/Main.fl": flickMain("import Bench.Lib", "Bench.Lib.compute 10 7"),
        },
        go: {
          "pkg/lib/lib.go":
            'package lib\n\nimport "example.com/pairdep"\n\nfunc Compute(n int, k int) int {\n\treturn dep.Offset(n*3 + k)\n}\n',
          "cmd/app/main.go": mainGo.replace("lib.Compute(10)", "lib.Compute(10, 7)"),
        },
        expected: "47",
      },
      "dep-edit": {
        flick: { "dep/src/Dep.fl": depFl.replace("x + 10", "x + 20") },
        go: { "dep/dep.go": depGo.replace("x + 10", "x + 20") },
        expected: "52",
      },
    },
  };
}

function buildWide(leafCount = 32) {
  const flickFiles = {
    "flick.toml": baseManifest('dep = { path = "dep" }\n'),
    "dep/flick.toml": libManifest("dep"),
    "dep/src/Dep.fl": "module Dep exposing (base)\n\nbase : Int\nlet base = 1\n",
  };
  const goFiles = {
    "go.mod": goMod("example.com/wide", true),
    "dep/go.mod": "module example.com/pairdep\n\ngo 1.22\n",
    "dep/dep.go": "package dep\n\nfunc Base() int {\n\treturn 1\n}\n",
  };

  const flImports = [];
  const flTerms = [];
  const goImports = ['\t"fmt"'];
  const goTerms = [];
  let sum = 0;

  for (let i = 1; i <= leafCount; i++) {
    const mod = `Leaf${i}`;
    const pkg = `leaf${i}`;
    sum += i + 1;
    flickFiles[`src/Bench/${mod}.fl`] =
      `module Bench.${mod} exposing (value)\n\nimport Dep\n\nvalue : Int -> Int\nlet value x = x + ${i} + Dep.base\n`;
    flImports.push(`import Bench.${mod}`);
    flTerms.push(`Bench.${mod}.value 0`);

    goFiles[`pkg/${pkg}/${pkg}.go`] =
      `package ${pkg}\n\nimport "example.com/pairdep"\n\nfunc Value(x int) int {\n\treturn x + ${i} + dep.Base()\n}\n`;
    goImports.push(`\t"example.com/wide/pkg/${pkg}"`);
    goTerms.push(`${pkg}.Value(0)`);
  }

  flickFiles["src/Bench/Main.fl"] = flickMain(flImports.join("\n"), flTerms.join(" + "));
  goFiles["cmd/app/main.go"] =
    `package main\n\nimport (\n${goImports.join("\n")}\n)\n\nfunc main() {\n\tfmt.Println(${goTerms.join(" + ")})\n}\n`;

  const leaf1Fl = flickFiles["src/Bench/Leaf1.fl"];
  const leaf1Go = goFiles["pkg/leaf1/leaf1.go"];

  return {
    name: "wide",
    description: `Wide dependency graph (${leafCount} leaf modules imported by Main)`,
    expectedBase: String(sum),
    flick: { base: flickFiles, entry: "src/Bench/Main.fl", outBinary: "dist/app" },
    go: { base: goFiles, pkg: "./cmd/app", outBinary: "dist/app" },
    edits: {
      comment: {
        flick: { "src/Bench/Leaf1.fl": leaf1Fl + "// comment edit on leaf 1\n" },
        go: { "pkg/leaf1/leaf1.go": leaf1Go + "// comment edit on leaf 1\n" },
        expected: String(sum),
      },
      body: {
        flick: { "src/Bench/Leaf1.fl": leaf1Fl.replace("x + 1", "x + 11") },
        go: { "pkg/leaf1/leaf1.go": leaf1Go.replace("x + 1", "x + 11") },
        expected: String(sum + 10),
      },
      "signature-effect": {
        flick: {
          "src/Bench/Leaf1.fl":
            "module Bench.Leaf1 exposing (value)\n\nimport Dep\n\nvalue : Int -> Int -> Int\nlet value x y = x + y + 1 + Dep.base\n",
          "src/Bench/Main.fl": flickFiles["src/Bench/Main.fl"].replace("Bench.Leaf1.value 0", "Bench.Leaf1.value 0 7"),
        },
        go: {
          "pkg/leaf1/leaf1.go":
            'package leaf1\n\nimport "example.com/pairdep"\n\nfunc Value(x int, y int) int {\n\treturn x + y + 1 + dep.Base()\n}\n',
          "cmd/app/main.go": goFiles["cmd/app/main.go"].replace("leaf1.Value(0)", "leaf1.Value(0, 7)"),
        },
        expected: String(sum + 7),
      },
      "dep-edit": {
        flick: { "dep/src/Dep.fl": "module Dep exposing (base)\n\nbase : Int\nlet base = 2\n" },
        go: { "dep/dep.go": "package dep\n\nfunc Base() int {\n\treturn 2\n}\n" },
        expected: String(sum + leafCount),
      },
    },
  };
}

function buildDeep(depth = 20) {
  const flickFiles = {
    "flick.toml": baseManifest('dep = { path = "dep" }\n'),
    "dep/flick.toml": libManifest("dep"),
    "dep/src/Dep.fl": "module Dep exposing (seed)\n\nseed : Int\nlet seed = 10\n",
  };
  const goFiles = {
    "go.mod": goMod("example.com/deep", true),
    "dep/go.mod": "module example.com/pairdep\n\ngo 1.22\n",
    "dep/dep.go": "package dep\n\nfunc Seed() int {\n\treturn 10\n}\n",
  };

  flickFiles["src/Bench/Step0.fl"] =
    "module Bench.Step0 exposing (run)\n\nimport Dep\n\nrun : Int -> Int\nlet run x = x + Dep.seed\n";
  goFiles["pkg/step0/step0.go"] =
    'package step0\n\nimport "example.com/pairdep"\n\nfunc Run(x int) int {\n\treturn x + dep.Seed()\n}\n';

  for (let i = 1; i < depth; i++) {
    flickFiles[`src/Bench/Step${i}.fl`] =
      `module Bench.Step${i} exposing (run)\n\nimport Bench.Step${i - 1}\n\nrun : Int -> Int\nlet run x = Bench.Step${i - 1}.run (x + 1)\n`;
    goFiles[`pkg/step${i}/step${i}.go`] =
      `package step${i}\n\nimport "example.com/deep/pkg/step${i - 1}"\n\nfunc Run(x int) int {\n\treturn step${i - 1}.Run(x + 1)\n}\n`;
  }

  const top = depth - 1;
  flickFiles["src/Bench/Main.fl"] = flickMain(`import Bench.Step${top}`, `Bench.Step${top}.run 0`);
  goFiles["cmd/app/main.go"] =
    `package main\n\nimport (\n\t"fmt"\n\t"example.com/deep/pkg/step${top}"\n)\n\nfunc main() {\n\tfmt.Println(step${top}.Run(0))\n}\n`;

  const baseSum = 10 + (depth - 1);
  return {
    name: "deep",
    description: `Deep dependency chain (${depth} modules in linear chain)`,
    expectedBase: String(baseSum),
    flick: { base: flickFiles, entry: "src/Bench/Main.fl", outBinary: "dist/app" },
    go: { base: goFiles, pkg: "./cmd/app", outBinary: "dist/app" },
    edits: {
      comment: {
        flick: { "src/Bench/Step0.fl": flickFiles["src/Bench/Step0.fl"] + "// comment in bottom chain module\n" },
        go: { "pkg/step0/step0.go": goFiles["pkg/step0/step0.go"] + "// comment in bottom chain module\n" },
        expected: String(baseSum),
      },
      body: {
        flick: { "src/Bench/Step0.fl": flickFiles["src/Bench/Step0.fl"].replace("x + Dep.seed", "x + Dep.seed + 3") },
        go: { "pkg/step0/step0.go": goFiles["pkg/step0/step0.go"].replace("x + dep.Seed()", "x + dep.Seed() + 3") },
        expected: String(baseSum + 3),
      },
      "signature-effect": {
        flick: {
          "src/Bench/Step0.fl":
            "module Bench.Step0 exposing (run)\n\nimport Dep\n\nrun : Int -> Int -> Int\nlet run x k = x + k + Dep.seed\n",
          "src/Bench/Step1.fl":
            "module Bench.Step1 exposing (run)\n\nimport Bench.Step0\n\nrun : Int -> Int\nlet run x = Bench.Step0.run (x + 1) 5\n",
        },
        go: {
          "pkg/step0/step0.go":
            'package step0\n\nimport "example.com/pairdep"\n\nfunc Run(x int, k int) int {\n\treturn x + k + dep.Seed()\n}\n',
          "pkg/step1/step1.go":
            'package step1\n\nimport "example.com/deep/pkg/step0"\n\nfunc Run(x int) int {\n\treturn step0.Run(x+1, 5)\n}\n',
        },
        expected: String(baseSum + 5),
      },
      "dep-edit": {
        flick: { "dep/src/Dep.fl": "module Dep exposing (seed)\n\nseed : Int\nlet seed = 25\n" },
        go: { "dep/dep.go": "package dep\n\nfunc Seed() int {\n\treturn 25\n}\n" },
        expected: String(baseSum + 15),
      },
    },
  };
}

export const ALL_WORKLOADS = ["small", "wide", "deep", "generics-effects", "scale-100k"];
export const ALL_SCENARIOS = [
  "cold",
  "warm-deps",
  "noop",
  "comment",
  "body",
  "signature-effect",
  "dep-edit",
];

export function createWorkload(name, opts = {}) {
  let w;
  switch (name) {
    case "small":
      w = buildSmall();
      break;
    case "wide":
      w = buildWide(opts.wideCount ?? 32);
      break;
    case "deep":
      w = buildDeep(opts.deepDepth ?? 20);
      break;
    case "generics-effects":
      w = buildGenericsEffects(helpers);
      break;
    case "scale-100k":
      w = buildScale100k(helpers, opts.scaleLines ?? 100_000);
      break;
    default:
      throw new Error(`unknown build-pairs workload: ${name}`);
  }
  w.stats = {
    flick: countSnapshotStats(w.flick.base, "flick"),
    go: countSnapshotStats(w.go.base, "go"),
  };
  return w;
}
