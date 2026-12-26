// Heavy paired workloads (`generics-effects` and `scale-100k`) for #2547.

export function buildGenericsEffects({ baseManifest, libManifest, flickMain, goMod }) {
  const depFl = `module Dep exposing (Box(..), map_box, unbox, scale)

type Box a = Box a

map_box : (a -> b) -> Box a -> Box b
let map_box f b =
  match b with
  | Box v -> Box (f v)

unbox : Box a -> a
let unbox b =
  match b with
  | Box v -> v

scale : Int -> Int
let scale x = x + 1
`;
  const effectFl = `module Bench.Effect exposing (Probe, step, run_probe)

import Dep exposing (Box(..), map_box, unbox, scale)

effect Probe =
  control bump : Int -> Int

step : Int ->{Probe} Int
let step x = Probe.bump x

run_probe : Int -> Int -> Int
let run_probe n seed =
  try
    let mut i = 0
    let mut acc = seed
    while i < n do
      let v = unbox (map_box scale (Box (Probe.bump (acc + i))))
      acc = v % 100003
      i = i + 1
    acc
  with
  | Probe.bump x -> resume (x * 3 + 7)
`;
  const flickBase = {
    "flick.toml": baseManifest('dep = { path = "dep" }\n'),
    "dep/flick.toml": libManifest("dep"),
    "dep/src/Dep.fl": depFl,
    "src/Bench/Effect.fl": effectFl,
    "src/Bench/Main.fl": flickMain("import Bench.Effect", "Bench.Effect.run_probe 500 17"),
  };

  const depGo = `package dep

type Box[T any] struct{ V T }

func MapBox[A any, B any](f func(A) B, b Box[A]) Box[B] {
\treturn Box[B]{V: f(b.V)}
}

func Unbox[T any](b Box[T]) T {
\treturn b.V
}

func Scale(x int) int {
\treturn x + 1
}
`;
  const effGo = `package eff

import "example.com/pairdep"

type Probe interface {
\tBump(x int) int
}

type probeImpl struct{}

func (probeImpl) Bump(x int) int {
\treturn x*3 + 7
}

func Step(p Probe, x int) int {
\treturn p.Bump(x)
}

func RunProbe(n int, seed int) int {
\tp := probeImpl{}
\tacc := seed
\tfor i := 0; i < n; i++ {
\t\tv := dep.Unbox(dep.MapBox(dep.Scale, dep.Box[int]{V: p.Bump(acc + i)}))
\t\tacc = v % 100003
\t}
\treturn acc
}
`;
  const goBase = {
    "go.mod": goMod("example.com/geneff", true),
    "dep/go.mod": "module example.com/pairdep\n\ngo 1.22\n",
    "dep/dep.go": depGo,
    "pkg/eff/eff.go": effGo,
    "cmd/app/main.go":
      'package main\n\nimport (\n\t"fmt"\n\t"example.com/geneff/pkg/eff"\n)\n\nfunc main() {\n\tfmt.Println(eff.RunProbe(500, 17))\n}\n',
  };

  const evalProbe = (n, seed, mult, add, postAdd) => {
    let acc = seed;
    for (let i = 0; i < n; i++) {
      const bumped = (acc + i) * mult + add;
      acc = (bumped + postAdd) % 100003;
    }
    return String(acc);
  };

  return {
    name: "generics-effects",
    description: "Generic ADT transformations paired with algebraic effect handler loop",
    expectedBase: evalProbe(500, 17, 3, 7, 1),
    flick: { base: flickBase, entry: "src/Bench/Main.fl", outBinary: "dist/app" },
    go: { base: goBase, pkg: "./cmd/app", outBinary: "dist/app" },
    edits: {
      comment: {
        flick: { "src/Bench/Effect.fl": effectFl + "// effect comment\n" },
        go: { "pkg/eff/eff.go": effGo + "// effect comment\n" },
        expected: evalProbe(500, 17, 3, 7, 1),
      },
      body: {
        flick: { "src/Bench/Effect.fl": effectFl.replace("x * 3 + 7", "x * 3 + 11") },
        go: { "pkg/eff/eff.go": effGo.replace("x*3 + 7", "x*3 + 11") },
        expected: evalProbe(500, 17, 3, 11, 1),
      },
      "signature-effect": {
        flick: {
          "src/Bench/Effect.fl": effectFl
            .replace("run_probe : Int -> Int -> Int", "run_probe : Int -> Int -> Int -> Int")
            .replace("let run_probe n seed =", "let run_probe n seed bias =")
            .replace("resume (x * 3 + 7)", "resume (x * 3 + bias)"),
          "src/Bench/Main.fl": flickMain("import Bench.Effect", "Bench.Effect.run_probe 500 17 13"),
        },
        go: {
          "pkg/eff/eff.go": effGo
            .replace("type probeImpl struct{}", "type probeImpl struct{ bias int }")
            .replace("return x*3 + 7", "return x*3 + p.bias")
            .replace("func (probeImpl) Bump", "func (p probeImpl) Bump")
            .replace("func RunProbe(n int, seed int) int {", "func RunProbe(n int, seed int, bias int) int {")
            .replace("p := probeImpl{}", "p := probeImpl{bias: bias}"),
          "cmd/app/main.go":
            'package main\n\nimport (\n\t"fmt"\n\t"example.com/geneff/pkg/eff"\n)\n\nfunc main() {\n\tfmt.Println(eff.RunProbe(500, 17, 13))\n}\n',
        },
        expected: evalProbe(500, 17, 3, 13, 1),
      },
      "dep-edit": {
        flick: { "dep/src/Dep.fl": depFl.replace("let scale x = x + 1", "let scale x = x + 2") },
        go: { "dep/dep.go": depGo.replace("return x + 1", "return x + 2") },
        expected: evalProbe(500, 17, 3, 7, 2),
      },
    },
  };
}

export function buildScale100k({ baseManifest, libManifest, flickMain, goMod }, targetLines = 100_000) {
  const fnsPerMod = 120;
  const linesPerMod = fnsPerMod * 4 + 12;
  const modCount = Math.max(2, Math.ceil(targetLines / linesPerMod));

  const flickFiles = {
    "flick.toml": baseManifest('dep = { path = "dep" }\n'),
    "dep/flick.toml": libManifest("dep"),
    "dep/src/Dep.fl": "module Dep exposing (bias)\n\nbias : Int\nlet bias = 3\n",
  };
  const goFiles = {
    "go.mod": goMod("example.com/scale100k", true),
    "dep/go.mod": "module example.com/pairdep\n\ngo 1.22\n",
    "dep/dep.go": "package dep\n\nfunc Bias() int {\n\treturn 3\n}\n",
  };

  const flImports = [];
  const flTerms = [];
  const goImports = ['\t"fmt"'];
  const goTerms = [];
  let expectedSum = 0;

  for (let m = 0; m < modCount; m++) {
    const flMod = `Mod${m}`;
    const goPkg = `mod${m}`;
    const flLines = [`module Bench.${flMod} exposing (entry)`, "", "import Dep", ""];
    const goLines = [`package ${goPkg}`, "", 'import "example.com/pairdep"', ""];

    let modDelta = 3 + (m % 7);
    flLines.push("f0 : Int -> Int", "let f0 x =", "  let t = x + Dep.bias", `  t + ${m % 7}`);
    goLines.push("func f0(x int) int {", "\tt := x + dep.Bias()", `\treturn t + ${m % 7}`, "}");

    for (let k = 1; k < fnsPerMod; k++) {
      const inc = (k + m) % 5;
      modDelta += inc;
      flLines.push(`f${k} : Int -> Int`, `let f${k} x =`, `  let p = f${k - 1} x`, `  p + ${inc}`);
      goLines.push(`func f${k}(x int) int {`, `\tp := f${k - 1}(x)`, `\treturn p + ${inc}`, "}");
    }

    flLines.push("", "entry : Int -> Int", `let entry x = f${fnsPerMod - 1} x`, "");
    goLines.push("", "func Entry(x int) int {", `\treturn f${fnsPerMod - 1}(x)`, "}", "");

    flickFiles[`src/Bench/${flMod}.fl`] = flLines.join("\n");
    goFiles[`pkg/${goPkg}/${goPkg}.go`] = goLines.join("\n");

    flImports.push(`import Bench.${flMod}`);
    flTerms.push(`Bench.${flMod}.entry 1`);
    goImports.push(`\t"example.com/scale100k/pkg/${goPkg}"`);
    goTerms.push(`${goPkg}.Entry(1)`);
    expectedSum += 1 + modDelta;
  }

  flickFiles["src/Bench/Main.fl"] = flickMain(flImports.join("\n"), flTerms.join(" + "));
  goFiles["cmd/app/main.go"] =
    `package main\n\nimport (\n${goImports.join("\n")}\n)\n\nfunc main() {\n\tfmt.Println(${goTerms.join(" + ")})\n}\n`;

  const m0Fl = flickFiles["src/Bench/Mod0.fl"];
  const m0Go = goFiles["pkg/mod0/mod0.go"];
  return {
    name: "scale-100k",
    description: `Generated multi-module project near ${targetLines} Flick lines (${modCount} modules) with logical Go twin`,
    expectedBase: String(expectedSum),
    flick: { base: flickFiles, entry: "src/Bench/Main.fl", outBinary: "dist/app" },
    go: { base: goFiles, pkg: "./cmd/app", outBinary: "dist/app" },
    edits: {
      comment: {
        flick: { "src/Bench/Mod0.fl": m0Fl + "// scale comment edit\n" },
        go: { "pkg/mod0/mod0.go": m0Go + "// scale comment edit\n" },
        expected: String(expectedSum),
      },
      body: {
        flick: { "src/Bench/Mod0.fl": m0Fl.replace("let entry x = f", "let entry x = 9 + f") },
        go: { "pkg/mod0/mod0.go": m0Go.replace("return f", "return 9 + f") },
        expected: String(expectedSum + 9),
      },
      "signature-effect": {
        flick: {
          "src/Bench/Mod0.fl": m0Fl
            .replace("entry : Int -> Int", "entry : Int -> Int -> Int")
            .replace(`let entry x = f${fnsPerMod - 1} x`, `let entry x y = f${fnsPerMod - 1} x + y`),
          "src/Bench/Main.fl": flickFiles["src/Bench/Main.fl"].replace("Bench.Mod0.entry 1", "Bench.Mod0.entry 1 4"),
        },
        go: {
          "pkg/mod0/mod0.go": m0Go
            .replace("func Entry(x int) int {", "func Entry(x int, y int) int {")
            .replace(`return f${fnsPerMod - 1}(x)`, `return f${fnsPerMod - 1}(x) + y`),
          "cmd/app/main.go": goFiles["cmd/app/main.go"].replace("mod0.Entry(1)", "mod0.Entry(1, 4)"),
        },
        expected: String(expectedSum + 4),
      },
      "dep-edit": {
        flick: { "dep/src/Dep.fl": "module Dep exposing (bias)\n\nbias : Int\nlet bias = 4\n" },
        go: { "dep/dep.go": "package dep\n\nfunc Bias() int {\n\treturn 4\n}\n" },
        expected: String(expectedSum + modCount),
      },
    },
  };
}
