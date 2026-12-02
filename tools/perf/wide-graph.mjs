// A wide import graph: `width` leaf modules and one `Bench.Main` that imports
// them all. The language-server sessions of module-cache-edits.mjs and the
// build probe of build-scaling.mjs measure the same project.
import { mkdirSync, writeFileSync } from "node:fs";
import path from "node:path";

/** Writes the library project into `project`; returns `Bench.Main`'s path and text. */
export const writeWideGraph = (project, width) => {
  const src = path.join(project, "src", "Bench");
  mkdirSync(src, { recursive: true });
  writeFileSync(path.join(project, "flick.toml"), 'schema-version = 1\n[project]\nkind = "lib"\nsource-dir = "src"\n');
  const imports = [];
  for (let i = 0; i < width; i++) {
    const name = `Leaf${String(i).padStart(4, "0")}`;
    imports.push(`import Bench.${name}`);
    writeFileSync(path.join(src, `${name}.fl`), `module Bench.${name} exposing (value)\nvalue : Int\nlet value = ${i}\n`);
  }
  const text = `module Bench.Main exposing (answer)\n${imports.join("\n")}\nanswer : Int\nlet answer = 1\n`;
  const file = path.join(src, "Main.fl");
  writeFileSync(file, text);
  return { file, text };
};
