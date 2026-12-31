// One project of `count` copies of the modules of examples/mtl under names of
// their own, joined by one entry: projects that differ in size and nothing else.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const example = fileURLToPath(new URL("../../../examples/mtl/src/", import.meta.url));

/** The edits measured on every size: of a module of the first copy, or of `std`. */
export const edits = {
  // a value of a record in one function; the module's interface stays
  body: { file: "App0/Plan.fl", apply: (text, n) => replaced(text, "overhead = 0", `overhead = ${n}`) },
  // a new export no module reads, in the module the others of its copy import
  export: { file: "Mtl0/Classes.fl", apply: exported },
  // the same in a module of `std` most others import
  std: { std: true, file: "List.fl", apply: exported },
};

function exported(text, n) {
  return `${replaced(text, "exposing (", `exposing (\n  added${n},`)}\nadded${n} : Int\nlet added${n} = ${n}\n`;
}

function replaced(text, from, to) {
  if (!text.includes(from)) throw new Error(`the fixture no longer has \`${from}\``);
  return text.replace(from, to);
}

/** Writes the project into `project`; returns how many modules and lines it has. */
export function writeCopies(project, count, { profile, std }) {
  const modules = readdirSync(example, { recursive: true }).filter((f) => f.endsWith(".fl") && f !== path.join("App", "Main.fl"));
  const write = (file, text) => {
    const at = path.join(project, "src", file);
    mkdirSync(path.dirname(at), { recursive: true });
    writeFileSync(at, text);
    return text.split("\n").length - 1;
  };
  let lines = 0;
  for (let i = 0; i < count; i++) {
    for (const file of modules) {
      const text = readFileSync(path.join(example, file), "utf8").replace(/\b(App|Mtl)\.(?=[A-Z])/g, `$1${i}.`);
      lines += write(file.replace(/^(App|Mtl)/, `$1${i}`), text);
    }
  }
  const each = Array.from({ length: count }, (_, i) => i);
  lines += write(
    path.join("App", "Main.fl"),
    [
      "module App.Main exposing (main)",
      "",
      "import Host",
      "import Platform",
      ...each.map((i) => `import App${i}.Plan as Plan${i}`),
      "",
      "main : Unit ->{Host.Console} Unit",
      "let main () =",
      ...each.flatMap((i) => [
        `  let (_, state${i}) = Plan${i}.plan Plan${i}.default_config ["docs", "tests"]`,
        `  Platform.stdout_line "\\{state${i}.remaining}"`,
      ]),
      "",
    ].join("\n"),
  );
  writeFileSync(
    path.join(project, "flick.toml"),
    [
      "schema-version = 1",
      "[project]",
      'kind = "app"',
      'entry = "App.Main"',
      "[build]",
      `profile = "${profile}"`,
      "[tools]",
      '"flick/go" = ["go"]',
      "[dependencies]",
      `std = { path = ${JSON.stringify(std)} }`,
      "",
    ].join("\n"),
  );
  return { modules: count * modules.length + 1, lines };
}
