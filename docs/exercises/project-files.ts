/** Build/CI-only: the manifest that makes a step's files a project of its own. */
import { readFileSync } from "node:fs";
import path from "node:path";
import { parse } from "smol-toml";

// `docs/` is the working directory of its tests and of the site's build, whose chunks are elsewhere.
const std = parse(readFileSync(path.join(process.cwd(), "../packages/std/flick.toml"), "utf8")).package;
if (typeof std !== "object" || !("version" in std) || typeof std.version !== "string") throw new Error("packages/std/flick.toml names no version");

export const manifest = `schema-version = 1

[project]
kind = "app"
entry = "Main"

[dependencies]
std = "${std.version}"
`;
