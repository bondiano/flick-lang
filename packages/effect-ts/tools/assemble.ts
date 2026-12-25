// The adapter and its providers form one TS module graph. Keep one instance
// of owner, service and schema state and the same public dist subpaths.
import { execFileSync } from "node:child_process";
import { cpSync, globSync, rmSync } from "node:fs";
import { dirname } from "node:path";

export function assemble(roots: readonly string[], output: string): void {
  rmSync(output, { recursive: true, force: true });
  for (const root of roots) {
    cpSync(root, output, { recursive: true, force: false, errorOnExist: true });
  }
}

if (import.meta.main) {
  process.chdir(dirname(import.meta.dirname));
  const providers = ["void-http", "void-rpc", "void-browser"];
  const roots = providers.map((name) => `../${name}/effect-ts`);
  assemble(["src", ...roots], ".assembled");
  if (process.argv.includes("--lint")) {
    // Oxlint skips gitignored directories. Pass each assembled source
    // explicitly so the type-aware rules also cover provider code.
    execFileSync(process.execPath, [
      "node_modules/oxlint/bin/oxlint", "--type-aware", "--deny-warnings",
      ...globSync(".assembled/**/*.ts"), "test", "fixtures", "tools",
    ], { stdio: "inherit" });
  }
}
