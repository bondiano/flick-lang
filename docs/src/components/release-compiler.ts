// Build-time discovery of the latest tagged release browser compiler staged in
// `docs/public/compiler/release/manifest.json` by `just docs-wasm-release`.
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";

export interface ReleaseCompilerInfo {
  readonly tag: string;
  readonly version: string;
}

let cached: ReleaseCompilerInfo | null | undefined;

export const releaseCompiler = (): ReleaseCompilerInfo | null => {
  if (cached !== undefined) return cached;
  const manifestPath = path.join(process.cwd(), "public/compiler/release/manifest.json");
  if (!existsSync(manifestPath)) {
    cached = null;
    return null;
  }
  try {
    const data = JSON.parse(readFileSync(manifestPath, "utf8")) as { tag?: unknown; version?: unknown };
    if (typeof data.tag === "string" && data.tag.length > 0 && typeof data.version === "string" && data.version.length > 0) {
      cached = { tag: data.tag, version: data.version };
      return cached;
    }
  } catch {
    // Ignore malformed manifest; fall back to `main` only.
  }
  cached = null;
  return null;
};
