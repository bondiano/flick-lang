// Export or load OpenAPI 3.1 contracts with immutable SHA-256 artifact
// identities and strict FLICK-D008 / unrepresentable-schema unknown reporting.
import { createHash, randomBytes } from "node:crypto";
import { spawnSync } from "node:child_process";
import {
  existsSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { dirname, join, relative, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const TOOL_DIR = dirname(fileURLToPath(import.meta.url));
export const REPO_ROOT = resolve(TOOL_DIR, "../..");

const HTTP_METHODS = new Set(["get", "put", "post", "delete", "options", "head", "patch", "trace"]);

const SCHEMA_CONSTRAINT_KEYS = [
  "type",
  "$ref",
  "const",
  "enum",
  "oneOf",
  "anyOf",
  "allOf",
  "not",
  "properties",
  "items",
  "prefixItems",
  "additionalProperties",
  "patternProperties",
  "required",
  "minimum",
  "maximum",
  "exclusiveMinimum",
  "exclusiveMaximum",
  "minLength",
  "maxLength",
  "pattern",
  "format",
  "minItems",
  "maxItems",
  "minProperties",
  "maxProperties",
];

/** Compute hex SHA-256 of bytes or UTF-8 string. */
export function sha256(data) {
  return createHash("sha256").update(data).digest("hex");
}

/** Resolve the `flick` compiler binary path. */
export function resolveFlickBin(explicitBin) {
  if (explicitBin) return resolve(explicitBin);
  if (process.env.FLICK_BIN) return resolve(process.env.FLICK_BIN);
  for (const candidate of [
    join(REPO_ROOT, "target/e2e/flick"),
    join(REPO_ROOT, "target/debug/flick"),
    join(REPO_ROOT, "target/release/flick"),
  ]) {
    if (existsSync(candidate)) return candidate;
  }
  return "flick";
}

/** Read the Git HEAD commit SHA for a directory, or null outside git. */
export function readGitRevision(targetPath) {
  const dir = statSync(targetPath).isDirectory() ? targetPath : dirname(targetPath);
  const res = spawnSync("git", ["rev-parse", "HEAD"], { cwd: dir, encoding: "utf8" });
  if (res.status !== 0) return null;
  const sha = res.stdout.trim();
  return sha.length > 0 ? sha : null;
}

/** Parse local `{ path = "..." }` dependencies from a `flick.toml` file. */
function localPathDependencies(projectDir, tomlText) {
  const deps = [];
  let inDeps = false;
  for (const rawLine of tomlText.split(/\r?\n/)) {
    const line = rawLine.replace(/#.*$/, "").trim();
    if (!line) continue;
    if (line.startsWith("[")) {
      inDeps = line === "[dependencies]";
      continue;
    }
    if (!inDeps) continue;
    const match = /\bpath\s*=\s*"([^"]+)"/.exec(line);
    if (match?.[1]) {
      deps.push(resolve(projectDir, match[1]));
    }
  }
  return deps;
}

/** Recursively collect sorted `.fl` source files under `dir`. */
function collectFlFiles(dir, out = []) {
  if (!existsSync(dir)) return out;
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.name.startsWith(".") || entry.name === "node_modules" || entry.name === "dist" || entry.name === "target") {
      continue;
    }
    const full = join(dir, entry.name);
    if (entry.isDirectory()) collectFlFiles(full, out);
    else if (entry.isFile() && entry.name.endsWith(".fl")) out.push(full);
  }
  return out;
}

/**
 * Compute a deterministic SHA-256 digest over a Flick project's `flick.toml`,
 * its `src/` `.fl` sources, and any transitive local path dependencies.
 */
export function computeProjectSourceDigest(projectDir) {
  const visited = new Set();
  const records = [];

  const visit = (dir, prefix) => {
    const real = realpathSync(dir);
    if (visited.has(real)) return;
    visited.add(real);

    const tomlPath = join(real, "flick.toml");
    if (existsSync(tomlPath)) {
      const tomlBytes = readFileSync(tomlPath);
      records.push([`${prefix}flick.toml`, sha256(tomlBytes)]);
      const tomlText = tomlBytes.toString("utf8");
      const depDirs = localPathDependencies(real, tomlText).sort();
      for (const depDir of depDirs) {
        if (existsSync(depDir)) {
          const depLabel = relative(real, depDir).replaceAll("\\", "/");
          visit(depDir, `${prefix}dep(${depLabel})/`);
        }
      }
    }

    const srcDir = join(real, "src");
    const files = collectFlFiles(srcDir).sort();
    for (const file of files) {
      const rel = relative(real, file).replaceAll("\\", "/");
      records.push([`${prefix}${rel}`, sha256(readFileSync(file))]);
    }
  };

  visit(resolve(projectDir), "");
  records.sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0));
  const payload = records.map(([name, digest]) => `${name}\0${digest}\n`).join("");
  return sha256(payload);
}

/** Strip ANSI escape sequences from compiler diagnostics. */
function stripAnsi(text) {
  return text.replace(/\x1B\[[0-9;]*m/g, "");
}

/**
 * Parse a `FLICK-D008` / `Codec.ExportError` refusal from `flick schema export`
 * stderr. Returns null if stderr is not a strict export refusal.
 */
export function parseExportRefusal(stderrText, api) {
  const clean = stripAnsi(stderrText ?? "");
  const isRefusal =
    clean.includes("FLICK-D008") ||
    clean.includes("Codec.ExportError") ||
    clean.includes("has no strict OpenAPI document") ||
    clean.includes("has no strict JSON Schema");
  if (!isRefusal) return null;

  const spanMatch = /-->\s+([^\s]+:\d+:\d+)/.exec(clean);
  const sourceSpan = spanMatch?.[1] ?? null;

  const detailMatch =
    /has no strict (?:OpenAPI document|JSON Schema):\s*([^\n]+?)\s*->\s*(?:JSON Schema|OpenAPI):\s*([^\n]+)/.exec(clean) ??
    /([^\s:\n]+)\s*->\s*(?:JSON Schema|OpenAPI):\s*([^\n]+)/.exec(clean);

  let exportPath = detailMatch?.[1]?.trim() ?? null;
  let reason = detailMatch?.[2]?.trim() ?? null;

  if (!reason) {
    const lineMatch = /error\[FLICK-D008\]:\s*([^\n]+)/.exec(clean);
    reason = lineMatch?.[1]?.trim() ?? clean.trim();
  }

  let operationId = null;
  let part = null;
  let field = null;
  if (exportPath) {
    const parts = exportPath.split(".");
    if (parts.length >= 3) {
      operationId = `${parts[0]}.${parts[1]}`;
      part = parts[2];
      field = parts.length > 3 ? parts.slice(3).join(".") : null;
    }
  }

  return {
    verdict: "unknown",
    kind: "export_refusal",
    code: clean.includes("FLICK-D008") ? "FLICK-D008" : "Codec.ExportError",
    api: api ?? null,
    path: exportPath,
    operationId,
    part,
    field,
    reason,
    sourceSpan,
  };
}

/** Decode JSON Pointer segment escapes (`~1` -> `/`, `~0` -> `~`). */
function decodePointerSegment(seg) {
  return seg.replaceAll("~1", "/").replaceAll("~0", "~");
}

/** Resolve an internal `#/...` `$ref` against `doc`, or return undefined. */
export function resolveJsonRef(doc, ref) {
  if (typeof ref !== "string" || !ref.startsWith("#/")) return undefined;
  const segments = ref.slice(2).split("/").map(decodePointerSegment);
  let cur = doc;
  for (const seg of segments) {
    if (cur === null || typeof cur !== "object" || !(seg in cur)) return undefined;
    cur = cur[seg];
  }
  return cur;
}

/** True when a JSON Schema node is a bare `{}` or `true` accepting anything. */
export function isBareUnconstrainedSchema(schema) {
  if (schema === true) return true;
  if (schema === null || typeof schema !== "object" || Array.isArray(schema)) return false;
  for (const key of SCHEMA_CONSTRAINT_KEYS) {
    if (key in schema) return false;
  }
  return true;
}

/**
 * Walk every operation schema in an OpenAPI 3.1 document and report any bare
 * `{}` or `true` schemas that cannot be statically checked for compatibility.
 */
export function findUnrepresentableSchemas(spec, { side = null } = {}) {
  const unknowns = [];

  const scanSchema = (schema, ctx, seenRefs) => {
    if (schema === undefined || schema === null) return;
    if (isBareUnconstrainedSchema(schema)) {
      unknowns.push({
        verdict: "unknown",
        kind: "unrepresentable_schema",
        side,
        method: ctx.method,
        route: ctx.route,
        status: ctx.status,
        operationId: ctx.operationId,
        part: ctx.part,
        path: ctx.path,
        reason:
          schema === true
            ? "boolean `true` schema accepts arbitrary JSON and cannot be statically proved compatible"
            : "bare `{}` schema accepts arbitrary JSON and cannot be statically proved compatible",
        sourceSpan: null,
      });
      return;
    }
    if (typeof schema !== "object" || Array.isArray(schema)) return;
    if (typeof schema.$ref === "string") {
      if (seenRefs.has(schema.$ref)) return;
      const target = resolveJsonRef(spec, schema.$ref);
      if (target !== undefined) {
        const nextSeen = new Set(seenRefs);
        nextSeen.add(schema.$ref);
        scanSchema(target, ctx, nextSeen);
      }
      return;
    }
    if (schema.properties && typeof schema.properties === "object") {
      for (const [propName, propSchema] of Object.entries(schema.properties)) {
        scanSchema(propSchema, { ...ctx, path: ctx.path ? `${ctx.path}.${propName}` : propName }, seenRefs);
      }
    }
    if (schema.items !== undefined && typeof schema.items !== "boolean") {
      scanSchema(schema.items, { ...ctx, path: `${ctx.path}[]` }, seenRefs);
    }
    if (Array.isArray(schema.prefixItems)) {
      for (let i = 0; i < schema.prefixItems.length; i++) {
        scanSchema(schema.prefixItems[i], { ...ctx, path: `${ctx.path}[${i}]` }, seenRefs);
      }
    }
    if (schema.additionalProperties !== undefined && typeof schema.additionalProperties !== "boolean") {
      scanSchema(schema.additionalProperties, { ...ctx, path: `${ctx.path}.*` }, seenRefs);
    }
    for (const kw of ["anyOf", "oneOf", "allOf"]) {
      if (Array.isArray(schema[kw])) {
        for (let i = 0; i < schema[kw].length; i++) {
          scanSchema(schema[kw][i], { ...ctx, path: `${ctx.path}.${kw}[${i}]` }, seenRefs);
        }
      }
    }
  };

  for (const [route, pathItem] of Object.entries(spec?.paths ?? {})) {
    if (!pathItem || typeof pathItem !== "object") continue;
    for (const [methodLower, operation] of Object.entries(pathItem)) {
      if (!HTTP_METHODS.has(methodLower) || !operation || typeof operation !== "object") continue;
      const method = methodLower.toUpperCase();
      const operationId = operation.operationId ?? `${method} ${route}`;

      for (const param of operation.parameters ?? []) {
        if (param?.schema !== undefined) {
          scanSchema(
            param.schema,
            {
              method,
              route,
              status: null,
              operationId,
              part: `param.${param.in ?? "unknown"}`,
              path: `${operationId}.param.${param.name}`,
            },
            new Set(),
          );
        }
      }

      for (const [mediaType, mediaObj] of Object.entries(operation.requestBody?.content ?? {})) {
        if (mediaObj?.schema !== undefined) {
          scanSchema(
            mediaObj.schema,
            {
              method,
              route,
              status: null,
              operationId,
              part: `requestBody(${mediaType})`,
              path: `${operationId}.payload`,
            },
            new Set(),
          );
        }
      }

      for (const [statusKey, responseObj] of Object.entries(operation.responses ?? {})) {
        const status = /^\d+$/.test(statusKey) ? Number(statusKey) : null;
        for (const [mediaType, mediaObj] of Object.entries(responseObj?.content ?? {})) {
          if (mediaObj?.schema !== undefined) {
            scanSchema(
              mediaObj.schema,
              {
                method,
                route,
                status,
                operationId,
                part: `response.${statusKey}(${mediaType})`,
                path: `${operationId}.response.${statusKey}`,
              },
              new Set(),
            );
          }
        }
      }
    }
  }

  return unknowns;
}

/**
 * Export an OpenAPI 3.1 document from a Flick project directory via
 * `flick schema export`, or load a pre-exported OpenAPI JSON file.
 *
 * Returns:
 * - `{ ok: true, verdict: "ok" | "unknown", artifact, spec, specPath, unknowns }`
 * - `{ ok: false, verdict: "unknown", artifact, spec: null, specPath: null, unknowns }`
 */
export function loadOrExportContract({
  input,
  api = null,
  outFile = null,
  side = null,
  flickBin = null,
  stdPath = process.env.FLICK_STD_PATH ?? join(REPO_ROOT, "packages/std"),
}) {
  const resolvedInput = resolve(input);
  if (!existsSync(resolvedInput)) {
    throw new Error(`Contract input does not exist: ${resolvedInput}`);
  }
  const st = statSync(resolvedInput);
  const gitRevision = readGitRevision(resolvedInput);

  if (st.isFile()) {
    const rawBytes = readFileSync(resolvedInput);
    const digest = sha256(rawBytes);
    const spec = JSON.parse(rawBytes.toString("utf8"));
    let finalSpecPath = resolvedInput;
    if (outFile) {
      finalSpecPath = resolve(outFile);
      mkdirSync(dirname(finalSpecPath), { recursive: true });
      writeFileSync(finalSpecPath, rawBytes);
    }
    const artifact = {
      kind: "openapi-file",
      path: resolvedInput,
      api,
      gitRevision,
      sourceDigest: digest,
      artifactDigest: digest,
    };
    const unknowns = findUnrepresentableSchemas(spec, { side });
    return {
      ok: true,
      verdict: unknowns.length > 0 ? "unknown" : "ok",
      artifact,
      spec,
      specPath: finalSpecPath,
      unknowns,
    };
  }

  if (!st.isDirectory()) {
    throw new Error(`Contract input must be a Flick project directory or OpenAPI JSON file: ${resolvedInput}`);
  }
  if (!api) {
    throw new Error(`--api <Module.api> is required when exporting from Flick project directory: ${resolvedInput}`);
  }

  const sourceDigest = computeProjectSourceDigest(resolvedInput);
  const compiler = resolveFlickBin(flickBin);
  const token = randomBytes(6).toString("hex");
  const relOut = `.flick/http-compat-export-${process.pid}-${token}.json`;
  const tmpInsideProject = join(resolvedInput, relOut);

  let res;
  let exportedBytes = null;
  try {
    mkdirSync(dirname(tmpInsideProject), { recursive: true });
    res = spawnSync(compiler, ["schema", "export", api, "--target", "openapi-3.1", "--out", relOut], {
      cwd: resolvedInput,
      env: {
        ...process.env,
        FLICK_STD_PATH: stdPath,
        NO_COLOR: "1",
      },
      encoding: "utf8",
      maxBuffer: 16 << 20,
    });
    if (res.error) {
      throw new Error(`Failed to invoke flick (${compiler}): ${res.error.message}`);
    }
    if (res.status === 0) {
      exportedBytes = readFileSync(tmpInsideProject);
    }
  } finally {
    rmSync(tmpInsideProject, { force: true });
  }

  if (res.status !== 0) {
    const refusal = parseExportRefusal(res.stderr, api);
    if (refusal) {
      const artifact = {
        kind: "flick-project",
        path: resolvedInput,
        api,
        gitRevision,
        sourceDigest,
        artifactDigest: null,
      };
      return {
        ok: false,
        verdict: "unknown",
        artifact,
        spec: null,
        specPath: null,
        unknowns: [{ ...refusal, side }],
      };
    }
    throw new Error(
      `flick schema export failed (exit ${res.status}) for ${api} in ${resolvedInput}:\n${res.stderr || res.stdout}`,
    );
  }

  const artifactDigest = sha256(exportedBytes);
  const spec = JSON.parse(exportedBytes.toString("utf8"));
  let specPath = null;
  if (outFile) {
    specPath = resolve(outFile);
    mkdirSync(dirname(specPath), { recursive: true });
    writeFileSync(specPath, exportedBytes);
  }
  const artifact = {
    kind: "flick-project",
    path: resolvedInput,
    api,
    gitRevision,
    sourceDigest,
    artifactDigest,
  };
  const unknowns = findUnrepresentableSchemas(spec, { side });
  return {
    ok: true,
    verdict: unknowns.length > 0 ? "unknown" : "ok",
    artifact,
    spec,
    specPath,
    unknowns,
  };
}
