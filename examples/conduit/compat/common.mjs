// Shared paths, digest helpers, secret redaction, and matrix pair definitions
// for the Conduit browser/HTTP compatibility matrix (#1631).
import { createHash } from "node:crypto";
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import { dirname, join, relative, resolve } from "node:path";
import process from "node:process";
import { fileURLToPath } from "node:url";

export const COMPAT_DIR = dirname(fileURLToPath(import.meta.url));
export const CONDUIT_DIR = resolve(COMPAT_DIR, "..");
export const REPO_ROOT = resolve(CONDUIT_DIR, "../..");
export const DEFAULT_ARTIFACTS_DIR = join(CONDUIT_DIR, ".compat-artifacts");
export const HTTP_COMPAT_CLI = join(REPO_ROOT, "tools/http-compat/cli.mjs");
export const CLIENT_NODE_MODULES = join(CONDUIT_DIR, "client/node_modules");

export const SCENARIO_INPUTS = Object.freeze({
  seedTag: "compat-tag",
  browserArticleTag: "browser-tag",
  invalidLoginEmail: "nonexistent-compat@example.com",
  articleTitlePrefix: "Compat Matrix Article",
  userPrefix: "compat",
});

/**
 * The 4-pair breaking matrix plus compatible control exercised by #1631.
 * Every pair runs immutable prebuilt artifacts from `manifest.json`.
 */
export const MATRIX_PAIRS = Object.freeze([
  Object.freeze({
    id: "v1__v1",
    label: "(v1, v1)",
    client: "v1",
    server: "v1",
    kind: "same_version",
    expectTagsOk: true,
    expectedDirectionVerdict: "compatible",
  }),
  Object.freeze({
    id: "v2-breaking__v2-breaking",
    label: "(v2-breaking, v2-breaking)",
    client: "v2-breaking",
    server: "v2-breaking",
    kind: "same_version",
    expectTagsOk: true,
    expectedDirectionVerdict: "compatible",
  }),
  Object.freeze({
    id: "v1__v2-breaking",
    label: "(v1, v2-breaking)",
    client: "v1",
    server: "v2-breaking",
    kind: "mixed_breaking",
    expectTagsOk: false,
    expectedDirectionVerdict: "breaking",
  }),
  Object.freeze({
    id: "v2-breaking__v1",
    label: "(v2-breaking, v1)",
    client: "v2-breaking",
    server: "v1",
    kind: "mixed_breaking",
    expectTagsOk: false,
    expectedDirectionVerdict: "breaking",
  }),
  Object.freeze({
    id: "v1__v2-bridge",
    label: "(v1, v2-bridge)",
    client: "v1",
    server: "v2-bridge",
    kind: "compatible_control",
    expectTagsOk: true,
    expectedDirectionVerdict: "compatible",
  }),
]);

const SENSITIVE_KEY_RE = /^(authorization|token|password|password_hash|jwt_secret|secret|cookie|set-cookie|x-api-key)$/i;
const JWT_TOKEN_RE = /\beyJ[A-Za-z0-9_-]{8,}\.[A-Za-z0-9_-]{8,}\.[A-Za-z0-9_-]{8,}\b/g;
const AUTH_SCHEME_RE = /\b(Token|Bearer)\s+[A-Za-z0-9._~+/=-]{8,}/gi;

/** Compute hex SHA-256 of bytes or UTF-8 string. */
export function sha256(data) {
  return createHash("sha256").update(data).digest("hex");
}

/** Compute `{ sha256, bytes }` for an existing file. */
export function hashFile(filePath) {
  const bytes = readFileSync(filePath);
  return { sha256: sha256(bytes), bytes: bytes.length };
}

/** Recursively collect sorted POSIX-style relative file paths under `rootDir`. */
export function collectRelativeFiles(rootDir, { skipDirs = new Set() } = {}) {
  const results = [];
  const walk = (dir) => {
    for (const entry of readdirSync(dir, { withFileTypes: true })) {
      if (entry.isDirectory() && skipDirs.has(entry.name)) continue;
      const full = join(dir, entry.name);
      if (entry.isDirectory()) {
        walk(full);
      } else if (entry.isFile()) {
        results.push(relative(rootDir, full).replaceAll("\\", "/"));
      }
    }
  };
  if (existsSync(rootDir) && statSync(rootDir).isDirectory()) {
    walk(rootDir);
  }
  results.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  return results;
}

/** Resolve the `flick` compiler binary path. */
export function resolveFlickBin(explicitBin = null) {
  if (explicitBin) return resolve(explicitBin);
  if (process.env.FLICK_BIN) return resolve(process.env.FLICK_BIN);
  for (const candidate of [
    join(REPO_ROOT, "target/e2e/flick"),
    join(REPO_ROOT, "target/own/debug/flick"),
    join(REPO_ROOT, "target/debug/flick"),
    join(REPO_ROOT, "target/release/flick"),
  ]) {
    if (existsSync(candidate)) return candidate;
  }
  return "flick";
}

/** Resolve `FLICK_STD_PATH` defaulting to this repository's `packages/std`. */
export function resolveStdPath() {
  return process.env.FLICK_STD_PATH ? resolve(process.env.FLICK_STD_PATH) : join(REPO_ROOT, "packages/std");
}

/** Redact secrets, auth headers, and JWT-shaped strings inside a string value. */
export function redactString(text, secrets = []) {
  if (typeof text !== "string") return text;
  let out = text;
  for (const secret of secrets) {
    if (typeof secret === "string" && secret.length >= 4) {
      out = out.replaceAll(secret, "[REDACTED]");
    }
  }
  out = out.replace(AUTH_SCHEME_RE, "$1 [REDACTED]");
  out = out.replace(JWT_TOKEN_RE, "[REDACTED]");
  return out;
}

/** Recursively redact sensitive fields (`Authorization`, `token`, `password`, `JWT_SECRET`, JWTs). */
export function redactPayload(value, secrets = [], parentKey = null) {
  if (value === null || value === undefined) return value;
  if (typeof value === "string") return redactString(value, secrets);
  if (typeof value !== "object") return value;
  if (Array.isArray(value)) return value.map((item) => redactPayload(item, secrets, parentKey));
  const out = {};
  for (const [key, val] of Object.entries(value)) {
    // Validation error maps (`{"errors": {"password": ["can't be blank"]}}`) hold
    // public error strings rather than credentials; still scrub any embedded secrets.
    if (parentKey === "errors" && Array.isArray(val)) {
      out[key] = redactPayload(val, secrets, key);
    } else if (SENSITIVE_KEY_RE.test(key)) {
      out[key] = "[REDACTED]";
    } else {
      out[key] = redactPayload(val, secrets, key);
    }
  }
  return out;
}

/** Redact HTTP header maps before logging or persisting telemetry. */
export function redactHeaders(headers, secrets = []) {
  const out = {};
  for (const [key, val] of Object.entries(headers ?? {})) {
    if (SENSITIVE_KEY_RE.test(key)) {
      out[key.toLowerCase()] = "[REDACTED]";
    } else {
      out[key.toLowerCase()] = redactString(String(val), secrets);
    }
  }
  return out;
}

/** Fail closed if any registered secret or unredacted JWT appears in serialized output. */
export function assertNoSecretLeak(serializedText, secrets = []) {
  for (const secret of secrets) {
    if (typeof secret === "string" && secret.length >= 4 && serializedText.includes(secret)) {
      throw new Error("Redaction invariant failed: a runtime secret leaked into serialized telemetry/report");
    }
  }
  if (JWT_TOKEN_RE.test(serializedText)) {
    JWT_TOKEN_RE.lastIndex = 0;
    throw new Error("Redaction invariant failed: an unredacted JWT leaked into serialized telemetry/report");
  }
  JWT_TOKEN_RE.lastIndex = 0;
}
