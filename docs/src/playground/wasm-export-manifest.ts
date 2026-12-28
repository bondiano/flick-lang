// Pinned browser LLVM/LLD tool asset types, magic checks, SHA-256 hashing,
// and manifest validation (#2538, #2536).

export type WasmToolId =
  | "native-backend"
  | "llvm-wasm-driver"
  | "llvm-opt"
  | "llvm-llc"
  | "wasm-ld"
  | "rt-managed"
  | "rt-cps"
  | "rt-cabi";

export type PinnedToolKind = "wasm" | "static-archive";

export interface PinnedToolAsset {
  readonly toolId: WasmToolId;
  readonly abiVersion: string;
  readonly url: string;
  readonly sha256: string;
  readonly maxBytes: number;
  /** Defaults to `"static-archive"` for `rt-*` assets and `"wasm"` otherwise. */
  readonly kind?: PinnedToolKind;
  /** Optional SPDX license identifier recorded in the pinned manifest. */
  readonly license?: string;
}

export interface BrowserLlvmManifestAsset {
  readonly toolId: WasmToolId;
  readonly abiVersion: string;
  readonly path: string;
  readonly sha256: string;
  readonly rawBytes: number;
  readonly gzipBytes?: number;
  readonly brotliBytes?: number;
  readonly maxBytes?: number;
  readonly kind?: PinnedToolKind;
  readonly license?: string;
}

export interface BrowserLlvmManifest {
  readonly schemaVersion: 1;
  readonly distribution: string;
  readonly llvmVersion: string;
  readonly target: "wasm32-unknown-unknown";
  readonly assets: ReadonlyArray<BrowserLlvmManifestAsset>;
}

const WASM_MAGIC = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
const AR_MAGIC = new Uint8Array([0x21, 0x3c, 0x61, 0x72, 0x63, 0x68, 0x3e, 0x0a]); // "!<arch>\n"
const SHA256_RE = /^[0-9a-f]{64}$/;
const KNOWN_TOOL_IDS: ReadonlySet<string> = new Set<WasmToolId>([
  "native-backend",
  "llvm-wasm-driver",
  "llvm-opt",
  "llvm-llc",
  "wasm-ld",
  "rt-managed",
  "rt-cps",
  "rt-cabi",
]);

export const sha256Hex = async (bytes: Uint8Array): Promise<string> => {
  const copy = new Uint8Array(bytes.byteLength);
  copy.set(bytes);
  const digest = await crypto.subtle.digest("SHA-256", copy.buffer);
  return Array.from(new Uint8Array(digest), (b) => b.toString(16).padStart(2, "0")).join("");
};

export const assetKindOf = (asset: Pick<PinnedToolAsset, "toolId" | "kind">): PinnedToolKind =>
  asset.kind ?? (asset.toolId.startsWith("rt-") ? "static-archive" : "wasm");

export const cacheKeyOf = (asset: PinnedToolAsset): string =>
  `${asset.toolId}@${asset.abiVersion}#${asset.sha256}`;

export const hasWasmMagic = (bytes: Uint8Array): boolean =>
  bytes.byteLength >= WASM_MAGIC.length &&
  WASM_MAGIC.every((b, idx) => bytes[idx] === b);

export const hasArMagic = (bytes: Uint8Array): boolean =>
  bytes.byteLength >= AR_MAGIC.length &&
  AR_MAGIC.every((b, idx) => bytes[idx] === b);

const resolveAssetUrl = (assetPath: string, baseUrl?: string): string => {
  if (!assetPath || assetPath.trim() !== assetPath) {
    throw new Error("Browser LLVM manifest asset has empty or padded path");
  }
  if (/^(?:javascript|data|vbscript):/i.test(assetPath)) {
    throw new Error(`Browser LLVM manifest refuses unsafe URL scheme in \`${assetPath}\``);
  }
  if (/^https?:\/\//i.test(assetPath)) {
    return assetPath;
  }
  if (baseUrl !== undefined) {
    const resolved = new URL(assetPath, baseUrl);
    if (!["http:", "https:", "file:"].includes(resolved.protocol)) {
      throw new Error(`Browser LLVM manifest refuses protocol \`${resolved.protocol}\``);
    }
    return resolved.toString();
  }
  return assetPath;
};

/** Validates a pinned browser LLVM/LLD manifest JSON document and resolves asset URLs. */
export const parseBrowserLlvmManifest = (
  raw: unknown,
  baseUrl?: string,
): ReadonlyArray<PinnedToolAsset> => {
  if (typeof raw !== "object" || raw === null) {
    throw new Error("Browser LLVM manifest must be a JSON object");
  }
  const doc = raw as Record<string, unknown>;
  if (doc.schemaVersion !== 1) {
    throw new Error(`Unsupported browser LLVM manifest schemaVersion: ${String(doc.schemaVersion)}`);
  }
  if (doc.target !== "wasm32-unknown-unknown") {
    throw new Error(`Unsupported browser LLVM manifest target: ${String(doc.target)}`);
  }
  if (!Array.isArray(doc.assets) || doc.assets.length === 0) {
    throw new Error("Browser LLVM manifest must declare a non-empty `assets` array");
  }
  const seen = new Set<string>();
  const resolved: Array<PinnedToolAsset> = [];
  for (const entry of doc.assets) {
    if (typeof entry !== "object" || entry === null) {
      throw new Error("Browser LLVM manifest asset entry must be an object");
    }
    const item = entry as Record<string, unknown>;
    if (typeof item.toolId !== "string" || !KNOWN_TOOL_IDS.has(item.toolId)) {
      throw new Error(`Unknown browser LLVM manifest toolId: ${String(item.toolId)}`);
    }
    const toolId = item.toolId as WasmToolId;
    if (seen.has(toolId)) {
      throw new Error(`Duplicate browser LLVM manifest toolId: ${toolId}`);
    }
    seen.add(toolId);

    if (typeof item.abiVersion !== "string" || item.abiVersion.length === 0) {
      throw new Error(`Browser LLVM manifest asset \`${toolId}\` is missing abiVersion`);
    }
    if (typeof item.path !== "string" || item.path.length === 0) {
      throw new Error(`Browser LLVM manifest asset \`${toolId}\` is missing path`);
    }
    if (typeof item.sha256 !== "string" || !SHA256_RE.test(item.sha256)) {
      throw new Error(`Browser LLVM manifest asset \`${toolId}\` has invalid sha256 digest`);
    }
    const rawBytes = typeof item.rawBytes === "number" ? item.rawBytes : 0;
    const maxBytes = typeof item.maxBytes === "number" ? item.maxBytes : rawBytes;
    if (!Number.isInteger(maxBytes) || maxBytes <= 0) {
      throw new Error(`Browser LLVM manifest asset \`${toolId}\` must specify positive integer maxBytes`);
    }
    const kind =
      item.kind === undefined
        ? undefined
        : item.kind === "wasm" || item.kind === "static-archive"
          ? item.kind
          : (() => {
              throw new Error(`Browser LLVM manifest asset \`${toolId}\` has invalid kind: ${String(item.kind)}`);
            })();
    const license = typeof item.license === "string" ? item.license : undefined;

    resolved.push({
      toolId,
      abiVersion: item.abiVersion,
      url: resolveAssetUrl(item.path, baseUrl),
      sha256: item.sha256,
      maxBytes,
      ...(kind !== undefined ? { kind } : {}),
      ...(license !== undefined ? { license } : {}),
    });
  }
  return resolved;
};
