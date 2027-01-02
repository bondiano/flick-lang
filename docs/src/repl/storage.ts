// IndexedDB persistence for named browser REPL VM images (`:image save`,
// `:image load`, `:image list`) and last-session autosave (#1031).
// Every IndexedDB access is wrapped in error handling so blocked site data,
// private-mode restrictions, or quota errors degrade gracefully without
// breaking interactive evaluation.

import type { ReplBackend } from "./protocol.ts";

export const REPL_DB_NAME = "flick.repl.v1";
export const REPL_DB_VERSION = 1;
export const IMAGES_STORE = "images";
export const SESSION_STORE = "session";
export const AUTOSAVE_KEY = "last";

export interface CompilerBuildInfo {
  readonly compilerVersion: string;
  readonly compilerHash: string;
  readonly memoryIrHash: string;
}

export interface StoredReplImage {
  readonly name: string;
  readonly bytes: Uint8Array;
  readonly compilerVersion: string;
  readonly compilerHash: string;
  readonly memoryIrHash: string;
  readonly moduleCount: number;
  readonly byteLength: number;
  readonly savedAt: number;
}

export interface StoredAutosavePhrase {
  readonly id: number;
  readonly kind: "declaration" | "let_bang" | "expression" | "handle" | "provide";
  readonly source: string;
  readonly binders?: ReadonlyArray<string> | undefined;
}

export interface StoredAutosaveCell {
  readonly id: number;
  readonly input: string;
  readonly backend: ReplBackend;
  readonly tag: string;
  readonly formatted: string;
  readonly value_text: string;
  readonly display_type: string;
  readonly foldable: boolean;
  readonly fold_summary: string;
  readonly fold_full: string;
  readonly stdout: string;
  readonly stderr: string;
  readonly message: string;
}

export interface StoredAutosaveSession {
  readonly id: typeof AUTOSAVE_KEY;
  readonly backend: ReplBackend;
  readonly imageBytes: Uint8Array | null;
  readonly compilerVersion: string;
  readonly compilerHash: string;
  readonly memoryIrHash: string;
  readonly phrases: ReadonlyArray<StoredAutosavePhrase>;
  readonly cells: ReadonlyArray<StoredAutosaveCell>;
  readonly history: ReadonlyArray<string>;
  readonly savedAt: number;
  /** The official packages the phrases saw. */
  readonly packages: ReadonlyArray<string>;
  /** The source pane's text, empty when it holds nothing of its own, and its watches; both come back unsaved. */
  readonly source: string;
  readonly watches: ReadonlyArray<string>;
}

export type StorageResult<T> =
  | { readonly ok: true; readonly value: T }
  | { readonly ok: false; readonly unavailable: true; readonly error: string };

export interface ReplStorage {
  probe(): Promise<boolean>;
  saveImage(image: StoredReplImage): Promise<StorageResult<void>>;
  loadImage(name: string): Promise<StorageResult<StoredReplImage | null>>;
  listImages(): Promise<StorageResult<ReadonlyArray<StoredReplImage>>>;
  saveAutosave(session: StoredAutosaveSession): Promise<StorageResult<void>>;
  loadAutosave(): Promise<StorageResult<StoredAutosaveSession | null>>;
  clearAutosave(): Promise<StorageResult<void>>;
}

const bytesToHex = (bytes: Uint8Array): string => {
  let out = "";
  for (const byte of bytes) out += byte.toString(16).padStart(2, "0");
  return out;
};

/** Reads the 32-byte compiler and memory-IR hashes from a v3 `.fvm` (`FLKM`) header. */
export const readImageHeaderHashes = (
  bytes: Uint8Array,
): { readonly compilerHash: string; readonly memoryIrHash: string } | null => {
  if (bytes.byteLength < 80) return null;
  if (bytes[0] !== 0x46 || bytes[1] !== 0x4c || bytes[2] !== 0x4b || bytes[3] !== 0x4d) {
    return null;
  }
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  if (view.getUint32(4, true) !== 3) return null;
  return {
    compilerHash: bytesToHex(bytes.subarray(8, 40)),
    memoryIrHash: bytesToHex(bytes.subarray(40, 72)),
  };
};

export const formatBuildDescriptor = (version: string, hash: string): string => {
  const shortHash = hash.length >= 12 ? hash.slice(0, 12) : hash || "unknown";
  const ver = version.trim() || "unknown";
  return `${ver} (${shortHash})`;
};

export type ImageCompatibility =
  | { readonly compatible: true }
  | {
      readonly compatible: false;
      readonly savedBuild: string;
      readonly currentBuild: string;
    };

/**
 * Checks whether a stored `.fvm` image matches `current` compiler and memory-IR
 * hashes (inspecting both stored metadata and the binary `FLKM` header).
 */
export const checkImageCompatibility = (
  saved: {
    readonly compilerVersion: string;
    readonly compilerHash: string;
    readonly memoryIrHash: string;
    readonly bytes: Uint8Array;
  },
  current: CompilerBuildInfo,
): ImageCompatibility => {
  const header = readImageHeaderHashes(saved.bytes);
  const effectiveCompilerHash = header !== null && header.compilerHash !== saved.compilerHash
    ? header.compilerHash
    : saved.compilerHash;
  const effectiveMemoryIrHash = header !== null && header.memoryIrHash !== saved.memoryIrHash
    ? header.memoryIrHash
    : saved.memoryIrHash;

  if (
    header !== null &&
    effectiveCompilerHash === current.compilerHash &&
    effectiveMemoryIrHash === current.memoryIrHash &&
    saved.compilerVersion === current.compilerVersion
  ) {
    return { compatible: true };
  }
  if (
    header !== null &&
    effectiveCompilerHash === current.compilerHash &&
    effectiveMemoryIrHash === current.memoryIrHash
  ) {
    // Even if version string differs in synthetic tests, require exact version + hash agreement.
    return {
      compatible: false,
      savedBuild: formatBuildDescriptor(saved.compilerVersion, effectiveCompilerHash),
      currentBuild: formatBuildDescriptor(current.compilerVersion, current.compilerHash),
    };
  }
  return {
    compatible: false,
    savedBuild: formatBuildDescriptor(saved.compilerVersion, effectiveCompilerHash),
    currentBuild: formatBuildDescriptor(current.compilerVersion, current.compilerHash),
  };
};

export const formatImageMismatchMessage = (
  locale: "en" | "ru",
  imageName: string,
  savedBuild: string,
  currentBuild: string,
): string =>
  locale === "ru"
    ? `Нельзя загрузить образ «${imageName}»: он сохранён компилятором Flick ${savedBuild}, а загружен компилятор Flick ${currentBuild}. Сохранённый образ оставлен в хранилище.`
    : `Cannot load image "${imageName}": saved by Flick ${savedBuild}, loaded compiler is Flick ${currentBuild}. The saved image was kept in storage.`;

export const formatByteSize = (bytes: number): string => {
  if (bytes < 1024) return `${bytes} B`;
  const kib = bytes / 1024;
  if (kib < 1024) return `${kib.toFixed(1)} KiB`;
  return `${(kib / 1024).toFixed(2)} MiB`;
};

const toUint8Array = (raw: unknown): Uint8Array | null => {
  if (raw instanceof Uint8Array) return new Uint8Array(raw);
  if (raw instanceof ArrayBuffer) return new Uint8Array(raw);
  if (ArrayBuffer.isView(raw)) {
    return new Uint8Array(raw.buffer, raw.byteOffset, raw.byteLength);
  }
  return null;
};

const normalizeStoredImage = (raw: unknown): StoredReplImage | null => {
  if (typeof raw !== "object" || raw === null) return null;
  const rec = raw as Record<string, unknown>;
  if (typeof rec.name !== "string" || rec.name.length === 0) return null;
  const bytes = toUint8Array(rec.bytes);
  if (bytes === null) return null;
  return {
    name: rec.name,
    bytes,
    compilerVersion: typeof rec.compilerVersion === "string" ? rec.compilerVersion : "unknown",
    compilerHash: typeof rec.compilerHash === "string" ? rec.compilerHash : "",
    memoryIrHash: typeof rec.memoryIrHash === "string" ? rec.memoryIrHash : "",
    moduleCount: typeof rec.moduleCount === "number" ? rec.moduleCount : 0,
    byteLength: typeof rec.byteLength === "number" ? rec.byteLength : bytes.byteLength,
    savedAt: typeof rec.savedAt === "number" ? rec.savedAt : 0,
  };
};

const normalizeAutosave = (raw: unknown): StoredAutosaveSession | null => {
  if (typeof raw !== "object" || raw === null) return null;
  const rec = raw as Record<string, unknown>;
  const backend = rec.backend === "js" ? "js" : rec.backend === "vm" ? "vm" : null;
  if (backend === null) return null;
  const { packages, source, watches } = rec;
  if (!isStringList(packages) || typeof source !== "string" || !isStringList(watches)) return null;
  const imageBytes = rec.imageBytes === null || rec.imageBytes === undefined
    ? null
    : toUint8Array(rec.imageBytes);
  return {
    id: AUTOSAVE_KEY,
    backend,
    imageBytes,
    compilerVersion: typeof rec.compilerVersion === "string" ? rec.compilerVersion : "unknown",
    compilerHash: typeof rec.compilerHash === "string" ? rec.compilerHash : "",
    memoryIrHash: typeof rec.memoryIrHash === "string" ? rec.memoryIrHash : "",
    phrases: Array.isArray(rec.phrases) ? (rec.phrases as ReadonlyArray<StoredAutosavePhrase>) : [],
    cells: Array.isArray(rec.cells) ? (rec.cells as ReadonlyArray<StoredAutosaveCell>) : [],
    history: Array.isArray(rec.history)
      ? rec.history.filter((item): item is string => typeof item === "string")
      : [],
    savedAt: typeof rec.savedAt === "number" ? rec.savedAt : 0,
    packages,
    source,
    watches,
  };
};

const isStringList = (value: unknown): value is ReadonlyArray<string> =>
  Array.isArray(value) && value.every((item) => typeof item === "string");

const describeError = (err: unknown): string =>
  err instanceof Error ? err.message : String(err ?? "IndexedDB unavailable");

const defaultIdbFactory = (): IDBFactory | undefined => {
  try {
    return typeof indexedDB === "object" && indexedDB !== null ? indexedDB : undefined;
  } catch {
    // Blocked site data in strict browser privacy modes throws SecurityError on the getter.
    return undefined;
  }
};

/** Browser IndexedDB implementation of `ReplStorage` with full error containment. */
export const createIndexedDbReplStorage = (
  getFactory: () => IDBFactory | undefined = defaultIdbFactory,
): ReplStorage => {
  const openDatabase = (): Promise<IDBDatabase> =>
    new Promise((resolve, reject) => {
      let factory: IDBFactory | undefined;
      try {
        factory = getFactory();
      } catch (err) {
        reject(err);
        return;
      }
      if (factory === undefined || typeof factory.open !== "function") {
        reject(new Error("IndexedDB is unavailable in this browser context"));
        return;
      }
      let req: IDBOpenDBRequest;
      try {
        req = factory.open(REPL_DB_NAME, REPL_DB_VERSION);
      } catch (err) {
        reject(err);
        return;
      }
      req.onupgradeneeded = () => {
        const db = req.result;
        if (!db.objectStoreNames.contains(IMAGES_STORE)) {
          db.createObjectStore(IMAGES_STORE, { keyPath: "name" });
        }
        if (!db.objectStoreNames.contains(SESSION_STORE)) {
          db.createObjectStore(SESSION_STORE, { keyPath: "id" });
        }
      };
      req.onsuccess = () => resolve(req.result);
      req.onerror = () => reject(req.error ?? new Error("IndexedDB open failed"));
      req.onblocked = () => reject(new Error("IndexedDB open blocked"));
    });

  const withStore = async <T>(
    storeName: string,
    mode: IDBTransactionMode,
    op: (store: IDBObjectStore) => IDBRequest<T>,
  ): Promise<StorageResult<T>> => {
    let db: IDBDatabase | undefined;
    try {
      db = await openDatabase();
      const value = await new Promise<T>((resolve, reject) => {
        const tx = db!.transaction(storeName, mode);
        const store = tx.objectStore(storeName);
        const req = op(store);
        let reqResult!: T;
        req.onsuccess = () => {
          reqResult = req.result;
        };
        req.onerror = () => reject(req.error ?? new Error("IndexedDB request failed"));
        tx.oncomplete = () => resolve(reqResult);
        tx.onerror = () => reject(tx.error ?? new Error("IndexedDB transaction failed"));
        tx.onabort = () => reject(tx.error ?? new Error("IndexedDB transaction aborted"));
      });
      return { ok: true, value };
    } catch (err) {
      return { ok: false, unavailable: true, error: describeError(err) };
    } finally {
      try {
        db?.close();
      } catch {
        // Closing an already-aborted IndexedDB handle cannot fail meaningfully.
      }
    }
  };

  return {
    async probe(): Promise<boolean> {
      const res = await withStore(SESSION_STORE, "readonly", (s) => s.get(AUTOSAVE_KEY));
      return res.ok;
    },

    async saveImage(image: StoredReplImage): Promise<StorageResult<void>> {
      const copy: StoredReplImage = { ...image, bytes: new Uint8Array(image.bytes) };
      const res = await withStore(IMAGES_STORE, "readwrite", (s) => s.put(copy));
      return res.ok ? { ok: true, value: undefined } : res;
    },

    async loadImage(name: string): Promise<StorageResult<StoredReplImage | null>> {
      const res = await withStore(IMAGES_STORE, "readonly", (s) => s.get(name));
      if (!res.ok) return res;
      return { ok: true, value: normalizeStoredImage(res.value) };
    },

    async listImages(): Promise<StorageResult<ReadonlyArray<StoredReplImage>>> {
      const res = await withStore(IMAGES_STORE, "readonly", (s) => s.getAll());
      if (!res.ok) return res;
      const items = Array.isArray(res.value)
        ? res.value.map(normalizeStoredImage).filter((x): x is StoredReplImage => x !== null)
        : [];
      items.sort((a, b) => a.name.localeCompare(b.name));
      return { ok: true, value: items };
    },

    async saveAutosave(session: StoredAutosaveSession): Promise<StorageResult<void>> {
      const copy: StoredAutosaveSession = {
        ...session,
        imageBytes: session.imageBytes === null ? null : new Uint8Array(session.imageBytes),
      };
      const res = await withStore(SESSION_STORE, "readwrite", (s) => s.put(copy));
      return res.ok ? { ok: true, value: undefined } : res;
    },

    async loadAutosave(): Promise<StorageResult<StoredAutosaveSession | null>> {
      const res = await withStore(SESSION_STORE, "readonly", (s) => s.get(AUTOSAVE_KEY));
      if (!res.ok) return res;
      return { ok: true, value: normalizeAutosave(res.value) };
    },

    async clearAutosave(): Promise<StorageResult<void>> {
      const res = await withStore(SESSION_STORE, "readwrite", (s) => s.delete(AUTOSAVE_KEY));
      return res.ok ? { ok: true, value: undefined } : res;
    },
  };
};

/** In-memory `ReplStorage` stand-in for deterministic Node unit tests. */
export const createMemoryReplStorage = (): ReplStorage => {
  const images = new Map<string, StoredReplImage>();
  let autosave: StoredAutosaveSession | null = null;
  return {
    probe: () => Promise.resolve(true),
    saveImage(image) {
      images.set(image.name, { ...image, bytes: new Uint8Array(image.bytes) });
      return Promise.resolve({ ok: true, value: undefined });
    },
    loadImage(name) {
      const found = images.get(name);
      return Promise.resolve({
        ok: true,
        value: found === undefined ? null : { ...found, bytes: new Uint8Array(found.bytes) },
      });
    },
    listImages() {
      const list = [...images.values()]
        .map((img) => ({ ...img, bytes: new Uint8Array(img.bytes) }))
        .sort((a, b) => a.name.localeCompare(b.name));
      return Promise.resolve({ ok: true, value: list });
    },
    saveAutosave(session) {
      autosave = {
        ...session,
        imageBytes: session.imageBytes === null ? null : new Uint8Array(session.imageBytes),
      };
      return Promise.resolve({ ok: true, value: undefined });
    },
    loadAutosave() {
      // read back as IndexedDB reads it: a record of another shape is no session
      return Promise.resolve({ ok: true, value: autosave === null ? null : normalizeAutosave(autosave) });
    },
    clearAutosave() {
      autosave = null;
      return Promise.resolve({ ok: true, value: undefined });
    },
  };
};

/** Always-unavailable `ReplStorage` stand-in for testing blocked storage behavior. */
export const createUnavailableReplStorage = (reason = "IndexedDB disabled"): ReplStorage => {
  const fail = <T>(): Promise<StorageResult<T>> =>
    Promise.resolve({ ok: false, unavailable: true, error: reason });
  return {
    probe: () => Promise.resolve(false),
    saveImage: () => fail(),
    loadImage: () => fail(),
    listImages: () => fail(),
    saveAutosave: () => fail(),
    loadAutosave: () => fail(),
    clearAutosave: () => fail(),
  };
};
