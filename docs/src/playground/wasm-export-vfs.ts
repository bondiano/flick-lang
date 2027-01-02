// Strictly confined in-memory virtual filesystem for WASI Preview 1 (#2536).
// Zero ambient host filesystem, network, or environment access.

export const ERRNO_SUCCESS = 0;
export const ERRNO_BADF = 8;
export const ERRNO_EXIST = 20;
export const ERRNO_INVAL = 28;
export const ERRNO_ISDIR = 31;
export const ERRNO_NOENT = 44;
export const ERRNO_NOSPC = 51;
export const ERRNO_NOSYS = 52;
export const ERRNO_NOTDIR = 54;
export const ERRNO_NOTEMPTY = 55;
export const ERRNO_NOTCAPABLE = 76;

export const FT_CHAR = 2;
export const FT_DIR = 3;
export const FT_REG = 4;

export interface WasiRunOptions {
  readonly argv: ReadonlyArray<string>;
  readonly initialFiles?: ReadonlyMap<string, Uint8Array> | Readonly<Record<string, Uint8Array | string>>;
  readonly preopens?: ReadonlyArray<string>;
  readonly maxVfsBytes?: number;
  readonly randomSeed?: number;
}

export interface WasiRunResult {
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
  readonly files: ReadonlyMap<string, Uint8Array>;
  readonly memoryBytes: number;
  readonly instantiateMs: number;
  readonly runMs: number;
}

export interface WasiPreview1Host {
  readonly imports: { readonly wasi_snapshot_preview1: Record<string, WebAssembly.ImportValue> };
  bindMemory(memory: WebAssembly.Memory): void;
  readFile(path: string): Uint8Array | undefined;
  listFiles(): Map<string, Uint8Array>;
  stdoutText(): string;
  stderrText(): string;
  totalVfsBytes(): number;
}

const decoder = new TextDecoder();

export const joinUtf8Chunks = (chunks: ReadonlyArray<Uint8Array>): string => {
  let len = 0;
  for (const c of chunks) len += c.byteLength;
  const merged = new Uint8Array(len);
  let off = 0;
  for (const c of chunks) {
    merged.set(c, off);
    off += c.byteLength;
  }
  return decoder.decode(merged);
};

export const writeWasiFilestat = (
  v: DataView,
  ptr: number,
  dev: bigint,
  ino: bigint,
  ft: number,
  size: bigint,
): void => {
  v.setBigUint64(ptr, dev, true);
  v.setBigUint64(ptr + 8, ino, true);
  v.setUint8(ptr + 16, ft);
  v.setBigUint64(ptr + 24, 1n, true);
  v.setBigUint64(ptr + 32, size, true);
  v.setBigUint64(ptr + 40, 0n, true);
  v.setBigUint64(ptr + 48, 0n, true);
  v.setBigUint64(ptr + 56, 0n, true);
};

export interface VfsFileNode {
  readonly kind: "file";
  readonly ino: bigint;
  data: Uint8Array;
  size: number;
}

export interface VfsDirNode {
  readonly kind: "dir";
  readonly ino: bigint;
}

export type VfsNode = VfsFileNode | VfsDirNode;

export const DEFAULT_MAX_VFS_BYTES = 64 * 1024 * 1024;
const encoder = new TextEncoder();

export const normalizeAbsolutePath = (rawPath: string): string => {
  const out: Array<string> = [];
  for (const seg of rawPath.split("/")) {
    if (seg === "" || seg === ".") continue;
    if (seg === "..") {
      if (out.length > 0) out.pop();
    } else {
      out.push(seg);
    }
  }
  return `/${out.join("/")}`;
};

export const parentDirOf = (absPath: string): string => {
  if (absPath === "/") return "/";
  const idx = absPath.lastIndexOf("/");
  return idx <= 0 ? "/" : absPath.slice(0, idx);
};

/** Resolves a WASI relative path while forbidding escapes above `rootDir`. */
export const resolveConfinedPath = (
  baseDir: string,
  rootDir: string,
  relPath: string,
): string | undefined => {
  if (relPath.includes("\0") || relPath.startsWith("/")) return undefined;
  const cleanRoot = normalizeAbsolutePath(rootDir);
  const start = normalizeAbsolutePath(baseDir);
  const rootParts = cleanRoot === "/" ? [] : cleanRoot.slice(1).split("/");
  const stack = start === "/" ? [] : start.slice(1).split("/");

  for (const seg of relPath.split("/")) {
    if (seg === "" || seg === ".") continue;
    if (seg === "..") {
      if (stack.length <= rootParts.length) return undefined;
      stack.pop();
    } else {
      stack.push(seg);
    }
  }
  if (stack.length < rootParts.length) return undefined;
  for (let i = 0; i < rootParts.length; i += 1) {
    if (stack[i] !== rootParts[i]) return undefined;
  }
  return `/${stack.join("/")}`;
};

export class InMemoryVfs {
  public readonly nodes = new Map<string, VfsNode>();
  public readonly maxBytes: number;
  private nextIno = 1n;
  private usedBytes = 0;

  constructor(
    preopens: ReadonlyArray<string>,
    initialFiles?: ReadonlyMap<string, Uint8Array> | Readonly<Record<string, Uint8Array | string>>,
    maxBytes = DEFAULT_MAX_VFS_BYTES,
  ) {
    this.maxBytes = maxBytes;
    this.ensureDir("/");
    for (const dir of preopens) {
      this.ensureDir(dir);
    }
    if (initialFiles instanceof Map) {
      for (const [path, bytes] of initialFiles.entries()) {
        this.putInitialFile(path, bytes);
      }
    } else if (initialFiles !== undefined) {
      for (const [path, bytes] of Object.entries(initialFiles)) {
        this.putInitialFile(path, bytes);
      }
    }
  }

  public totalBytes(): number {
    return this.usedBytes;
  }

  public allocIno(): bigint {
    return this.nextIno++;
  }

  public ensureDir(absPath: string): void {
    const norm = normalizeAbsolutePath(absPath);
    if (!this.nodes.has("/")) {
      this.nodes.set("/", { kind: "dir", ino: this.allocIno() });
    }
    if (norm === "/") return;
    let cur = "";
    for (const part of norm.slice(1).split("/")) {
      cur += `/${part}`;
      if (!this.nodes.has(cur)) {
        this.nodes.set(cur, { kind: "dir", ino: this.allocIno() });
      }
    }
  }

  private putInitialFile(rawPath: string, content: Uint8Array | string): void {
    const abs = normalizeAbsolutePath(rawPath);
    this.ensureDir(parentDirOf(abs));
    const bytes = typeof content === "string" ? encoder.encode(content) : content.slice();
    if (this.usedBytes + bytes.byteLength > this.maxBytes) {
      throw new Error(`Initial WASI VFS payload exceeds limit (${this.maxBytes} bytes)`);
    }
    this.usedBytes += bytes.byteLength;
    this.nodes.set(abs, { kind: "file", ino: this.allocIno(), data: bytes, size: bytes.byteLength });
  }

  public createEmptyFile(absPath: string): VfsFileNode | undefined {
    const parent = this.nodes.get(parentDirOf(absPath));
    if (!parent || parent.kind !== "dir") return undefined;
    const node: VfsFileNode = { kind: "file", ino: this.allocIno(), data: new Uint8Array(0), size: 0 };
    this.nodes.set(absPath, node);
    return node;
  }

  public resizeFile(node: VfsFileNode, newSize: number): number {
    if (newSize < 0) return ERRNO_INVAL;
    const delta = newSize - node.size;
    if (delta > 0 && this.usedBytes + delta > this.maxBytes) {
      return ERRNO_NOSPC;
    }
    if (newSize > node.data.byteLength) {
      let nextCap = Math.max(64, node.data.byteLength);
      while (nextCap < newSize) nextCap *= 2;
      const grown = new Uint8Array(nextCap);
      grown.set(node.data.subarray(0, node.size));
      node.data = grown;
    } else if (newSize > node.size) {
      node.data.fill(0, node.size, newSize);
    }
    this.usedBytes += delta;
    node.size = newSize;
    return ERRNO_SUCCESS;
  }

  public writeFileAt(node: VfsFileNode, offset: number, src: Uint8Array): number {
    const end = offset + src.byteLength;
    if (end > node.size) {
      const err = this.resizeFile(node, end);
      if (err !== ERRNO_SUCCESS) return err;
    }
    node.data.set(src, offset);
    return ERRNO_SUCCESS;
  }

  public isDirEmpty(dirPath: string): boolean {
    const prefix = dirPath === "/" ? "/" : `${dirPath}/`;
    for (const key of this.nodes.keys()) {
      if (key !== dirPath && key.startsWith(prefix)) return false;
    }
    return true;
  }

  public listDirChildren(dirPath: string): Array<{ readonly name: string; readonly node: VfsNode }> {
    const prefix = dirPath === "/" ? "/" : `${dirPath}/`;
    const entries: Array<{ readonly name: string; readonly node: VfsNode }> = [];
    for (const [key, node] of this.nodes.entries()) {
      if (key === dirPath || !key.startsWith(prefix)) continue;
      const rest = key.slice(prefix.length);
      if (rest.includes("/")) continue;
      entries.push({ name: rest, node });
    }
    entries.sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
    return entries;
  }

  public unlinkFile(absPath: string): number {
    const node = this.nodes.get(absPath);
    if (!node) return ERRNO_NOENT;
    if (node.kind === "dir") return ERRNO_ISDIR;
    this.usedBytes -= node.size;
    this.nodes.delete(absPath);
    return ERRNO_SUCCESS;
  }

  public renamePath(oldPath: string, newPath: string): number {
    const src = this.nodes.get(oldPath);
    if (!src) return ERRNO_NOENT;
    const dstParent = this.nodes.get(parentDirOf(newPath));
    if (!dstParent || dstParent.kind !== "dir") return ERRNO_NOENT;
    if (oldPath === newPath) return ERRNO_SUCCESS;
    const existingDst = this.nodes.get(newPath);
    if (existingDst?.kind === "file") {
      this.usedBytes -= existingDst.size;
    }
    this.nodes.delete(oldPath);
    this.nodes.set(newPath, src);
    return ERRNO_SUCCESS;
  }

  public readFile(path: string): Uint8Array | undefined {
    const node = this.nodes.get(normalizeAbsolutePath(path));
    if (!node || node.kind !== "file") return undefined;
    return node.data.slice(0, node.size);
  }

  public listFiles(): Map<string, Uint8Array> {
    const out = new Map<string, Uint8Array>();
    for (const [path, node] of this.nodes.entries()) {
      if (node.kind === "file") {
        out.set(path, node.data.slice(0, node.size));
      }
    }
    return out;
  }
}
