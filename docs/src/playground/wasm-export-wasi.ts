// Zero-ambient-capability WASI Preview 1 host and runner backed by `InMemoryVfs` (#2536).
import {
  DEFAULT_MAX_VFS_BYTES,
  ERRNO_BADF,
  ERRNO_EXIST,
  ERRNO_INVAL,
  ERRNO_ISDIR,
  ERRNO_NOENT,
  ERRNO_NOSYS,
  ERRNO_NOTCAPABLE,
  ERRNO_NOTDIR,
  ERRNO_NOTEMPTY,
  ERRNO_SUCCESS,
  FT_CHAR,
  FT_DIR,
  FT_REG,
  InMemoryVfs,
  joinUtf8Chunks,
  normalizeAbsolutePath,
  parentDirOf,
  resolveConfinedPath,
  writeWasiFilestat,
  type VfsFileNode,
  type VfsNode,
  type WasiPreview1Host,
  type WasiRunOptions,
  type WasiRunResult,
} from "./wasm-export-vfs.ts";

export type { WasiPreview1Host, WasiRunOptions, WasiRunResult };

const O_CREAT = 1;
const O_DIR = 2;
const O_EXCL = 4;
const O_TRUNC = 8;
const FD_APPEND = 1;
const ALL_RIGHTS = 0x0000_0000_0fff_ffffn;

const enc = new TextEncoder();
const dec = new TextDecoder();

class WasiExit extends Error {
  public readonly code: number;
  constructor(code: number) {
    super(`WASI proc_exit(${code})`);
    this.code = code;
  }
}

interface OpenFd {
  readonly kind: "stdin" | "stdout" | "stderr" | "dir" | "file";
  readonly path: string;
  readonly node?: VfsNode;
  readonly preopenRoot?: string;
  offset: number;
  flags: number;
}

/**
 * Creates a strictly sandboxed WASI Preview 1 host backed solely by an in-memory
 * virtual filesystem. Exposes zero ambient host filesystem, network, or env vars.
 */
export const createWasiPreview1Host = (options: WasiRunOptions): WasiPreview1Host => {
  const preopens = options.preopens ?? ["/work", "/tmp"];
  const vfs = new InMemoryVfs(preopens, options.initialFiles, options.maxVfsBytes ?? DEFAULT_MAX_VFS_BYTES);
  const argvBytes = options.argv.map((a) => enc.encode(`${a}\0`));

  const fds = new Map<number, OpenFd>([
    [0, { kind: "stdin", path: "/dev/stdin", offset: 0, flags: 0 }],
    [1, { kind: "stdout", path: "/dev/stdout", offset: 0, flags: 0 }],
    [2, { kind: "stderr", path: "/dev/stderr", offset: 0, flags: 0 }],
  ]);
  let nextFd = 3;
  for (const dir of preopens) {
    const norm = normalizeAbsolutePath(dir);
    fds.set(nextFd++, { kind: "dir", path: norm, preopenRoot: norm, offset: 0, flags: 0 });
  }

  const stdoutChunks: Array<Uint8Array> = [];
  const stderrChunks: Array<Uint8Array> = [];
  let memory: WebAssembly.Memory | undefined;
  let prng = (options.randomSeed ?? 0x9e3779b9) >>> 0;
  const t0 = performance.now();

  const view = (): DataView => {
    if (!memory) throw new Error("WASI host memory not bound");
    return new DataView(memory.buffer);
  };
  const bytes = (): Uint8Array => {
    if (!memory) throw new Error("WASI host memory not bound");
    return new Uint8Array(memory.buffer);
  };
  const readStr = (ptr: number, len: number): string => dec.decode(bytes().subarray(ptr, ptr + len));

  const writeStat = (ptr: number, dev: bigint, ino: bigint, ft: number, size: bigint): void => {
    writeWasiFilestat(view(), ptr, dev, ino, ft, size);
  };

  const getFileNode = (fd: number): { readonly desc: OpenFd; readonly node: VfsFileNode } | number => {
    const desc = fds.get(fd);
    if (!desc) return ERRNO_BADF;
    if (desc.kind !== "file") return desc.kind === "dir" ? ERRNO_ISDIR : ERRNO_INVAL;
    const node = desc.node ?? vfs.nodes.get(desc.path);
    return node?.kind === "file" ? { desc, node } : ERRNO_NOENT;
  };

  const resolveDir = (dirFd: number, ptr: number, len: number): string | number => {
    const d = fds.get(dirFd);
    if (!d || d.kind !== "dir") return ERRNO_BADF;
    return resolveConfinedPath(d.path, d.preopenRoot ?? d.path, readStr(ptr, len)) ?? ERRNO_NOTCAPABLE;
  };

  const readAt = (node: VfsFileNode, pos: number, iovsPtr: number, iovsLen: number): number => {
    const v = view();
    const mem = bytes();
    let total = 0;
    let cur = pos;
    for (let i = 0; i < iovsLen; i += 1) {
      const p = v.getUint32(iovsPtr + i * 8, true);
      const l = v.getUint32(iovsPtr + i * 8 + 4, true);
      const n = Math.min(l, Math.max(0, node.size - cur));
      if (n > 0) {
        mem.set(node.data.subarray(cur, cur + n), p);
        cur += n;
        total += n;
      }
      if (n < l) break;
    }
    return total;
  };

  const writeAt = (
    node: VfsFileNode,
    pos: number,
    iovsPtr: number,
    iovsLen: number,
  ): { readonly err: number; readonly total: number } => {
    const v = view();
    const mem = bytes();
    let total = 0;
    let cur = pos;
    for (let i = 0; i < iovsLen; i += 1) {
      const p = v.getUint32(iovsPtr + i * 8, true);
      const l = v.getUint32(iovsPtr + i * 8 + 4, true);
      if (l > 0) {
        const err = vfs.writeFileAt(node, cur, mem.subarray(p, p + l));
        if (err !== ERRNO_SUCCESS) return { err, total };
        cur += l;
        total += l;
      }
    }
    return { err: ERRNO_SUCCESS, total };
  };

  const wasi: Record<string, WebAssembly.ImportValue> = {
    args_sizes_get(argcPtr: number, bufSizePtr: number): number {
      const v = view();
      let sz = 0;
      for (const a of argvBytes) sz += a.byteLength;
      v.setUint32(argcPtr, argvBytes.length, true);
      v.setUint32(bufSizePtr, sz, true);
      return ERRNO_SUCCESS;
    },

    args_get(argvPtr: number, bufPtr: number): number {
      const v = view();
      const mem = bytes();
      let cur = bufPtr;
      for (let i = 0; i < argvBytes.length; i += 1) {
        const a = argvBytes[i]!;
        v.setUint32(argvPtr + i * 4, cur, true);
        mem.set(a, cur);
        cur += a.byteLength;
      }
      return ERRNO_SUCCESS;
    },

    environ_sizes_get(cPtr: number, bPtr: number): number {
      const v = view();
      v.setUint32(cPtr, 0, true);
      v.setUint32(bPtr, 0, true);
      return ERRNO_SUCCESS;
    },
    environ_get: () => ERRNO_SUCCESS,

    proc_exit(code: number): never {
      throw new WasiExit(code >>> 0);
    },

    clock_res_get(id: number, resPtr: number): number {
      if (id > 3) return ERRNO_INVAL;
      view().setBigUint64(resPtr, 1_000_000n, true);
      return ERRNO_SUCCESS;
    },

    clock_time_get(id: number, _prec: bigint, timePtr: number): number {
      if (id === 0) {
        view().setBigUint64(timePtr, 1_700_000_000_000_000_000n, true);
        return ERRNO_SUCCESS;
      }
      if (id >= 1 && id <= 3) {
        view().setBigUint64(timePtr, BigInt(Math.max(0, Math.round((performance.now() - t0) * 1_000_000))), true);
        return ERRNO_SUCCESS;
      }
      return ERRNO_INVAL;
    },

    random_get(bufPtr: number, bufLen: number): number {
      const mem = bytes();
      for (let i = 0; i < bufLen; i += 1) {
        let x = prng || 0x12345678;
        x ^= x << 13;
        x ^= x >>> 17;
        x ^= x << 5;
        prng = x >>> 0;
        mem[bufPtr + i] = prng & 0xff;
      }
      return ERRNO_SUCCESS;
    },

    sched_yield: () => ERRNO_SUCCESS,
    poll_oneoff(_i: number, _o: number, nsub: number, nevPtr: number): number {
      view().setUint32(nevPtr, nsub > 0 ? 1 : 0, true);
      return ERRNO_SUCCESS;
    },

    fd_prestat_get(fd: number, bufPtr: number): number {
      const d = fds.get(fd);
      if (!d || d.preopenRoot === undefined) return ERRNO_BADF;
      const v = view();
      v.setUint8(bufPtr, 0);
      v.setUint32(bufPtr + 4, enc.encode(d.preopenRoot).byteLength, true);
      return ERRNO_SUCCESS;
    },

    fd_prestat_dir_name(fd: number, pathPtr: number, pathLen: number): number {
      const d = fds.get(fd);
      if (!d || d.preopenRoot === undefined) return ERRNO_BADF;
      const name = enc.encode(d.preopenRoot);
      if (pathLen < name.byteLength) return ERRNO_INVAL;
      bytes().set(name, pathPtr);
      return ERRNO_SUCCESS;
    },

    fd_fdstat_get(fd: number, bufPtr: number): number {
      const d = fds.get(fd);
      if (!d) return ERRNO_BADF;
      const v = view();
      v.setUint8(bufPtr, d.kind === "dir" ? FT_DIR : d.kind === "file" ? FT_REG : FT_CHAR);
      v.setUint16(bufPtr + 2, d.flags, true);
      v.setBigUint64(bufPtr + 8, ALL_RIGHTS, true);
      v.setBigUint64(bufPtr + 16, ALL_RIGHTS, true);
      return ERRNO_SUCCESS;
    },

    fd_fdstat_set_flags(fd: number, flags: number): number {
      const d = fds.get(fd);
      if (!d) return ERRNO_BADF;
      d.flags = flags;
      return ERRNO_SUCCESS;
    },

    fd_fdstat_set_rights: (fd: number) => (fds.has(fd) ? ERRNO_SUCCESS : ERRNO_BADF),
    fd_filestat_set_times: (fd: number) => (fds.has(fd) ? ERRNO_SUCCESS : ERRNO_BADF),
    fd_advise: (fd: number) => (fds.has(fd) ? ERRNO_SUCCESS : ERRNO_BADF),
    fd_sync: (fd: number) => (fds.has(fd) ? ERRNO_SUCCESS : ERRNO_BADF),
    fd_datasync: (fd: number) => (fds.has(fd) ? ERRNO_SUCCESS : ERRNO_BADF),

    fd_filestat_get(fd: number, bufPtr: number): number {
      const d = fds.get(fd);
      if (!d) return ERRNO_BADF;
      if (d.kind === "stdin" || d.kind === "stdout" || d.kind === "stderr") {
        writeStat(bufPtr, 0n, BigInt(fd), FT_CHAR, 0n);
        return ERRNO_SUCCESS;
      }
      const n = d.node ?? vfs.nodes.get(d.path);
      if (!n) return ERRNO_NOENT;
      writeStat(bufPtr, 1n, n.ino, n.kind === "dir" ? FT_DIR : FT_REG, n.kind === "file" ? BigInt(n.size) : 0n);
      return ERRNO_SUCCESS;
    },

    fd_filestat_set_size(fd: number, size: bigint): number {
      const f = getFileNode(fd);
      return typeof f === "number" ? f : vfs.resizeFile(f.node, Number(size));
    },

    fd_allocate(fd: number, off: bigint, len: bigint): number {
      const f = getFileNode(fd);
      if (typeof f === "number") return f;
      const req = Number(off + len);
      return req > f.node.size ? vfs.resizeFile(f.node, req) : ERRNO_SUCCESS;
    },

    fd_close(fd: number): number {
      const d = fds.get(fd);
      if (!d) return ERRNO_BADF;
      if (fd > 2 && d.preopenRoot === undefined) fds.delete(fd);
      return ERRNO_SUCCESS;
    },

    fd_seek(fd: number, offset: bigint, whence: number, outPtr: number): number {
      const f = getFileNode(fd);
      if (typeof f === "number") return f;
      const off = Number(offset);
      const next = whence === 0 ? off : whence === 1 ? f.desc.offset + off : whence === 2 ? f.node.size + off : -1;
      if (next < 0) return ERRNO_INVAL;
      f.desc.offset = next;
      view().setBigUint64(outPtr, BigInt(next), true);
      return ERRNO_SUCCESS;
    },

    fd_tell(fd: number, outPtr: number): number {
      const d = fds.get(fd);
      if (!d) return ERRNO_BADF;
      view().setBigUint64(outPtr, BigInt(d.offset), true);
      return ERRNO_SUCCESS;
    },

    fd_read(fd: number, iovsPtr: number, iovsLen: number, nreadPtr: number): number {
      const d = fds.get(fd);
      if (!d) return ERRNO_BADF;
      if (d.kind === "stdin") {
        view().setUint32(nreadPtr, 0, true);
        return ERRNO_SUCCESS;
      }
      const f = getFileNode(fd);
      if (typeof f === "number") return f;
      const total = readAt(f.node, f.desc.offset, iovsPtr, iovsLen);
      f.desc.offset += total;
      view().setUint32(nreadPtr, total, true);
      return ERRNO_SUCCESS;
    },

    fd_pread(fd: number, iovsPtr: number, iovsLen: number, offset: bigint, nreadPtr: number): number {
      const f = getFileNode(fd);
      if (typeof f === "number") return f;
      view().setUint32(nreadPtr, readAt(f.node, Number(offset), iovsPtr, iovsLen), true);
      return ERRNO_SUCCESS;
    },

    fd_write(fd: number, iovsPtr: number, iovsLen: number, nwrittenPtr: number): number {
      const d = fds.get(fd);
      if (!d) return ERRNO_BADF;
      if (d.kind === "stdout" || d.kind === "stderr") {
        const v = view();
        const mem = bytes();
        const sink = d.kind === "stdout" ? stdoutChunks : stderrChunks;
        let total = 0;
        for (let i = 0; i < iovsLen; i += 1) {
          const p = v.getUint32(iovsPtr + i * 8, true);
          const l = v.getUint32(iovsPtr + i * 8 + 4, true);
          if (l > 0) {
            sink.push(mem.slice(p, p + l));
            total += l;
          }
        }
        v.setUint32(nwrittenPtr, total, true);
        return ERRNO_SUCCESS;
      }
      const f = getFileNode(fd);
      if (typeof f === "number") return f;
      if ((f.desc.flags & FD_APPEND) !== 0) f.desc.offset = f.node.size;
      const res = writeAt(f.node, f.desc.offset, iovsPtr, iovsLen);
      if (res.err !== ERRNO_SUCCESS) return res.err;
      f.desc.offset += res.total;
      view().setUint32(nwrittenPtr, res.total, true);
      return ERRNO_SUCCESS;
    },

    fd_pwrite(fd: number, iovsPtr: number, iovsLen: number, offset: bigint, nwrittenPtr: number): number {
      const f = getFileNode(fd);
      if (typeof f === "number") return f;
      const res = writeAt(f.node, Number(offset), iovsPtr, iovsLen);
      if (res.err !== ERRNO_SUCCESS) return res.err;
      view().setUint32(nwrittenPtr, res.total, true);
      return ERRNO_SUCCESS;
    },

    fd_readdir(fd: number, bufPtr: number, bufLen: number, cookie: bigint, usedPtr: number): number {
      const d = fds.get(fd);
      if (!d) return ERRNO_BADF;
      if (d.kind !== "dir") return ERRNO_NOTDIR;
      const entries = vfs.listDirChildren(d.path);
      const v = view();
      const mem = bytes();
      let used = 0;
      for (let i = Number(cookie); i < entries.length; i += 1) {
        const e = entries[i]!;
        const name = enc.encode(e.name);
        if (used + 24 > bufLen) {
          used = bufLen;
          break;
        }
        v.setBigUint64(bufPtr + used + 0, BigInt(i + 1), true);
        v.setBigUint64(bufPtr + used + 8, e.node.ino, true);
        v.setUint32(bufPtr + used + 16, name.byteLength, true);
        v.setUint8(bufPtr + used + 20, e.node.kind === "dir" ? FT_DIR : FT_REG);
        used += 24;
        const n = Math.min(name.byteLength, bufLen - used);
        mem.set(name.subarray(0, n), bufPtr + used);
        used += n;
        if (n < name.byteLength || used >= bufLen) break;
      }
      v.setUint32(usedPtr, used, true);
      return ERRNO_SUCCESS;
    },

    path_open(
      dirFd: number,
      _dirFlags: number,
      pathPtr: number,
      pathLen: number,
      oflags: number,
      _rBase: bigint,
      _rInh: bigint,
      fdFlags: number,
      outFdPtr: number,
    ): number {
      const d = fds.get(dirFd);
      if (!d || d.kind !== "dir") return ERRNO_BADF;
      const rootDir = d.preopenRoot ?? d.path;
      const target = resolveConfinedPath(d.path, rootDir, readStr(pathPtr, pathLen));
      if (target === undefined) return ERRNO_NOTCAPABLE;
      let node = vfs.nodes.get(target);
      if (node !== undefined) {
        if ((oflags & O_CREAT) !== 0 && (oflags & O_EXCL) !== 0) return ERRNO_EXIST;
        if ((oflags & O_DIR) !== 0 && node.kind !== "dir") return ERRNO_NOTDIR;
        if ((oflags & O_TRUNC) !== 0) {
          if (node.kind !== "file") return ERRNO_ISDIR;
          const err = vfs.resizeFile(node, 0);
          if (err !== ERRNO_SUCCESS) return err;
        }
      } else {
        if ((oflags & O_CREAT) === 0) return ERRNO_NOENT;
        const created = vfs.createEmptyFile(target);
        if (!created) return ERRNO_NOENT;
        node = created;
      }
      const fd = nextFd++;
      fds.set(fd, {
        kind: node.kind === "dir" ? "dir" : "file",
        path: target,
        node,
        preopenRoot: node.kind === "dir" ? rootDir : undefined,
        offset: 0,
        flags: fdFlags,
      });
      view().setUint32(outFdPtr, fd, true);
      return ERRNO_SUCCESS;
    },

    path_filestat_get(dirFd: number, _fl: number, pPtr: number, pLen: number, bufPtr: number): number {
      const t = resolveDir(dirFd, pPtr, pLen);
      if (typeof t === "number") return t;
      const n = vfs.nodes.get(t);
      if (!n) return ERRNO_NOENT;
      writeStat(bufPtr, 1n, n.ino, n.kind === "dir" ? FT_DIR : FT_REG, n.kind === "file" ? BigInt(n.size) : 0n);
      return ERRNO_SUCCESS;
    },

    path_filestat_set_times(dirFd: number, _fl: number, pPtr: number, pLen: number): number {
      const t = resolveDir(dirFd, pPtr, pLen);
      return typeof t === "number" ? t : vfs.nodes.has(t) ? ERRNO_SUCCESS : ERRNO_NOENT;
    },

    path_create_directory(dirFd: number, pPtr: number, pLen: number): number {
      const t = resolveDir(dirFd, pPtr, pLen);
      if (typeof t === "number") return t;
      if (vfs.nodes.has(t)) return ERRNO_EXIST;
      const parent = vfs.nodes.get(parentDirOf(t));
      if (!parent || parent.kind !== "dir") return ERRNO_NOENT;
      vfs.nodes.set(t, { kind: "dir", ino: vfs.allocIno() });
      return ERRNO_SUCCESS;
    },

    path_remove_directory(dirFd: number, pPtr: number, pLen: number): number {
      const t = resolveDir(dirFd, pPtr, pLen);
      if (typeof t === "number") return t;
      const n = vfs.nodes.get(t);
      if (!n) return ERRNO_NOENT;
      if (n.kind !== "dir") return ERRNO_NOTDIR;
      if (!vfs.isDirEmpty(t)) return ERRNO_NOTEMPTY;
      vfs.nodes.delete(t);
      return ERRNO_SUCCESS;
    },

    path_unlink_file(dirFd: number, pPtr: number, pLen: number): number {
      const t = resolveDir(dirFd, pPtr, pLen);
      return typeof t === "number" ? t : vfs.unlinkFile(t);
    },

    path_rename(oldFd: number, oPtr: number, oLen: number, newFd: number, nPtr: number, nLen: number): number {
      const oldT = resolveDir(oldFd, oPtr, oLen);
      if (typeof oldT === "number") return oldT;
      const newT = resolveDir(newFd, nPtr, nLen);
      return typeof newT === "number" ? newT : vfs.renamePath(oldT, newT);
    },

    path_readlink: () => ERRNO_NOSYS,
    path_link: () => ERRNO_NOSYS,
    path_symlink: () => ERRNO_NOSYS,
    proc_raise: () => ERRNO_NOSYS,
    sock_recv: () => ERRNO_NOSYS,
    sock_send: () => ERRNO_NOSYS,
    sock_shutdown: () => ERRNO_NOSYS,
  };

  return {
    imports: { wasi_snapshot_preview1: wasi },
    bindMemory(mem: WebAssembly.Memory) {
      memory = mem;
    },
    readFile: (path) => vfs.readFile(path),
    listFiles: () => vfs.listFiles(),
    stdoutText: () => joinUtf8Chunks(stdoutChunks),
    stderrText: () => joinUtf8Chunks(stderrChunks),
    totalVfsBytes: () => vfs.totalBytes(),
  };
};

/**
 * Instantiates a fresh `WebAssembly.Instance` of a cached WASI Preview 1 module,
 * runs `_start()` strictly inside the in-memory virtual filesystem, and returns
 * outputs and peak linear memory size.
 */
export const runWasiModule = async (
  module: WebAssembly.Module,
  options: WasiRunOptions,
): Promise<WasiRunResult> => {
  const host = createWasiPreview1Host(options);
  const tInst = performance.now();
  const instance = await WebAssembly.instantiate(module, host.imports);
  const instantiateMs = Math.max(0, performance.now() - tInst);

  const mem = instance.exports.memory;
  if (!(mem instanceof WebAssembly.Memory)) {
    throw new Error("WASI module does not export linear memory");
  }
  host.bindMemory(mem);

  const start = instance.exports._start;
  if (typeof start !== "function") {
    throw new Error("WASI module does not export `_start`");
  }

  const tRun = performance.now();
  let exitCode = 0;
  try {
    (start as () => void)();
  } catch (err) {
    if (err instanceof WasiExit) {
      exitCode = err.code;
    } else {
      throw err;
    }
  }
  const runMs = Math.max(0, performance.now() - tRun);

  return {
    exitCode,
    stdout: host.stdoutText(),
    stderr: host.stderrText(),
    files: host.listFiles(),
    memoryBytes: mem.buffer.byteLength,
    instantiateMs,
    runMs,
  };
};
