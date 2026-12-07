// `FileSystem.node` and open-file operations on Flick's own runtime,
// implemented over `node:fs/promises` via `getBuiltinModule` and structured
// as a layer over an operation table.
import { type Data, type Option, none, optionalArg, some } from "../../core/data.ts";
import { constructorName } from "../../tags.ts";
import { fail, raise } from "../cause.ts";
import type { Run } from "../fiber.ts";
import { type Layer, memoizable } from "../layer.ts";
import { nodeFs, nodeFsPromises } from "../node/builtins.ts";
import {
  type Bytes,
  type OpenOptions,
  type TempDirectoryOptions,
  type TempFileOptions,
  type WriteOptions,
  checkMode,
  checkOwnerId,
  checkPaths,
  copyFilePromise,
  fileOf,
  infoOf,
  makeTempDirPromise,
  makeTempDirScopedStep,
  makeTempFilePromise,
  makeTempFileScopedStep,
  openFileStep,
  openFlagString,
  runFs,
} from "../node/fs_helpers.ts";
import { globWalk } from "../node/glob.ts";
import { badArgument, systemErrorFromNode } from "./PlatformError.ts";

export { type FileInfo, RtFile } from "../node/fs_helpers.ts";

const NODE_FS_MARK = /*#__PURE__*/ Symbol.for("flick/rt/node-filesystem");

export const isNodeFileSystem = (impl: unknown): boolean =>
  typeof impl === "object" && impl !== null && Reflect.get(impl, NODE_FS_MARK) === true;

export const makeNodeFileSystemOps = () => ({
  [NODE_FS_MARK]: true,
  access: (o: { readonly ok: boolean; readonly readable: boolean; readonly writable: boolean }) => (path: string) => {
    checkPaths("access", path);
    const c = nodeFs().constants;
    let mode = o.ok ? c.F_OK : 0;
    if (o.readable) mode |= c.R_OK;
    if (o.writable) mode |= c.W_OK;
    return runFs(() => nodeFsPromises().access(path, mode), "access", path, "access");
  },
  copy:
    (o: { readonly overwrite: boolean; readonly preserveTimestamps: boolean }) =>
    (from: string) =>
    (to: string) => {
      checkPaths("copy", from, to);
      return runFs(
        () =>
          nodeFsPromises().cp(from, to, {
            recursive: true,
            force: o.overwrite,
            errorOnExist: false,
            preserveTimestamps: o.preserveTimestamps,
          }),
        "copy",
        from,
        "cp",
      );
    },
  copy_file: (from: string) => (to: string) => {
    checkPaths("copyFile", from, to);
    return runFs(() => copyFilePromise(from, to), "copyFile", from, "copyfile");
  },
  chmod: (mode: number) => (path: string) => {
    checkPaths("chmod", path);
    const m = checkMode("chmod", mode) ?? 0;
    return runFs(() => nodeFsPromises().chmod(path, m), "chmod", path, "chmod");
  },
  chown: (uid: number) => (gid: number) => (path: string) => {
    checkPaths("chown", path);
    const u = checkOwnerId(uid);
    const g = checkOwnerId(gid);
    return runFs(() => nodeFsPromises().chown(path, u, g), "chown", path, "chown");
  },
  glob: (o: { readonly root: Option<string>; readonly exclude: ReadonlyArray<string> }) => (pattern: string) =>
    runFs(() => globWalk(pattern, optionalArg(o.root), o.exclude), "glob", optionalArg(o.root)),
  exists: (path: string) => {
    checkPaths("exists", path);
    return runFs(
      async () => {
        try {
          await nodeFsPromises().access(path, nodeFs().constants.F_OK);
          return true;
        } catch (err) {
          const code: unknown = typeof err === "object" && err !== null ? Reflect.get(err, "code") : undefined;
          if (code === "ENOENT") return false;
          throw err;
        }
      },
      "exists",
      path,
      "access",
    );
  },
  link: (from: string) => (to: string) => {
    checkPaths("link", from, to);
    return runFs(() => nodeFsPromises().link(from, to), "link", from, "link");
  },
  make_directory: (o: { readonly recursive: boolean; readonly mode: Option<number> }) => (path: string) => {
    checkPaths("makeDirectory", path);
    const mode = checkMode("makeDirectory", optionalArg(o.mode));
    return runFs(
      async () => {
        await nodeFsPromises().mkdir(path, { recursive: o.recursive, mode });
      },
      "makeDirectory",
      path,
      "mkdir",
    );
  },
  make_temp_directory: (o: TempDirectoryOptions) =>
    runFs(() => makeTempDirPromise(o), "makeTempDirectory", undefined, "mkdtemp"),
  make_temp_directory_scoped: (o: TempDirectoryOptions) => makeTempDirScopedStep(o),
  make_temp_file: (o: TempFileOptions) =>
    runFs(async () => (await makeTempFilePromise(o)).filePath, "makeTempFile", undefined, "mkdtemp"),
  make_temp_file_scoped: (o: TempFileOptions) => makeTempFileScopedStep(o),
  open: (o: OpenOptions) => (path: string) => openFileStep(o, path),
  read_directory: (recursive: boolean) => (path: string) => {
    checkPaths("readDirectory", path);
    return runFs(
      async () => {
        const entries = await nodeFsPromises().readdir(path, { recursive });
        return entries.map(String);
      },
      "readDirectory",
      path,
      "scandir",
    );
  },
  read_file: (path: string) => {
    checkPaths("readFile", path);
    return runFs(async () => Array.from(await nodeFsPromises().readFile(path)), "readFile", path, "read");
  },
  read_file_string: (path: string) => {
    checkPaths("readFileString", path);
    return runFs(() => nodeFsPromises().readFile(path, "utf8"), "readFileString", path, "read");
  },
  read_link: (path: string) => {
    checkPaths("readLink", path);
    return runFs(() => nodeFsPromises().readlink(path), "readLink", path, "readlink");
  },
  real_path: (path: string) => {
    checkPaths("realPath", path);
    return runFs(() => nodeFsPromises().realpath(path), "realPath", path, "realpath");
  },
  remove: (o: { readonly recursive: boolean; readonly force: boolean }) => (path: string) => {
    checkPaths("remove", path);
    return runFs(
      () => nodeFsPromises().rm(path, { recursive: o.recursive, force: o.force }),
      "remove",
      path,
      "rm",
    );
  },
  rename: (from: string) => (to: string) => {
    checkPaths("rename", from, to);
    return runFs(() => nodeFsPromises().rename(from, to), "rename", from, "rename");
  },
  stat: (path: string) => {
    checkPaths("stat", path);
    return runFs(
      async () => infoOf(await nodeFsPromises().stat(path, { bigint: true })),
      "stat",
      path,
      "stat",
    );
  },
  symlink: (from: string) => (to: string) => {
    checkPaths("symlink", from, to);
    return runFs(() => nodeFsPromises().symlink(from, to), "symlink", from, "symlink");
  },
  truncate: (length: Option<number>) => (path: string) => {
    checkPaths("truncate", path);
    const size = length._tag === "Some" ? length.value : 0;
    if (!Number.isSafeInteger(size)) {
      return raise(fail(badArgument("FileSystem", "truncate", "length must be a safe integer")));
    }
    return runFs(() => nodeFsPromises().truncate(path, Math.max(0, size)), "truncate", path, "ftruncate");
  },
  utimes: (atime: number) => (mtime: number) => (path: string) => {
    checkPaths("utime", path);
    if (Number.isNaN(atime) || Number.isNaN(mtime) || Math.abs(atime) > 8.64e15 || Math.abs(mtime) > 8.64e15) {
      return raise(fail(systemErrorFromNode({ code: "EINVAL" }, "FileSystem", "utime", path, "utime")));
    }
    return runFs(
      () => nodeFsPromises().utimes(path, new Date(atime), new Date(mtime)),
      "utime",
      path,
      "utime",
    );
  },
  write_file: (o: WriteOptions) => (path: string) => (data: Bytes) => {
    checkPaths("writeFile", path);
    const flag = openFlagString(o.flag, "w");
    const mode = checkMode("writeFile", optionalArg(o.mode));
    return runFs(
      () => nodeFsPromises().writeFile(path, Uint8Array.from(data), { flag, mode }),
      "writeFile",
      path,
      "open",
    );
  },
  write_file_string: (o: WriteOptions) => (path: string) => (data: string) => {
    checkPaths("writeFileString", path);
    const flag = openFlagString(o.flag, "w");
    const mode = checkMode("writeFileString", optionalArg(o.mode));
    return runFs(
      () => nodeFsPromises().writeFile(path, data, { encoding: "utf8", flag, mode }),
      "writeFileString",
      path,
      "open",
    );
  },
});

/** `FileSystem.node`: the Node.js file system layer. */
export const flickNode = (key: object): Layer => memoizable(() => [[key, makeNodeFileSystemOps()]]);

// ---------------------------------------------------------------------------
// Open file operations (`FileSystem.File`)
// ---------------------------------------------------------------------------

export const flickFileStat = (fileVal: unknown): unknown => {
  const file = fileOf(fileVal);
  return runFs(
    async () => infoOf(await file.handle.stat({ bigint: true })),
    "stat",
    file.path,
    "fstat",
  );
};

export const flickSeek = (offset: bigint, from: Data, fileVal: unknown): bigint => {
  const file = fileOf(fileVal);
  const name = constructorName(from._tag);
  const next = name === "Start" ? offset : file.pos + offset;
  if (next < 0n) {
    return raise(fail(badArgument("FileSystem", "seek", "Cannot seek before the start of the file")));
  }
  file.pos = next;
  return next;
};

export const flickSync = (fileVal: unknown): unknown => {
  const file = fileOf(fileVal);
  return runFs(() => file.handle.sync(), "sync", file.path, "fsync");
};

export function* flickReadAlloc(size: number, position: Option<bigint>, fileVal: unknown): Run {
  const file = fileOf(fileVal);
  if (size < 0) {
    return raise(fail(badArgument("FileSystem", "readAlloc", "size must be a non-negative integer")));
  }
  const explicit = position._tag === "Some";
  const pos = explicit ? position.value : file.pos;
  if (pos < 0n) {
    return raise(fail(badArgument("FileSystem", "readAlloc", "position must be non-negative")));
  }
  if (size === 0) return none;
  const buf = new Uint8Array(size);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- promise resolves to FileReadResult
  const res = (yield runFs(
    () => file.handle.read(buf, 0, size, Number(pos)),
    "readAlloc",
    file.path,
    "read",
  )) as { readonly bytesRead: number };
  if (res.bytesRead === 0) return none;
  if (!explicit) file.pos = pos + BigInt(res.bytesRead);
  return some(Array.from(buf.subarray(0, res.bytesRead)));
}

export function* flickFileTruncate(length: Option<number>, fileVal: unknown): Run {
  const file = fileOf(fileVal);
  const size = length._tag === "Some" ? length.value : 0;
  if (!Number.isSafeInteger(size)) {
    return raise(fail(badArgument("FileSystem", "truncate", "length must be a safe integer")));
  }
  const n = Math.max(0, size);
  yield runFs(() => file.handle.truncate(n), "truncate", file.path, "ftruncate");
  if (!file.append && file.pos > BigInt(n)) file.pos = BigInt(n);
  return undefined;
}

export function* flickWrite(data: Bytes, fileVal: unknown): Run {
  const file = fileOf(fileVal);
  const buf = Uint8Array.from(data);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- promise resolves to write result
  const res = (yield runFs(
    () =>
      file.append
        ? file.handle.write(buf, 0, buf.length, null)
        : file.handle.write(buf, 0, buf.length, Number(file.pos)),
    "write",
    file.path,
    "write",
  )) as { readonly bytesWritten: number };
  if (!file.append) file.pos += BigInt(res.bytesWritten);
  return res.bytesWritten | 0;
}

export function* flickWriteAll(data: Bytes, fileVal: unknown): Run {
  const file = fileOf(fileVal);
  const buf = Uint8Array.from(data);
  let offset = 0;
  while (offset < buf.length) {
    // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- promise resolves to write result
    const res = (yield runFs(
      () =>
        file.append
          ? file.handle.write(buf, offset, buf.length - offset, null)
          : file.handle.write(buf, offset, buf.length - offset, Number(file.pos)),
      "writeAll",
      file.path,
      "write",
    )) as { readonly bytesWritten: number };
    if (!file.append) file.pos += BigInt(res.bytesWritten);
    offset += res.bytesWritten;
    if (res.bytesWritten === 0) break;
  }
  return undefined;
}
