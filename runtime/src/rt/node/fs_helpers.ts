// Internal Node.js FileSystem helpers: option/flag translation, validation,
// stat conversion, scoped temp/open operations, and exact-once open file handles.
import type * as Fs from "node:fs";
import type * as FsPromises from "node:fs/promises";

import { type Data, type Option, none, optionalArg, some } from "../../core/data.ts";
import { constructorName, tag } from "../../tags.ts";
import { fail, raise } from "../cause.ts";
import { type Run, currentFiber, currentOwner } from "../fiber.ts";
import { addTo, foreignAsync } from "../owner.ts";
import { badArgument, systemErrorFromNode } from "../effect/PlatformError.ts";
import { nodeCrypto, nodeFs, nodeFsPromises, nodeOs, nodePath } from "./builtins.ts";

export type Bytes = ReadonlyArray<number>;

export interface WriteOptions {
  readonly flag: Option<Data>;
  readonly mode: Option<number>;
}

export interface OpenOptions extends WriteOptions {
  readonly noFollow: boolean;
}

export interface TempDirectoryOptions {
  readonly directory: Option<string>;
  readonly prefix: Option<string>;
}

export interface TempFileOptions extends TempDirectoryOptions {
  readonly suffix: Option<string>;
}

export interface FileInfo {
  readonly type_: Data;
  readonly mtime: Option<number>;
  readonly atime: Option<number>;
  readonly birthtime: Option<number>;
  readonly dev: bigint;
  readonly ino: Option<bigint>;
  readonly mode: number;
  readonly nlink: Option<bigint>;
  readonly uid: Option<number>;
  readonly gid: Option<number>;
  readonly rdev: Option<bigint>;
  readonly size: bigint;
  readonly blksize: Option<bigint>;
  readonly blocks: Option<bigint>;
}

const FILE_TYPE = {
  RegularFile: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("FileSystem.FileType.RegularFile") }),
  Directory: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("FileSystem.FileType.Directory") }),
  SymbolicLink: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("FileSystem.FileType.SymbolicLink") }),
  BlockDevice: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("FileSystem.FileType.BlockDevice") }),
  CharacterDevice: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("FileSystem.FileType.CharacterDevice") }),
  Fifo: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("FileSystem.FileType.Fifo") }),
  Socket: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("FileSystem.FileType.Socket") }),
  UnknownType: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("FileSystem.FileType.UnknownType") }),
} as const;

const OPEN_FLAG: Readonly<Record<string, string>> = {
  Read: "r",
  ReadWrite: "r+",
  Write: "w",
  WriteExclusive: "wx",
  WriteRead: "w+",
  WriteReadExclusive: "wx+",
  Append: "a",
  AppendExclusive: "ax",
  AppendRead: "a+",
  AppendReadExclusive: "ax+",
};

export const openFlagString = (flag: Option<Data>, fallback: string): string => {
  if (flag._tag !== "Some") return fallback;
  const name = constructorName(flag.value._tag);
  const mapped = OPEN_FLAG[name];
  if (mapped === undefined) throw new TypeError(`not an OpenFlag: ${flag.value._tag}`);
  return mapped;
};

const openFlagNumeric = (flagStr: string, noFollow: boolean): number => {
  const c = nodeFs().constants;
  let bits: number;
  switch (flagStr) {
    case "r":
      bits = c.O_RDONLY;
      break;
    case "r+":
      bits = c.O_RDWR;
      break;
    case "w":
      bits = c.O_WRONLY | c.O_CREAT | c.O_TRUNC;
      break;
    case "wx":
      bits = c.O_WRONLY | c.O_CREAT | c.O_TRUNC | c.O_EXCL;
      break;
    case "w+":
      bits = c.O_RDWR | c.O_CREAT | c.O_TRUNC;
      break;
    case "wx+":
      bits = c.O_RDWR | c.O_CREAT | c.O_TRUNC | c.O_EXCL;
      break;
    case "a":
      bits = c.O_WRONLY | c.O_CREAT | c.O_APPEND;
      break;
    case "ax":
      bits = c.O_WRONLY | c.O_CREAT | c.O_APPEND | c.O_EXCL;
      break;
    case "a+":
      bits = c.O_RDWR | c.O_CREAT | c.O_APPEND;
      break;
    case "ax+":
      bits = c.O_RDWR | c.O_CREAT | c.O_APPEND | c.O_EXCL;
      break;
    default:
      bits = c.O_RDONLY;
      break;
  }
  if (noFollow && c.O_NOFOLLOW !== undefined) bits |= c.O_NOFOLLOW;
  return bits;
};

export const checkPaths = (method: string, ...paths: ReadonlyArray<string>): void => {
  for (const p of paths) {
    if (p.includes("\0")) {
      raise(fail(badArgument("FileSystem", method, "path must not contain null bytes")));
    }
  }
};

export const checkMode = (method: string, mode: number | undefined): number | undefined => {
  if (mode === undefined) return undefined;
  if (mode < 0) raise(fail(badArgument("FileSystem", method, "mode must be non-negative")));
  return mode;
};

export const checkOwnerId = (id: number): number => {
  if (!Number.isInteger(id) || id < -1 || id > 0xffffffff) {
    return raise(fail(badArgument("FileSystem", "chown", "uid and gid must be integers from -1 to 4294967295")));
  }
  return id;
};

const fileTypeOf = (st: Fs.BigIntStats): Data => {
  if (st.isFile()) return FILE_TYPE.RegularFile;
  if (st.isDirectory()) return FILE_TYPE.Directory;
  if (st.isSymbolicLink()) return FILE_TYPE.SymbolicLink;
  if (st.isBlockDevice()) return FILE_TYPE.BlockDevice;
  if (st.isCharacterDevice()) return FILE_TYPE.CharacterDevice;
  if (st.isFIFO()) return FILE_TYPE.Fifo;
  if (st.isSocket()) return FILE_TYPE.Socket;
  return FILE_TYPE.UnknownType;
};

const optMs = (d: Date): Option<number> => {
  const ms = d.getTime();
  return Number.isNaN(ms) ? none : some(ms);
};

export const infoOf = (st: Fs.BigIntStats): FileInfo => ({
  type_: fileTypeOf(st),
  mtime: optMs(st.mtime),
  atime: optMs(st.atime),
  birthtime: optMs(st.birthtime),
  dev: st.dev,
  ino: some(st.ino),
  mode: Number(st.mode) | 0,
  nlink: some(st.nlink),
  uid: some(Number(st.uid)),
  gid: some(Number(st.gid)),
  rdev: some(st.rdev),
  size: st.size,
  blksize: some(st.blksize),
  blocks: some(st.blocks),
});

const fsError =
  (method: string, path?: string | number, syscall?: string) =>
  (err: unknown) =>
    systemErrorFromNode(err, "FileSystem", method, path, syscall);

export const runFs = <A>(
  op: () => Promise<A>,
  method: string,
  path?: string | number,
  syscall?: string,
): unknown => foreignAsync(() => op(), fsError(method, path, syscall));

/** An open file owned by a scope; guarantees exact-once `handle.close()`. */
export class RtFile {
  readonly handle: FsPromises.FileHandle;
  readonly path: string;
  readonly append: boolean;
  pos = 0n;
  private closePromise: Promise<void> | undefined = undefined;

  constructor(handle: FsPromises.FileHandle, path: string, append: boolean) {
    this.handle = handle;
    this.path = path;
    this.append = append;
  }

  closeOnce(): Promise<void> {
    if (this.closePromise === undefined) {
      this.closePromise = this.handle.close();
    }
    return this.closePromise;
  }
}

export const fileOf = (value: unknown): RtFile => {
  if (value instanceof RtFile) return value;
  throw new TypeError("not an open File of this runtime");
};

const closeFileRun = (file: RtFile): unknown =>
  foreignAsync(() => file.closeOnce(), (err) => systemErrorFromNode(err, "FileSystem", "close", file.path, "close"));

export const makeTempDirPromise = async (o: TempDirectoryOptions): Promise<string> => {
  const dir = o.directory._tag === "Some" ? o.directory.value : nodeOs().tmpdir();
  const prefix = o.prefix._tag === "Some" ? o.prefix.value : "";
  // mkdtemp appends directly to its argument. join(dir, "") drops the separator.
  const path = nodePath();
  return nodeFsPromises().mkdtemp(path.join(dir || ".", prefix || path.sep));
};

export const makeTempFilePromise = async (
  o: TempFileOptions,
): Promise<{ readonly dir: string; readonly filePath: string }> => {
  const dir = await makeTempDirPromise(o);
  const rand = nodeCrypto().randomBytes(6).toString("hex");
  const suffix = o.suffix._tag === "Some" ? o.suffix.value : "";
  const filePath = nodePath().join(dir, rand + suffix);
  await nodeFsPromises().writeFile(filePath, "");
  return { dir, filePath };
};

const removePathFinalizer = (target: string): (() => unknown) => () =>
  foreignAsync(
    () => nodeFsPromises().rm(target, { recursive: true, force: true }),
    fsError("remove", target, "rm"),
  );

export function* makeTempDirScopedStep(o: TempDirectoryOptions): Run {
  const owner = currentOwner();
  if (owner === undefined) throw new Error("make_temp_directory_scoped requires a scope");
  const fiber = currentFiber();
  fiber.mask++;
  try {
    const dir = String(yield runFs(() => makeTempDirPromise(o), "makeTempDirectoryScoped", undefined, "mkdtemp"));
    addTo(owner, removePathFinalizer(dir), true);
    return dir;
  } finally {
    fiber.mask--;
  }
}

export function* makeTempFileScopedStep(o: TempFileOptions): Run {
  const owner = currentOwner();
  if (owner === undefined) throw new Error("make_temp_file_scoped requires a scope");
  const fiber = currentFiber();
  fiber.mask++;
  try {
    // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- promise resolves to { dir, filePath }
    const created = (yield runFs(() => makeTempFilePromise(o), "makeTempFileScoped", undefined, "mkdtemp")) as {
      readonly dir: string;
      readonly filePath: string;
    };
    addTo(owner, removePathFinalizer(created.dir), true);
    return created.filePath;
  } finally {
    fiber.mask--;
  }
}

export function* openFileStep(o: OpenOptions, path: string): Run {
  checkPaths("open", path);
  const owner = currentOwner();
  if (owner === undefined) throw new Error("FileSystem.open requires a scope");
  const flagStr = openFlagString(o.flag, "r");
  const mode = checkMode("open", optionalArg(o.mode));
  const flags = o.noFollow ? openFlagNumeric(flagStr, true) : flagStr;
  const append = flagStr.startsWith("a");
  const fiber = currentFiber();
  fiber.mask++;
  try {
    // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- promise resolves to FileHandle
    const handle = (yield runFs(
      () => nodeFsPromises().open(path, flags, mode),
      "open",
      path,
      "open",
    )) as FsPromises.FileHandle;
    const file = new RtFile(handle, path, append);
    addTo(owner, () => closeFileRun(file), true);
    return file;
  } finally {
    fiber.mask--;
  }
}

export const copyFilePromise = async (from: string, to: string): Promise<void> => {
  const fs = nodeFsPromises();
  if (from === to) {
    await fs.stat(from);
    return;
  }
  const srcStat = await fs.stat(from, { bigint: true });
  try {
    const dstStat = await fs.stat(to, { bigint: true });
    if (srcStat.dev === dstStat.dev && srcStat.ino === dstStat.ino && srcStat.ino !== 0n) {
      return;
    }
  } catch {
    // destination does not exist yet
  }
  await fs.copyFile(from, to);
};
