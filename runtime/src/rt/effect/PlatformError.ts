// `PlatformError.PlatformError` constructors and Node.js errno mapping for
// Flick's own runtime services (`Path`, `Stdio`, `Terminal`, `FileSystem`,
// `ChildProcess`).
import { type Option, none, some } from "../../core/data.ts";
import { tag } from "../../tags.ts";

export type SystemErrorTag =
  | "AlreadyExists"
  | "BadResource"
  | "Busy"
  | "InvalidData"
  | "NotFound"
  | "PermissionDenied"
  | "TimedOut"
  | "UnexpectedEof"
  | "UnknownError"
  | "WouldBlock"
  | "WriteZero";

export interface FlickPlatformError {
  readonly _tag: string;
  readonly _0: {
    readonly _tag: string;
    readonly _0: Readonly<Record<string, unknown>>;
  };
}

const ERROR = /*#__PURE__*/ tag("PlatformError.PlatformError.PlatformError");
const BAD = /*#__PURE__*/ tag("PlatformError.Reason.Bad");
const SYSTEM = /*#__PURE__*/ tag("PlatformError.Reason.System");

const TAGS: Readonly<Record<SystemErrorTag, Readonly<{ _tag: string }>>> = {
  AlreadyExists: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("PlatformError.SystemErrorTag.AlreadyExists") }),
  BadResource: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("PlatformError.SystemErrorTag.BadResource") }),
  Busy: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("PlatformError.SystemErrorTag.Busy") }),
  InvalidData: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("PlatformError.SystemErrorTag.InvalidData") }),
  NotFound: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("PlatformError.SystemErrorTag.NotFound") }),
  PermissionDenied: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("PlatformError.SystemErrorTag.PermissionDenied") }),
  TimedOut: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("PlatformError.SystemErrorTag.TimedOut") }),
  UnexpectedEof: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("PlatformError.SystemErrorTag.UnexpectedEof") }),
  UnknownError: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("PlatformError.SystemErrorTag.UnknownError") }),
  WouldBlock: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("PlatformError.SystemErrorTag.WouldBlock") }),
  WriteZero: /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("PlatformError.SystemErrorTag.WriteZero") }),
};

const optText = (value: string | number | undefined): Option<string> =>
  value === undefined ? none : some(String(value));

export const badArgument = (
  module_: string,
  method: string,
  description?: string,
): FlickPlatformError => ({
  _tag: ERROR,
  _0: {
    _tag: BAD,
    _0: { module_, method, description: optText(description) },
  },
});

export const systemError = (
  errorTag: SystemErrorTag,
  module_: string,
  method: string,
  options?: {
    readonly description?: string | undefined;
    readonly syscall?: string | undefined;
    readonly pathOrDescriptor?: string | number | undefined;
  },
): FlickPlatformError => ({
  _tag: ERROR,
  _0: {
    _tag: SYSTEM,
    _0: {
      tag: TAGS[errorTag],
      module_,
      method,
      description: optText(options?.description),
      syscall: optText(options?.syscall),
      pathOrDescriptor: optText(options?.pathOrDescriptor),
    },
  },
});

export const isPlatformError = (value: unknown): value is FlickPlatformError =>
  typeof value === "object" && value !== null && Reflect.get(value, "_tag") === ERROR;

/** Maps a Node.js errno code string to `PlatformError.SystemErrorTag`. */
export const systemTagOfCode = (code: string | undefined): SystemErrorTag => {
  switch (code) {
    case "ENOENT":
      return "NotFound";
    case "EACCES":
      return "PermissionDenied";
    case "EEXIST":
      return "AlreadyExists";
    case "EISDIR":
    case "ENOTDIR":
    case "ELOOP":
    case "EBADF":
      return "BadResource";
    case "EBUSY":
      return "Busy";
    case "ETIMEDOUT":
      return "TimedOut";
    case "EWOULDBLOCK":
    case "EAGAIN":
      return "WouldBlock";
    default:
      return "UnknownError";
  }
};

export const systemErrorFromNode = (
  err: unknown,
  module_: string,
  method: string,
  pathOrDescriptor?: string | number,
  fallbackSyscall?: string,
): FlickPlatformError => {
  if (isPlatformError(err)) return err;
  const obj = typeof err === "object" && err !== null ? err : undefined;
  const code = obj !== undefined && typeof Reflect.get(obj, "code") === "string" ? String(Reflect.get(obj, "code")) : undefined;
  const syscall =
    obj !== undefined && typeof Reflect.get(obj, "syscall") === "string"
      ? String(Reflect.get(obj, "syscall"))
      : fallbackSyscall;
  const path =
    pathOrDescriptor ??
    (obj !== undefined && typeof Reflect.get(obj, "path") === "string" ? String(Reflect.get(obj, "path")) : undefined);
  const message = err instanceof Error ? err.message : typeof err === "string" ? err : undefined;
  return systemError(systemTagOfCode(code), module_, method, {
    description: message,
    syscall,
    pathOrDescriptor: path,
  });
};
