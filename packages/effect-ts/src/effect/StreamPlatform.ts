// The platform's streams: Effect's `PlatformError` becomes the Flick error,
// which the Flick operations already fail with.
import { type ByteSize, Effect, FileSystem, Option, PlatformError, Stdio, Stream } from "effect";

import type { Data } from "../data.ts";
import { service } from "../effects.ts";
import { isNodeFileSystem } from "@flick-lang/runtime/rt/effect/FileSystem";
import { isNodeStdio } from "@flick-lang/runtime/rt/effect/Stdio";
import { nodeModule } from "../host.ts";
import { constructorName, tag } from "@flick-lang/runtime/tags";
import { effectFileSystem, info, nativeFileSystem } from "./FileSystem.ts";
import { toFlick } from "./PlatformError.ts";
import { nativeStdio } from "./Stdio.ts";

const fromBytes = <E, R>(self: Stream.Stream<Uint8Array, E, R>): Stream.Stream<ReadonlyArray<number>, E, R> =>
  Stream.map(self, (bytes) => Array.from(bytes));

const isPlatform = (e: unknown): e is PlatformError.PlatformError | PlatformError.BadArgument =>
  PlatformError.isPlatformError(e) || e instanceof PlatformError.BadArgument;

const flickErrors = <A, E, R>(self: Stream.Stream<A, E, R>) =>
  Stream.mapError(self, (e) => (isPlatform(e) ? toFlick(e) : e));

const notFound = (module: string, method: string, path: string) =>
  toFlick(
    PlatformError.systemError({
      _tag: "NotFound",
      module,
      method,
      description: "the implementation of the service has no native streams",
      pathOrDescriptor: path,
    }),
  );

const FlickFileSystem = /*#__PURE__*/ service("FileSystem.FileSystem");
const FlickStdio = /*#__PURE__*/ service("Stdio.Stdio");

const watchTag = (name: string): string => tag(`Stream.Platform.WatchEvent.${name}`);

const toFlickEvent = (event: FileSystem.WatchEvent): Data => ({ _tag: watchTag(event._tag), _0: event.path });

const watchNames: Readonly<Record<string, FileSystem.WatchEvent["_tag"]>> = {
  Create: "Create",
  Update: "Update",
  Remove: "Remove",
};

const toEffectEvent = (event: Data): FileSystem.WatchEvent => ({
  _tag: watchNames[constructorName(event._tag)] ?? "Update",
  path: String(event["_0"]),
});

type FlickStream = Stream.Stream<Data, unknown>;

const watched = (path: string, recursive: boolean, backend: Option.Option<FileSystem.WatchBackend["Service"]>) =>
  Stream.unwrap(
    Effect.flatMap(Effect.service(FlickFileSystem), (flick) => {
      const existing = nativeFileSystem(flick);
      const getFs: Effect.Effect<FileSystem.FileSystem | undefined> =
        existing !== undefined
          ? Effect.succeed(existing)
          : isNodeFileSystem(flick)
            ? Effect.provide(
                Effect.service(FileSystem.FileSystem),
                nodeModule("@effect/platform-node/NodeFileSystem").layer,
              )
            : Effect.succeed(undefined);
      return Effect.map(getFs, (fs) => {
        if (fs === undefined) return Stream.fail(notFound("FileSystem", "watch", path));
        const events = fs.watch(path, { recursive });
        const provided = Option.isSome(backend)
          ? Stream.provideService(events, FileSystem.WatchBackend, backend.value)
          : events;
        return Stream.map(flickErrors(provided), toFlickEvent);
      });
    }),
  );

export const flickWatch = (options: { readonly recursive: boolean }, path: string) =>
  watched(path, options.recursive, Option.none());

export const flickWatchWith = (
  backend: (path: string, stat: ReturnType<typeof info>) => Option.Option<FlickStream>,
  options: { readonly recursive: boolean },
  path: string,
) =>
  watched(
    path,
    options.recursive,
    Option.some({
      register: (at: string, stat: FileSystem.File.Info) =>
        Option.map(backend(at, info(stat)), (events) =>
          // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the backend fails with the Flick form of `PlatformError`, which `watch` passes on and `flickErrors` keeps
          Stream.map(events, toEffectEvent) as Stream.Stream<FileSystem.WatchEvent, PlatformError.PlatformError>,
        ),
    }),
  );

export const flickReadFile = (
  options: {
    readonly offset: Option.Option<ByteSize.ByteSize>;
    readonly bytesToRead: Option.Option<ByteSize.ByteSize>;
    readonly chunkSize: Option.Option<number>;
  },
  path: string,
) =>
  Stream.unwrap(
    Effect.map(effectFileSystem, (fs) =>
      fromBytes(
        flickErrors(
          FileSystem.make(fs).stream(path, {
            offset: Option.getOrUndefined(options.offset),
            bytesToRead: Option.getOrUndefined(options.bytesToRead),
            chunkSize: Option.getOrUndefined(options.chunkSize),
          }),
        ),
      ),
    ),
  );

export const flickStdin = /*#__PURE__*/ Stream.unwrap(
  Effect.flatMap(Effect.service(FlickStdio), (flick) => {
    const existing = nativeStdio(flick);
    if (existing !== undefined) return Effect.succeed(fromBytes(flickErrors(existing.stdin)));
    if (isNodeStdio(flick)) {
      return Effect.map(
        Effect.provide(
          Effect.service(Stdio.Stdio),
          nodeModule("@effect/platform-node/NodeStdio").layer,
        ),
        (stdio) => fromBytes(flickErrors(stdio.stdin)),
      );
    }
    return Effect.succeed(Stream.fail(notFound("Stdio", "stdin", "stdin")));
  }),
);
