// Runtime tests for #1082: Node/Web stream backpressure, bounded pulls,
// client-disconnect interruption of streamed HTTP bodies, and exact-once
// close when `Stream.read_file` is interrupted midway.
import assert from "node:assert/strict";
import * as fs from "node:fs/promises";
import * as net from "node:net";
import * as os from "node:os";
import * as path from "node:path";
import { Readable } from "node:stream";
import { describe, it } from "node:test";

import { none, some } from "../src/core/data.ts";
import { succeeded } from "../src/rt/cause.ts";
import { type RtFile, makeNodeFileSystemOps } from "../src/rt/effect/FileSystem.ts";
import { flickStream } from "../src/rt/effect/http/HttpServerResponse.ts";
import {
  type Run,
  Suspend,
  Under,
  asExit,
  awaitFiber,
  currentCtx,
  currentFiber,
  extend,
  fork,
} from "../src/rt/fiber.ts";
import { service } from "../src/rt/handle.ts";
import { ownedServer } from "../src/rt/http/node.ts";
import { fromNodeReadable } from "../src/rt/node/streams.ts";
import { Owner, addFinalizerExit, addTo, close, fiberSpawn, inside, withOwner } from "../src/rt/owner.ts";
import { DONE_UNIT, RtStream, asChunk, fromTransform, isStep, toPullScoped } from "../src/rt/stream/pull_core.ts";
import { flickReadFile } from "../src/rt/stream/stream_platform.ts";
import { runForEach } from "../src/rt/stream/stream_basic.ts";
import { root } from "./rt-support.ts";

const defaults = { status: none, statusText: none, headers: none, cookies: none, contentType: none };
const FILE_SYSTEM = service("FileSystem.FileSystem");

const sleepMs = (ms: number): Suspend =>
  new Suspend((resolve) => {
    const timer = setTimeout(() => resolve(undefined), ms);
    return () => clearTimeout(timer);
  });

const waitMs = (ms: number): Promise<void> => new Promise((r) => setTimeout(r, ms));

describe("rt Node stream bridges (#1082)", () => {
  it("endless stream body stops pulling once stalled client's socket buffer fills, stays flat for 2s, then resumes", async () => {
    const chunkBytes = new Uint8Array(64 * 1024).fill(65);
    const chunkList = Array.from(chunkBytes);
    let pulled = 0;

    const endless = new RtStream(
      fromTransform(() => () => {
        pulled++;
        return [chunkList];
      }),
    );

    const { promise: ready, resolve: markReady } = Promise.withResolvers<number>();
    const { promise: stopServer, resolve: doStop } = Promise.withResolvers<void>();

    const serverRun = root(() =>
      withOwner(function* (): Run {
        // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- ownedServer resolves to Server address
        const server = (yield ownedServer({ host: "127.0.0.1", port: 0, graceMillis: 500 }, () =>
          flickStream(endless, defaults),
        )) as { host: string; port: number };
        markReady(server.port);
        yield new Suspend((resolve) => {
          void stopServer.then(() => resolve(undefined));
          return undefined;
        });
        return undefined;
      }),
    );

    const port = await ready;
    const socket = net.connect({ host: "127.0.0.1", port });
    try {
      await new Promise<void>((resolve, reject) => {
        socket.once("connect", () => resolve());
        socket.once("error", reject);
      });
      socket.pause();
      socket.write("GET /stream HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n");

      // Wait until the stalled client's socket buffer fills and pulling settles.
      const fillDeadline = Date.now() + 2000;
      const waitSettled = async (lastPulled: number, stableSteps: number): Promise<void> => {
        if (Date.now() >= fillDeadline) return;
        await waitMs(100);
        if (pulled > 0 && pulled === lastPulled) {
          if (stableSteps + 1 >= 2) return;
          return waitSettled(pulled, stableSteps + 1);
        }
        return waitSettled(pulled, 0);
      };
      await waitSettled(-1, 0);
      assert.ok(pulled > 0, "stream should have pulled initial chunks into socket buffer");

      const stalledCount = pulled;
      await waitMs(2100);
      assert.equal(
        pulled,
        stalledCount,
        `pulled count must stay constant for 2s while client is stalled (was ${stalledCount}, became ${pulled})`,
      );

      // Resume reading on the client and verify pulls resume.
      let receivedBytes = 0;
      socket.on("data", (buf: Uint8Array) => {
        receivedBytes += buf.length;
      });
      socket.resume();
      await waitMs(250);
      assert.ok(receivedBytes > 0, "client should receive bytes after resuming");
      assert.ok(
        pulled > stalledCount,
        `pulled count must grow again when client reads (stalled=${stalledCount}, now=${pulled})`,
      );
    } finally {
      socket.destroy();
      doStop();
      await serverRun;
    }
  });

  it("paused-mode Readable source never holds more than one unpulled chunk", async () => {
    const chunkSize = 16;
    const totalChunks = 6;
    let reads = 0;
    const readable = new Readable({
      highWaterMark: chunkSize,
      read() {
        if (reads >= totalChunks) {
          this.push(null);
          return;
        }
        reads++;
        const n = reads;
        // Deliver each chunk asynchronously so Node does not coalesce two synchronous pushes.
        setImmediate(() => {
          this.push(Buffer.alloc(chunkSize, n));
        });
      },
    });

    const stream = fromNodeReadable(
      () => readable,
      (err) => err,
    );

    const exit = await root(function* (): Run {
      const scope = new Owner();
      const pull = toPullScoped(stream.ch, scope);
      assert.equal(reads, 0, "no reads before the first pull");

      let pulledBytes = 0;
      let pulledChunks = 0;
      for (;;) {
        const raw = pull();
        const item = isStep(raw) ? yield raw : raw;
        if (item === DONE_UNIT) break;
        const chunk = asChunk(item);
        assert.equal(chunk.length, 1);
        const bytes = asChunk(chunk[0]);
        pulledBytes += bytes.length;
        pulledChunks++;
        // Let any microtask/nextTick settle before checking unpulled buffer count.
        yield sleepMs(5);
        const unpulledBytes = reads * chunkSize - pulledBytes;
        assert.ok(
          unpulledBytes <= chunkSize,
          `source held more than 1 unpulled chunk: reads=${reads}, pulledChunks=${pulledChunks}, unpulledBytes=${unpulledBytes}`,
        );
      }
      assert.equal(pulledBytes, totalChunks * chunkSize);
      yield close(scope, succeeded(undefined));
      return undefined;
    });
    assert.equal(exit.cause, undefined);
  });

  it("client disconnecting mid-body interrupts the body stream and runs finalizers once", async () => {
    let finalizerRuns = 0;
    const { promise: finalized, resolve: markFinalized } = Promise.withResolvers<void>();

    const bodyStream = new RtStream(
      fromTransform((_up, scope) => {
        addTo(
          scope,
          () => {
            finalizerRuns++;
            markFinalized();
          },
          true,
        );
        let sentFirst = false;
        return () => {
          if (!sentFirst) {
            sentFirst = true;
            return [[104, 105]];
          }
          return new Suspend(() => undefined);
        };
      }),
    );

    const { promise: ready, resolve: markReady } = Promise.withResolvers<number>();
    const { promise: stopServer, resolve: doStop } = Promise.withResolvers<void>();

    const serverRun = root(() =>
      withOwner(function* (): Run {
        // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- ownedServer resolves to Server address
        const server = (yield ownedServer({ host: "127.0.0.1", port: 0, graceMillis: 500 }, () =>
          flickStream(bodyStream, defaults),
        )) as { host: string; port: number };
        markReady(server.port);
        yield new Suspend((resolve) => {
          void stopServer.then(() => resolve(undefined));
          return undefined;
        });
        return undefined;
      }),
    );

    const port = await ready;
    const socket = net.connect({ host: "127.0.0.1", port });
    try {
      await new Promise<void>((resolve, reject) => {
        socket.once("connect", () => resolve());
        socket.once("error", reject);
      });
      socket.write("GET /cut HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n");

      // Wait until the client receives the first chunk, then destroy the socket mid-body.
      await new Promise<void>((resolve) => {
        let received = "";
        socket.on("data", (chunk: Uint8Array) => {
          received += new TextDecoder().decode(chunk);
          if (received.includes("hi")) resolve();
        });
      });
      socket.destroy();

      await Promise.race([
        finalized,
        waitMs(2000).then(() => {
          throw new Error("timed out waiting for stream finalizer after client disconnect");
        }),
      ]);
      await waitMs(50);
      assert.equal(finalizerRuns, 1, "stream finalizer must run exactly once on client disconnect");
    } finally {
      socket.destroy();
      doStop();
      await serverRun;
    }
  });

  it("interrupting Stream.read_file midway closes the file handle exactly once", async () => {
    const dir = await fs.mkdtemp(path.join(os.tmpdir(), "flick-stream-readfile-"));
    const filePath = path.join(dir, "big.bin");
    try {
      await fs.writeFile(filePath, new Uint8Array(4096).fill(42));
      const baseOps = makeNodeFileSystemOps();
      let closeCalls = 0;
      let openedFile: RtFile | undefined;

      const instrumentedFs = {
        ...baseOps,
        open:
          (o: Parameters<typeof baseOps.open>[0]) =>
          (p: string) =>
            instrumentOpen(baseOps.open(o)(p), (file) => {
              openedFile = file;
              const realClose = file.handle.close.bind(file.handle);
              file.handle.close = () => {
                closeCalls++;
                return realClose();
              };
            }),
      };

      const exit = await root(function* (): Run {
        const ctx = extend(currentCtx(), FILE_SYSTEM, instrumentedFs);
        let chunksSeen = 0;
        const reader = fork(
          () =>
            new Under(ctx, () =>
              runForEach(() => {
                chunksSeen++;
                if (chunksSeen >= 2) return new Suspend(() => undefined);
                return undefined;
              })(flickReadFile({ offset: none, bytesToRead: none, chunkSize: some(16) }, filePath)),
            ),
          ctx,
        );

        // Wait until at least 2 chunks have been pulled and the fiber is suspended midway.
        for (let i = 0; i < 100; i++) {
          if (chunksSeen >= 2) break;
          yield sleepMs(10);
        }
        assert.ok(chunksSeen >= 2, "stream should have pulled chunks before interruption");
        reader.interrupt(currentFiber().id);
        const readerExit = asExit(yield awaitFiber(reader));
        assert.notEqual(readerExit.cause, undefined, "reader must end with interruption");
        return undefined;
      });
      assert.equal(exit.cause, undefined);
      assert.equal(closeCalls, 1, "FileHandle.close() must be called exactly once");
      assert.ok(openedFile !== undefined);
      let statFailed = false;
      try {
        await openedFile.handle.stat();
      } catch {
        statFailed = true;
      }
      assert.equal(statFailed, true, "underlying FileHandle must be closed");
    } finally {
      await fs.rm(dir, { recursive: true, force: true });
    }
  });

  it("interrupting a stream stops its child fibers before running LIFO finalizers and closes each scope once", async () => {
    const events: Array<string> = [];
    let scopeCloses = 0;
    let streamStarted = false;

    const stream = new RtStream(
      fromTransform((_upstream, owner) => {
        owner.closing.add(() => {
          scopeCloses++;
          return undefined;
        });
        let childReady = false;
        let emitted = false;
        return () =>
          inside(owner, function* (): Run {
            if (!emitted) {
              emitted = true;
              addFinalizerExit(() => {
                events.push("fin-1");
                return undefined;
              });
              addFinalizerExit(() => {
                events.push("fin-2");
                return undefined;
              });
              fiberSpawn(
                owner,
                () => undefined,
                function* (): Run {
                  try {
                    childReady = true;
                    yield new Suspend(() => undefined);
                  } finally {
                    events.push("child-stopped");
                  }
                  return undefined;
                },
              );
              for (let i = 0; i < 100; i++) {
                if (childReady) break;
                yield sleepMs(1);
              }
              assert.equal(childReady, true, "child fiber should have started");
              streamStarted = true;
              return asChunk([1]);
            }
            yield new Suspend(() => undefined);
            return DONE_UNIT;
          });
      }),
    );

    const exit = await root(function* (): Run {
      const runner = fork(() => runForEach(() => undefined)(stream), currentCtx());
      for (let i = 0; i < 100; i++) {
        if (streamStarted) break;
        yield sleepMs(5);
      }
      assert.equal(streamStarted, true, "stream should have started its child fiber");
      runner.interrupt(currentFiber().id);
      const runnerExit = asExit(yield awaitFiber(runner));
      assert.notEqual(runnerExit.cause, undefined, "stream runner should end interrupted");
      return undefined;
    });

    assert.equal(exit.cause, undefined);
    assert.deepEqual(events, ["child-stopped", "fin-2", "fin-1"]);
    assert.equal(scopeCloses, 1, "stream owner scope must close exactly once");
  });
});

function* instrumentOpen(runOpen: Run, onOpened: (file: RtFile) => void): Run {
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- openFileStep resolves to RtFile
  const file = (yield runOpen) as RtFile;
  onOpened(file);
  return file;
}
