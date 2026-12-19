// Runtime tests for #1084: Node services (`ChildProcess`, `FileSystem`,
// `Path`, `Stdio`, `Terminal`) and `Http.FetchClient` on Flick's own runtime.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs/promises";
import * as os from "node:os";
import * as path from "node:path";
import { describe, it } from "node:test";
import { pathToFileURL } from "node:url";

import { none, some } from "../src/core/data.ts";
import {
  flickIsRunning,
  flickKill,
  flickMake,
  flickOutputString,
  flickPid,
  flickSpawn,
  flickStdout,
} from "../src/rt/effect/ChildProcess.ts";
import {
  type RtFile,
  flickReadAlloc,
  flickWriteAll,
  makeNodeFileSystemOps,
} from "../src/rt/effect/FileSystem.ts";
import { flickExecute } from "../src/rt/effect/http/HttpClient.ts";
import { get as httpGet } from "../src/rt/effect/http/HttpClientRequest.ts";
import { type ClientResponse, flickStatus, flickStream, flickText } from "../src/rt/effect/http/HttpClientResponse.ts";
import { fetchClient } from "../src/rt/effect/http/FetchHttpClient.ts";
import { ownedServer } from "../src/rt/http/node.ts";
import { bodyText, makeResponse } from "../src/rt/http/model.ts";
import { runCollect } from "../src/rt/stream/stream_core.ts";
import { type Run, Suspend, asExit, awaitFiber, currentCtx, currentFiber, fork } from "../src/rt/fiber.ts";
import { withOwner } from "../src/rt/owner.ts";
import { root } from "./rt-support.ts";

const sleepMs = (ms: number): Suspend =>
  new Suspend((resolve) => {
    const timer = setTimeout(() => resolve(undefined), ms);
    return () => clearTimeout(timer);
  });

const readPidFile = (filePath: string): Suspend =>
  new Suspend((resolve) => {
    void fs
      .readFile(filePath, "utf8")
      .then((raw) => resolve(raw.trim()))
      .catch(() => resolve(""));
    return undefined;
  });

const isPidAlive = (pid: number): boolean => {
  try {
    process.kill(pid, 0);
    return true;
  } catch (err) {
    const code: unknown = typeof err === "object" && err !== null ? Reflect.get(err, "code") : undefined;
    return code === "EPERM";
  }
};

describe("rt Node services (#1084)", () => {
  it("closing a scope while child and grandchild run ends both, signals group once, and reports is_running false", async () => {
    if (process.platform === "win32") return;

    const dir = await fs.mkdtemp(path.join(os.tmpdir(), "flick-proc-test-"));
    const childPidFile = path.join(dir, "grandchild.pid");
    try {
      const origKill = process.kill.bind(process);
      const groupSignals: Array<{ pid: number; signal: string | number | undefined }> = [];
      let spawnedPid = 0;

      // Wrap process.kill to count non-probe signals delivered to the child's process group.
      process.kill = (pid: number, signal?: string | number): true => {
        if (spawnedPid > 0 && pid === -spawnedPid && signal !== 0) {
          groupSignals.push({ pid, signal });
        }
        return origKill(pid, signal);
      };

      let handleRef: unknown;
      let grandchildPid = 0;

      try {
        const exit = await root(() =>
          withOwner(function* (): Run {
            // Spawn a shell that spawns a sleeping grandchild, records its PID, and waits.
            const script = `sleep 30 & echo $! > "${childPidFile}"; wait`;
            const handle: unknown = yield flickSpawn(flickMake("sh", ["-c", script]));
            handleRef = handle;
            spawnedPid = flickPid(handle);

            // Wait until the grandchild PID file is written and non-empty.
            for (let i = 0; i < 100; i++) {
              const raw = String(yield readPidFile(childPidFile));
              if (raw !== "") {
                grandchildPid = Number.parseInt(raw, 10);
                break;
              }
              yield sleepMs(10);
            }
            assert.ok(grandchildPid > 0, "grandchild must have started");
            assert.equal(flickIsRunning(handle), true);
            assert.equal(isPidAlive(grandchildPid), true);
            return undefined;
          }),
        );
        assert.equal(exit.cause, undefined);
      } finally {
        process.kill = origKill;
      }

      assert.equal(flickIsRunning(handleRef), false);
      assert.equal(isPidAlive(spawnedPid), false, "child must have exited");
      assert.equal(isPidAlive(grandchildPid), false, "grandchild must have exited");
      assert.equal(
        groupSignals.length,
        1,
        `expected process group to be signalled once, got: ${JSON.stringify(groupSignals)}`,
      );
      assert.equal(groupSignals[0]?.signal, "SIGTERM");
    } finally {
      await fs.rm(dir, { recursive: true, force: true });
    }
  });

  it("explicit ChildProcess.kill signals group once and scope close does not signal again", async () => {
    if (process.platform === "win32") return;

    const origKill = process.kill.bind(process);
    const groupSignals: Array<string | number | undefined> = [];
    let spawnedPid = 0;

    process.kill = (pid: number, signal?: string | number): true => {
      if (spawnedPid > 0 && pid === -spawnedPid && signal !== 0) {
        groupSignals.push(signal);
      }
      return origKill(pid, signal);
    };

    try {
      const exit = await root(() =>
        withOwner(function* (): Run {
          const handle: unknown = yield flickSpawn(flickMake("sh", ["-c", "sleep 30"]));
          spawnedPid = flickPid(handle);
          yield flickKill(handle);
          assert.equal(flickIsRunning(handle), false);
          return undefined;
        }),
      );
      assert.equal(exit.cause, undefined);
    } finally {
      process.kill = origKill;
    }

    assert.equal(groupSignals.length, 1);
  });

  it("keeps prefixless temporary files and directories inside a parent ending in X without stderr warnings", async () => {
    const base = await fs.mkdtemp(path.join(os.tmpdir(), "flick-fs-"));
    try {
      // If the parent becomes the mkdtemp prefix, a trailing X also triggers a Node warning.
      const parent = path.join(base, "parentX");
      await fs.mkdir(parent);
      const ops = makeNodeFileSystemOps();
      const exit = await root(() =>
        withOwner(function* (): Run {
          const file = String(yield ops.make_temp_file_scoped({ directory: some(parent), prefix: none, suffix: none }));
          const dir = String(yield ops.make_temp_directory_scoped({ directory: some(parent), prefix: some("") }));
          const dirNone = String(yield ops.make_temp_directory_scoped({ directory: some(parent), prefix: none }));
          return [path.dirname(path.dirname(file)), path.dirname(dir), path.dirname(dirNone)];
        }),
      );
      assert.equal(exit.cause, undefined);
      assert.deepEqual(exit.value, [parent, parent, parent]);
      assert.deepEqual(await fs.readdir(parent), []);

      // Run in a fresh Node child process so Node's once-per-process mkdtemp warning
      // would show up on stderr if the template ended with X.
      const fsHelpersUrl = pathToFileURL(path.resolve(import.meta.dirname, "../dist/rt/node/fs_helpers.js")).href;
      const script = [
        `import { rm } from "node:fs/promises";`,
        `import { makeTempDirPromise, makeTempFilePromise } from ${JSON.stringify(fsHelpersUrl)};`,
        `const parent = ${JSON.stringify(parent)};`,
        `const some = (value) => ({ _tag: "Some", value });`,
        `const none = { _tag: "None" };`,
        `const d1 = await makeTempDirPromise({ directory: some(parent), prefix: none });`,
        `const d2 = await makeTempDirPromise({ directory: some(parent), prefix: some("") });`,
        `const f1 = await makeTempFilePromise({ directory: some(parent), prefix: none, suffix: none });`,
        `await rm(d1, { recursive: true, force: true });`,
        `await rm(d2, { recursive: true, force: true });`,
        `await rm(f1.dir, { recursive: true, force: true });`,
      ].join("\n");
      const child = spawnSync(process.execPath, ["--input-type=module", "-e", script], {
        encoding: "utf8",
      });
      assert.equal(child.status, 0, child.stderr);
      assert.equal(child.stderr, "");
    } finally {
      await fs.rm(base, { recursive: true, force: true });
    }
  });

  it("interrupting read_alloc on an open File closes the FileHandle exactly once with no leaked handle", async () => {
    const dir = await fs.mkdtemp(path.join(os.tmpdir(), "flick-fs-interrupt-"));
    const filePath = path.join(dir, "sample.bin");
    try {
      const ops = makeNodeFileSystemOps();
      let closeCalls = 0;
      let openedFile: RtFile | undefined;

      const exit = await root(function* (): Run {
        const reader = fork(
          () =>
            withOwner(function* (): Run {
              // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- ops.open resolves to RtFile
              const file = (yield ops.open({
                flag: some({ _tag: "FileSystem.OpenFlag.WriteRead" }),
                mode: none,
                noFollow: false,
              })(filePath)) as RtFile;
              openedFile = file;
              yield flickWriteAll([1, 2, 3, 4, 5, 6, 7, 8], file);

              // Instrument handle.close and simulate an in-flight read suspended while interrupted.
              const realClose = file.handle.close.bind(file.handle);
              file.handle.close = () => {
                closeCalls++;
                return realClose();
              };
              const realRead = file.handle.read.bind(file.handle);
              const delayedRead = (...args: Array<unknown>): Promise<unknown> =>
                new Promise((resolve, reject) => {
                  const timer = setTimeout(() => {
                    void Promise.resolve(Reflect.apply(realRead, file.handle, args)).then(resolve, reject);
                  }, 500);
                  timer.unref();
                });
              Reflect.set(file.handle, "read", delayedRead);

              yield flickReadAlloc(4, some(0n), file);
              return undefined;
            }),
          currentCtx(),
        );

        // Give the reader fiber a moment to enter the suspended read_alloc, then interrupt it.
        yield sleepMs(30);
        reader.interrupt(currentFiber().id);
        const readerExit = asExit(yield awaitFiber(reader));
        assert.notEqual(readerExit.cause, undefined, "reader fiber should end with interruption");
        return undefined;
      });
      assert.equal(exit.cause, undefined);

      assert.equal(closeCalls, 1, "FileHandle.close() must be called exactly once");
      assert.ok(openedFile !== undefined);
      // Verify the underlying OS file descriptor is genuinely closed (EBADF / closed FileHandle).
      let statFailed = false;
      try {
        await openedFile.handle.stat();
      } catch {
        statFailed = true;
      }
      assert.equal(statFailed, true, "no FileHandle should remain open after scope exit");
    } finally {
      await fs.rm(dir, { recursive: true, force: true });
    }
  });

  it("FetchHttpClient talks to rt HttpServer and streams response bodies", async () => {
    const exit = await root(() =>
      withOwner(function* (): Run {
        // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- ownedServer resolves to Server address
        const server = (yield ownedServer({ host: "127.0.0.1", port: 0, graceMillis: 1000 }, () =>
          makeResponse({ status: 200, body: bodyText("hello from rt") }),
        )) as { host: string; port: number };
        const url = `http://127.0.0.1:${server.port}/ping`;

        // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- flickExecute resolves to ClientResponse
        const res1 = (yield flickExecute(fetchClient, httpGet(url))) as ClientResponse;
        assert.equal(flickStatus(res1), 200);
        assert.equal(yield flickText(res1), "hello from rt");

        // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- flickExecute resolves to ClientResponse
        const res2 = (yield flickExecute(fetchClient, httpGet(url))) as ClientResponse;
        // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- runCollect over byte stream resolves to chunk list
        const chunks = (yield runCollect(flickStream(res2))) as ReadonlyArray<ReadonlyArray<number>>;
        const flat = chunks.flat();
        assert.equal(new TextDecoder().decode(Uint8Array.from(flat)), "hello from rt");
        return undefined;
      }),
    );
    assert.equal(exit.cause, undefined);
  });

  it("ChildProcess stdout stream and output_string read piped output cleanly", async () => {
    if (process.platform === "win32") return;
    const exit = await root(() =>
      withOwner(function* (): Run {
        const p1: unknown = yield flickSpawn(flickMake("sh", ["-c", "printf 'abc'"]));
        const out: unknown = yield flickOutputString(p1);
        assert.equal(out, "abc");

        const p2: unknown = yield flickSpawn(flickMake("sh", ["-c", "printf 'xyz'"]));
        // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- runCollect over byte stream resolves to chunk list
        const chunks = (yield runCollect(flickStdout(p2))) as ReadonlyArray<ReadonlyArray<number>>;
        assert.equal(new TextDecoder().decode(Uint8Array.from(chunks.flat())), "xyz");
        return undefined;
      }),
    );
    assert.equal(exit.cause, undefined);
  });
});
