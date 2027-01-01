// The program that `flick run --target vm --attach` started, under the control
// of the statechart panel: it stops at the steps of a machine.
const crypto = require("node:crypto");
const fs = require("node:fs");
const { setTimeout: sleep } = require("node:timers/promises");
const { ReplConnection, parseTcpAddr } = require("./repl-protocol.js");

const STOP_POLL_MS = 20;
const PAUSED_POLL_MS = 500;
// the program ended while it was controlled
const PROGRAM_ENDED = -32012;

/** Reads the address as the program prints it, whole or only its URI. */
function endpointOf(address, tokenFile) {
  const [, uri, printed] = /^(?:\[flick-attach\] listening on )?(.*?)(?: \(token file: (.+)\))?$/.exec(address.trim());
  if (uri === "") throw new Error("write the address that `flick run --attach` prints");
  const unix = uri.startsWith("unix://") ? uri.slice("unix://".length) : uri;
  if (unix.startsWith("/")) return { target: { path: unix } };
  const file = tokenFile.trim() || printed;
  if (!file) throw new Error("a TCP address needs the token file that the program prints with it");
  const token = fs.readFileSync(file, "utf8").trim();
  // the address may be anybody's: no other file is sent there
  if (!/^[0-9a-f]{64}$/.test(token)) throw new Error(`\`${file}\` holds no token of an attached program`);
  return { target: parseTcpAddr(uri.replace(/^tcp:\/\//, "")), token };
}

/**
 * One program at a time. Each answer is what the page reads: where the program stopped, or that it ended.
 * `onLost` is told why a program that had stopped runs on without its reader.
 */
function createAttachControl(onLost = () => undefined) {
  let session;

  /** A program whose controller leaves runs on without breakpoints. */
  function leave(own = session) {
    if (session === own) session = undefined;
    void own?.connection.close();
  }

  const command = (own, name) => own.connection.request("debug/command", { command: name });

  /** Connects to the program and has it stop at each step of the machine of `module`. */
  async function claim(own, { module, source, address, key }) {
    const { target, token } = endpointOf(address, key);
    await own.connection.open(target, token);
    const { machines } = await own.connection.request("debug/claim");
    const machine = machines.find((one) => one.module === module);
    if (!machine) throw new Error(`the program has no machine of ${module} to stop at`);
    own.same = machine.source?.digest === crypto.createHash("sha256").update(source, "utf8").digest("hex");
    own.in_file = own.same || /^module\s+([\w.]+)/m.exec(source)?.[1] === module;
    await command(own, { Break: { Machine: { module, refused: false } } });
    own.claimed = true;
    if (own.pausing) await command(own, "Pause");
  }

  async function stop(own) {
    for (;;) {
      if (own.failed) throw own.failed;
      const { state } = await own.connection.request("debug/state");
      const { Paused: paused } = state;
      if (paused) {
        return { at: "stopped", step: paused.step ?? undefined, why: paused.step ? "" : paused.report, same: own.same, in_file: own.in_file };
      }
      await sleep(STOP_POLL_MS);
    }
  }

  /** The program tells once why it took the control back, whoever asks. */
  async function watch(own, stopped) {
    while (own.stopped === stopped) {
      await sleep(PAUSED_POLL_MS, undefined, { ref: false });
      if (session !== own || own.stopped !== stopped) return;
      await own.connection.request("debug/state").catch((error) => { own.failed ??= error; });
      if (!own.failed || session !== own || own.stopped !== stopped) continue;
      leave(own);
      onLost(own.failed.message);
      return;
    }
  }

  async function drive(asked) {
    if (asked.what === "leave") return leave();
    if (asked.what === "start") {
      leave();
      session = { connection: new ReplConnection(), same: false, in_file: true, claimed: false, pausing: false };
    }
    const own = session;
    if (own === undefined) throw new Error("the program is not controlled any more");
    if (asked.what === "pause") {
      // the answer to the question before tells that it stopped, or why not
      if (own.claimed) await command(own, "Pause").catch((error) => { own.failed ??= error; });
      else own.pausing = true;
      return undefined;
    }
    own.stopped = undefined;
    try {
      await (asked.what === "start" ? claim(own, asked) : command(own, { Resume: "Continue" }));
      own.stopped = await stop(own);
      void watch(own, own.stopped);
      return own.stopped;
    } catch (thrown) {
      const error = own.failed ?? thrown;
      const cut = own.claimed && own.connection.closed;
      leave(own);
      if (error.code === PROGRAM_ENDED) return { at: "ended" };
      throw cut ? new Error("the connection to the program is lost: it ended, or runs on without stops") : error;
    }
  }

  return { drive, leave: () => leave() };
}

module.exports = { createAttachControl, endpointOf };
