// Two runs of one JavaScript program in one process, each in a worker. Both
// hold the static area of Instances.fl at once, so neither sees what the other
// wrote; a run that is stopped with the area in its hands leaves nothing to
// the next.
import assert from "node:assert/strict";
import { once } from "node:events";
import { Worker } from "node:worker_threads";

async function start(file) {
  const worker = new Worker(file, { stdout: true });
  const run = { worker, ended: false };
  const exit = once(worker, "exit").then(() => { run.ended = true; });
  const [line] = await Promise.race([once(worker.stdout.setEncoding("utf8"), "data"), exit.then(() => ["ended"])]);
  return Object.assign(run, { line: line.trim() });
}

/** The first line of each run: the first, one beside it, and a restart of the first. */
export async function instances(file) {
  const first = await start(file);
  const second = await start(file);
  assert.deepEqual([first.ended, second.ended], [false, false], "both runs hold the area at once");
  await first.worker.terminate();
  const again = await start(file);
  assert.equal(second.ended, false);
  await Promise.all([second, again].map(it => it.worker.terminate()));
  return [first, second, again].map(it => it.line);
}
