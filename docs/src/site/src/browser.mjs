import { mount } from "@flick-lang/runtime/browser";
import { promiseFacade } from "@flick-lang/runtime/rt";

export const container = (id) => {
  const value = document.getElementById(id);
  return value ? { _tag: "Some", value } : { _tag: "None" };
};

export const readModel = (connection) => connection.root.model;
export const send = (connection, msg) => connection.root.send(msg);

// The MVU host owns the model. This bridge owns only task lifetime and
// serializes cancellation of successive Latest requests from the same control.
export function listen(element, program, signal) {
  const connection = {};
  const app = program(connection);
  const perform = promiseFacade(app.perform, 1);
  const pending = new Map();
  let source;
  const capture = (event) => {
    source = event.target.closest("button,input,textarea,form") ?? event.target;
    queueMicrotask(() => { source = undefined; });
  };
  const names = ["click", "input", "submit"];
  for (const name of names) element.addEventListener(name, capture, true);
  const run = (command, key = source ?? command) => {
    const previous = pending.get(key);
    if (previous && !app.latest(command)) return;
    previous?.controller.abort();
    const controller = new AbortController();
    const job = { controller };
    pending.set(key, job);
    job.done = Promise.resolve(previous?.done)
      .then(() => controller.signal.aborted ? undefined : perform(command, { signal: controller.signal }))
      .catch(error => { if (!controller.signal.aborted) console.error(error); })
      .finally(() => { if (pending.get(key) === job) pending.delete(key); });
  };
  connection.root = mount(element, { ...app, record: () => () => log => log }, {
    project: app.project,
    validate: app.validate,
    hydrate: element.hasAttribute("data-flick-ssr") ? "markup" : false,
    onCommand: command => run(command),
  });
  run(app.boot, connection);
  return new Promise(resolve => {
    const close = () => {
      for (const name of names) element.removeEventListener(name, capture, true);
      connection.root.close();
      for (const job of pending.values()) job.controller.abort();
      Promise.allSettled([...pending.values()].map(job => job.done)).then(() => resolve());
    };
    if (signal.aborted) close();
    else signal.addEventListener("abort", close, { once: true });
  });
}
