import { JSDOM } from "jsdom";
import { mount } from "@flick-lang/runtime/browser";
import { streamRoot } from "@flick-lang/runtime/browser/server";

export async function exercise({ app, project, validate, state, markup, execute, start, refresh }) {
  const [shell, commands] = app.update(app.init)(start);
  let runs = 0;
  const load = command => {
    runs++;
    return execute(command);
  };
  const pending = commands.map(command => Promise.resolve(load(command)));
  const chunks = [...streamRoot({ state, markup }, app, "page", shell)];
  const lines = [
    "fallback and markup: " + (chunks.length === 2 && chunks[1].includes("count 5 waiting")),
    "server runs: " + runs,
  ];
  const { window } = new JSDOM("<!doctype html><body>" + chunks.join("") + "</body>");
  const container = window.document.querySelector("[data-ui-root]");
  const errors = [];
  const root = mount(container, app, {
    project, validate, hydrate: true,
    onError: ({ error }) => errors.push(error.message),
    onCommand(command) { root.send(load(command)); },
  });
  lines.push(container.textContent);
  let model = shell;
  for (const result of await Promise.all(pending)) [model] = app.update(model)(result);
  const chunk = app.encode("page")(model).success;
  if (!root.applyChunk(chunk)) throw new Error("state chunk rejected");
  lines.push(container.textContent, "hydrated runs: " + runs);
  root.send(refresh);
  lines.push("task runs: " + runs);
  root.close();
  lines.push("accepted after close: " + root.applyChunk(chunk));
  lines.push("complaints: [" + errors.join(", ") + "]");
  window.close();
  return lines.join("\n");
}
