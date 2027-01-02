import { JSDOM } from "jsdom";
import { mount } from "@flick-lang/runtime/browser";
import { connect } from "@flick-lang/runtime/browser/history";

export async function exercise({ app, project, validate, request, perform, visit, load, serve, next }) {
  const lines = [];
  const errors = [];
  let runs = 0;
  async function open(path, navigate) {
    const [count, body] = serve(path);
    runs += count;
    const url = "http://localhost" + path;
    lines.push(url + " served, loads " + runs);
    const { window } = new JSDOM("<!doctype html><body>" + body + "</body>", { url });
    const container = window.document.querySelector("[data-ui-root]");
    const first = container.firstChild;
    const root = mount(container, app, {
      project, validate, hydrate: true,
      onError: ({ error }) => errors.push(error.message),
      onCommand(command) {
        runs++;
        root.send(load(command));
      },
    });
    if (container.firstChild !== first) throw new Error("hydration replaced the server node");
    const history = connect(container, { request, perform, onRoute: location => root.send(visit(location)) });
    const state = () => container.textContent + ", loads " + runs;
    const show = () => lines.push(window.location.pathname + ": " + state());
    lines.push("hydrated: " + state());
    if (navigate) {
      history.run(next);
      show();
      for (const direction of ["back", "forward"]) {
        const changed = new Promise(resolve => window.addEventListener("popstate", resolve, { once: true }));
        window.history[direction]();
        await changed;
        show();
      }
    }
    history.close();
    root.close();
    if (container.childNodes.length) throw new Error("root not released");
    window.close();
  }
  await open("/user/42", true);
  await open("/user/404", false);
  lines.push("complaints: [" + errors.join(", ") + "]");
  return lines.join("\n");
}
