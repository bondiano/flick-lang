// Each fixture owns a separate document. All interactions go through the
// runtime's delegated listeners, including field changes and post-close clicks.
import { JSDOM } from "jsdom";
import { mount } from "@flick-lang/runtime/browser";

function open({ app, project, validate, server, url }, onCommand) {
  const { window } = new JSDOM("<!doctype html><body>" + (server ?? '<div data-ui-root="app"></div>') + "</body>", { url });
  const container = window.document.querySelector("[data-ui-root]");
  const first = container.firstChild;
  const errors = [];
  const root = mount(container, app, {
    project, validate, hydrate: !!server, onCommand,
    onError: ({ error }) => errors.push(error.message),
  });
  if (server && first !== container.firstChild) throw new Error("server node was replaced");
  return { window, container, root, errors };
}

export function counter(harness) {
  const lines = [];
  const { root, container, window } = open(harness, reason => lines.push("supervisor: " + reason));
  const [increment, refuse] = container.querySelectorAll("button");
  lines.push(container.textContent);
  increment.click();
  increment.click();
  lines.push(container.textContent);
  refuse.click();
  lines.push(container.innerHTML);
  root.close();
  increment.click();
  lines.push("after the scope: [" + container.textContent + "]");
  // Project the same portable view into a second, text-only renderer.
  const render = harness.project({ text: value => value, element: spec => spec.children.join("") });
  lines.push("custom: " + render(harness.app.view(7)).join(""));
  window.close();
  return lines.join("\n");
}

export function element(harness) {
  const lines = [];
  const { root, container, window } = open(harness, id => {
    const target = container.querySelector("#" + id);
    if (target) target.focus();
    else lines.push("detached");
  });
  const [focus, lost] = container.querySelectorAll("button");
  const label = container.querySelector("text");
  lines.push(label.namespaceURI + " " + label.textContent);
  const focused = () => window.document.activeElement.localName;
  lines.push(focused());
  focus.click();
  lines.push(focused());
  lost.click();
  root.close();
  focus.click();
  lines.push("after close: " + focused());
  window.close();
  return lines.join("\n");
}

export function hydrate(harness) {
  const { root, container, window, errors } = open(harness);
  const stateLeft = window.document.querySelector("[data-ui-state]") !== null;
  const lines = [container.textContent, "state left: " + stateLeft];
  container.querySelector("button").click();
  lines.push(container.textContent);
  root.close();
  lines.push("complaints: [" + errors.join(", ") + "]");
  window.close();
  return lines.join("\n");
}

export function parity(harness) {
  const { root, container, window, errors } = open({ ...harness, url: "http://localhost/?q=hi" });
  const input = container.querySelector("input");
  const lines = [container.innerHTML];
  root.send(harness.location(new URL(window.location.href).searchParams.get("q")));
  if (input !== container.querySelector("input") || input.value !== "hi") throw new Error("controlled value did not update in place");
  lines.push(container.innerHTML);
  root.close();
  lines.push("complaints: [" + errors.join(", ") + "]");
  window.close();
  return lines.join("\n");
}
