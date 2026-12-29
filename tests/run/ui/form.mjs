import { JSDOM } from "jsdom";
import { mount } from "@flick-lang/runtime/browser";

export async function exercise({ app, project, validate, perform, checked }) {
  const { window } = new JSDOM('<div id="app"></div>');
  const { document } = window;
  const container = document.getElementById("app");
  const lines = [];
  let latest;
  const onCommand = perform({
    focus() {
      lines.push("not sent");
      container.querySelector('input[aria-invalid="true"]').focus();
    },
    check(name) {
      latest?.abort();
      const request = new AbortController();
      latest = request;
      // Two edits in the same turn must cancel the earlier completion.
      queueMicrotask(() => {
        if (request.signal.aborted) return;
        lines.push("checked " + name);
        root.send(checked(name)(name === "root"));
      });
    },
    send(message) { lines.push(message); },
  });
  const root = mount(container, app, { project, validate, onCommand });
  const field = name => document.getElementById("form-Signup-" + name);
  function type(name, value) {
    const input = field(name);
    input.value = value;
    input.dispatchEvent(new window.Event("input", { bubbles: true }));
  }
  function describe(name) {
    const input = field(name);
    const label = document.getElementById(input.getAttribute("aria-labelledby")).textContent;
    const described = input.getAttribute("aria-describedby");
    const error = described ? document.getElementById(described).textContent : "";
    lines.push(input.id + ": invalid=" + input.getAttribute("aria-invalid") + ", label=" + label + ', error="' + error + '"');
  }
  const submit = () => container.querySelector("button").click();
  submit();
  describe("name");
  describe("age");
  lines.push("focused: " + document.activeElement.id);
  type("name", "roo");
  type("name", "root");
  await Promise.resolve();
  describe("name");
  type("name", "Ada");
  type("age", "36");
  await Promise.resolve();
  submit();
  submit();
  for (const name of ["name", "age", "nick"]) describe(name);
  latest.abort();
  root.close();
  lines.push("nodes left: " + container.childNodes.length);
  window.close();
  return lines.join("\n");
}
