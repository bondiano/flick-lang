import "./theme.css";
import { promiseFacade } from "@flick-lang/runtime/rt";
import { mount } from "@flick-lang/runtime/browser";
import { connect } from "@flick-lang/runtime/browser/history";
import {
  app, dispatch, execute, perform, project, request, validate, visit,
} from "./Conduit/Client/Main.fl";

// A slow font or icon CDN must not block opening a page or submitting a form.
window.addEventListener("load", () => {
  for (const link of document.querySelectorAll("link[data-font-sheet]")) {
    link.rel = "stylesheet";
  }
}, { once: true });

// Markdown.to_html escapes user input. Parse its output in an inert template,
// then project a fresh, validated node tree, never arbitrary DOM attributes.
function markdown(renderer, html) {
  const template = document.createElement("template");
  template.innerHTML = html;
  const convert = node => {
    if (node.nodeType === Node.TEXT_NODE) return renderer.text(node.data);
    const tag = node.localName;
    const children = Array.from(node.childNodes, convert);
    const attrs = [];
    if (tag === "a") {
      const href = node.getAttribute("href");
      if (href && validate(tag)([{ name: "href", value: href }])(true)._tag === "Success") {
        attrs.push({ name: "href", value: href });
      }
    }
    return renderer.element({
      tag, attrs, children, generated: [], events: [], key: { value: undefined },
    });
  };
  return Array.from(template.content.childNodes, convert);
}

function projectPage(renderer) {
  return project({
    ...renderer,
    element(spec) {
      if (spec.attrs.some(attr => attr.name === "data-conduit-markdown")) {
        const html = spec.children[0]?.text ?? "";
        return renderer.element({ ...spec, children: markdown(renderer, html) });
      }
      return renderer.element(spec);
    },
  });
}

const container = document.getElementById("app");
const run = promiseFacade(execute, 2);
let router;
let scope;
const onCommand = dispatch({
  // connect publishes the initial route before returning its history driver.
  navigate: command => queueMicrotask(() => router.run(command)),
  store: token => {
    if (token) localStorage.setItem("jwtToken", token);
    else localStorage.removeItem("jwtToken");
  },
  fetch: token => async action => {
    const signal = scope;
    try {
      const result = await run(token, action, { signal });
      if (!signal.aborted) root.send(result.success);
    } catch (error) {
      if (!signal.aborted) throw error;
    }
  },
});
const root = mount(container, app, { project: projectPage, validate, onCommand });
router = connect(container, {
  request, perform,
  onRoute(location, signal) {
    scope = signal;
    root.send(visit(location)(localStorage.getItem("jwtToken") ?? ""));
  },
});

if (import.meta.hot) {
  import.meta.hot.dispose(() => {
    router.close();
    root.close();
  });
  import.meta.hot.accept();
}
