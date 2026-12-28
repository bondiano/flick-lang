import { JSDOM } from "jsdom";
import { mount } from "@flick-lang/runtime/browser";
import { connect } from "@flick-lang/runtime/browser/history";

export async function exercise({ app, project, validate, request, perform, visit }) {
  const { window } = new JSDOM('<div id="app"></div>', { url: "http://localhost/" });
  const container = window.document.getElementById("app");
  const root = mount(container, app, { project, validate });
  let active;
  let released = 0;
  const history = connect(container, {
    request, perform,
    onRoute(route, signal) {
      if (active && !active.aborted) throw new Error("previous address still owns its store");
      active = signal;
      signal.addEventListener("abort", () => { released++; }, { once: true });
      root.send(visit(route));
    },
  });
  const click = (node, ctrlKey = false) => {
    const event = new window.MouseEvent("click", { bubbles: true, cancelable: true, ctrlKey });
    let decision;
    // Observe the application's synchronous decision before stopping jsdom
    // from trying to open a new tab.
    window.addEventListener("click", e => {
      decision = e.defaultPrevented ? "prevented" : "followed";
      e.preventDefault();
    }, { once: true });
    node.dispatchEvent(event);
    return decision;
  };
  const page = () => window.location.pathname + ": " + container.textContent;
  const link = container.querySelector("a[href='/profile/ada/favorites']");
  const lines = ["href: " + link.getAttribute("href"), "new tab: " + click(link, true), page()];
  lines.push("plain click: " + click(link.querySelector("img")), page());
  const event = new window.Event("submit", { bubbles: true, cancelable: true });
  const reload = container.querySelector("form").dispatchEvent(event);
  lines.push("submit: " + (reload ? "reloads" : "stays"), page());
  lines.push("home: " + click(container.querySelector("a[href='/']")), page());
  history.close();
  history.close();
  root.close();
  lines.push("stores released: " + released + ", nodes left: " + container.childNodes.length);
  window.close();
  return lines.join("\n");
}
