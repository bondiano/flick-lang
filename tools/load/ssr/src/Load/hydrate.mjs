import { mount } from "@flick-lang/runtime/browser";

export function hydrate({ app, project, validate }) {
  const root = document.querySelector('#app [data-ui-root="load"]');
  const handle = mount(root, app, { project, validate, hydrate: true });
  window.addEventListener("pagehide", () => handle.close(), { once: true });
}
