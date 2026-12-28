const owners = new WeakSet();

// The browser owns the actual history stack. A push or replace is confirmed
// immediately, while traversal waits for popstate. Each address owns one
// abort signal for loaders, stores and subscriptions.
export function connect(container, { request, perform, onRoute, signal }) {
  if (owners.has(container)) throw new Error('Router already connected');
  signal?.throwIfAborted();
  const window = container.ownerDocument.defaultView;
  const { location, history } = window;
  const lifetime = new window.AbortController();
  const options = { signal: lifetime.signal };
  let route;
  let scope;

  function close() {
    if (lifetime.signal.aborted) return;
    lifetime.abort();
    scope?.abort();
    owners.delete(container);
  }

  function publish() {
    if (lifetime.signal.aborted) return;
    const next = request(location.pathname + location.search);
    if (next.address === route?.address) return;
    const initial = !scope;
    const previous = scope;
    route = next;
    scope = new window.AbortController();
    const current = scope;
    previous?.abort();
    if (current.signal.aborted) return;
    try {
      onRoute(next, current.signal, initial);
    } catch (error) {
      close();
      throw error;
    }
  }

  function visit(address, replace = false) {
    if (lifetime.signal.aborted) return;
    const target = new URL(address, location.href);
    if (target.origin !== location.origin) throw new Error('Cross-origin navigation command');
    if (replace) history.replaceState(history.state, '', target);
    else history.pushState(null, '', target);
    publish();
  }

  function click(event) {
    if (event.defaultPrevented || event.button !== 0 || event.metaKey || event.ctrlKey ||
        event.shiftKey || event.altKey) return;
    const anchor = event.target.closest?.('a[data-ui-route][href]');
    if (!anchor || !container.contains(anchor) || anchor.hasAttribute('download') ||
        (anchor.target && anchor.target !== '_self')) return;
    const target = new URL(anchor.href);
    if (target.origin !== location.origin || target.hash) return;
    const next = request(target.pathname + target.search);
    if (next.page._tag !== 'Some') return;
    event.preventDefault();
    visit(next.address);
  }

  const run = perform({
    push: address => visit(address),
    replace: address => visit(address, true),
    go: delta => history.go(delta),
  });
  owners.add(container);
  try {
    signal?.addEventListener('abort', close, options);
    container.addEventListener('click', click, options);
    window.addEventListener('popstate', publish, options);
    publish();
  } catch (error) {
    close();
    throw error;
  }
  return {
    close,
    get current() { return route; },
    run(command) { if (!lifetime.signal.aborted) run(command); },
  };
}

// Handle keyboard and requestSubmit() activation of a native form. A
// Ui.Form.submit click has already cancelled its own default activation.
export function onSubmit(form, submit, signal) {
  form.addEventListener('submit', event => {
    if (event.defaultPrevented || event.target !== form) return;
    event.preventDefault();
    submit();
  }, { signal });
}
