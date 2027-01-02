import { attachCommands, trapTab } from './commands.mjs';
import { restore } from './state.mjs';
import { adopt, patch, projector } from './tree.mjs';

const live = new WeakSet();

function readSnapshot(container, app, id) {
  const script = container.previousElementSibling;
  if (!id || script?.localName !== 'script' || script.type !== 'application/json' ||
      script.getAttribute('data-ui-state') !== id) throw new Error('No matching root snapshot');
  script.remove();
  return restore(app, id, script.textContent);
}

// Supply project and validate from Ui.Web and Ui.Html compiled with the app.
// One container owns one attachment, one delegated listener per event kind,
// and an abort signal for any work started by its command sink.
export function mount(container, app, {
  project, validate, hydrate = false, onError = console.error,
  onCommand, onCommit, onRestart, deferCommandPaint = false,
}) {
  if (live.has(container)) throw new Error('Root already mounted');
  const id = container.getAttribute('data-ui-root');
  const render = projector(project, validate);
  const scope = new container.ownerDocument.defaultView.AbortController();
  const pending = [];
  const syncCommands = attachCommands(container, scope.signal);
  let model = app.init;
  let log = app.log;
  let bindings = new WeakMap();
  let active = false;
  let flushing = false;
  let streaming = false;
  let commits = 0;

  function report(error) { onError({ root: id, error }); }

  function close() {
    if (scope.signal.aborted) return;
    active = streaming = false;
    pending.length = 0;
    bindings = new WeakMap();
    scope.abort();
    container.replaceChildren();
    live.delete(container);
  }

  function commit(next, listeners, nextLog = log) {
    log = nextLog;
    model = next;
    bindings = listeners;
    syncCommands();
    active = true;
    commits++;
    onCommit?.(model);
  }

  function paint(next, nextLog) {
    const tree = render(app.view(next));
    const listeners = new WeakMap();
    active = false;
    patch(container, tree, listeners);
    commit(next, listeners, nextLog);
  }

  function send(...messages) {
    dispatch(messages.map(msg => [msg]));
  }

  // Keep the bound element with each message through reentrant dispatch.
  // It belongs to the command sink only, never the model or replay log.
  function dispatch(messages) {
    if (!active || !messages.length) return;
    pending.push(...messages);
    if (flushing) return;
    flushing = true;
    try {
      while (active && pending.length) {
        let next = model;
        let nextLog = log;
        const commands = [];
        for (const [msg, source] of pending.splice(0)) {
          const [updated, started] = app.update(next)(msg);
          next = updated;
          nextLog = app.record(msg)(started)(nextLog);
          for (const cmd of started) commands.push([cmd, source]);
        }
        // A task-backed input may accept its draft in a later message. Keep
        // the live value and selection until that transition arrives.
        if (deferCommandPaint && commands.length && Object.is(next, model)) {
          commit(next, bindings, nextLog);
        } else {
          paint(next, nextLog);
        }
        for (const [cmd, source] of commands) {
          if (!active) break;
          if (!onCommand) throw new Error('No command sink for this root');
          onCommand(cmd, scope.signal, source);
        }
      }
    } catch (error) {
      close();
      report(error);
      throw error;
    } finally {
      flushing = false;
    }
  }

  function handle(event) {
    if (!active) return;
    if (event.type === 'mousedown') {
      // Keep the text cursor on a combobox while clicking one of its options.
      const owner = container.ownerDocument.activeElement;
      const list = event.target.closest('[role="option"]')?.closest('[role="listbox"]');
      if (event.button === 0 && list?.id && owner?.getAttribute('role') === 'combobox' &&
          owner.getAttribute('aria-controls') === list.id) event.preventDefault();
      return;
    }
    const key = event.type === 'keydown';
    if (key && (event.isComposing || event.altKey || event.ctrlKey || event.metaKey)) return;
    let value = event.type === 'input' ? event.target.value : '';
    if (key) value = event.key === 'Tab' && event.shiftKey ? 'Shift+Tab' : event.key;
    for (const node of event.composedPath()) {
      if (node === container) break;
      const handler = bindings.get(node)?.get(event.type);
      if (!handler) continue;
      if (event.relatedTarget?.nodeType && node.contains(event.relatedTarget)) break;
      const [prevent, msg] = handler(value);
      if (prevent) event.preventDefault();
      if (msg._tag === 'Some') dispatch([[msg.value, node]]);
      break;
    }
    if (key) trapTab(container, event);
  }

  function attach() {
    if (hydrate && hydrate !== 'markup') {
      try {
        model = readSnapshot(container, app, id);
        streaming = true;
      } catch (error) {
        report(error);
      }
    }
    const tree = render(app.view(model));
    const inputs = [];
    let listeners = new WeakMap();
    const adopting = streaming || hydrate === 'markup';
    const matched = adopting && adopt(container, tree, listeners, inputs);
    if (adopting && !matched) {
      streaming = false;
      listeners = new WeakMap();
      inputs.length = 0;
      report(new Error('Server markup mismatch'));
    }
    if (!matched) {
      const fragment = container.ownerDocument.createDocumentFragment();
      patch(fragment, tree, listeners);
      container.replaceChildren(fragment);
    }
    for (const name of ['click', 'input', 'submit', 'keydown', 'focusin', 'focusout',
      'pointerover', 'pointerout', 'mousedown']) {
      container.addEventListener(name, handle, { signal: scope.signal });
    }
    commit(model, listeners);
    if (hydrate && !matched) onRestart?.();
    const messages = [];
    for (const [handler, value, node] of inputs) {
      const msg = handler(value)[1];
      if (msg._tag === 'Some') messages.push([msg.value, node]);
    }
    dispatch(messages);
  }

  function applyChunk(text) {
    if (!active || !streaming) return false;
    let next;
    try {
      next = restore(app, id, text);
    } catch (error) {
      streaming = false;
      report(error);
      onRestart?.();
      return false;
    }
    try {
      paint(next);
      return true;
    } catch (error) {
      close();
      report(error);
      throw error;
    }
  }

  live.add(container);
  try {
    attach();
  } catch (error) {
    if (!scope.signal.aborted) {
      close();
      report(error);
    }
    throw error;
  }
  return {
    close, send, applyChunk,
    get model() { return model; },
    get log() { return log; },
    get commits() { return commits; },
  };
}
