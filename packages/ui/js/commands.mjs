// Root-local lookups keep commands from moving focus into a neighboring app.
const anchors = new WeakMap();

function byId(container, id) {
  return id && container.querySelector('#' + CSS.escape(id));
}

function place(popup, anchor) {
  const view = popup.ownerDocument.defaultView;
  const box = anchor.getBoundingClientRect();
  popup.style.position = 'fixed';
  const { width, height } = popup.getBoundingClientRect();
  const top = box.bottom + height > view.innerHeight && box.top >= height
    ? box.top - height : box.bottom;
  popup.style.left = Math.max(0, Math.min(box.left, view.innerWidth - width)) + 'px';
  popup.style.top = Math.max(0, Math.min(top, view.innerHeight - height)) + 'px';
}

// Interpret operations projected by Ui.Kit.command after the patch commits.
// The application handles emitted values itself.
export function hostCommand(container, { op, target, value }) {
  if (op !== 'focus' && op !== 'position') return false;
  const node = byId(container, target);
  if (!node) return false;
  if (op === 'focus') {
    node.focus();
    return node.ownerDocument.activeElement === node;
  }
  const anchor = byId(container, value);
  if (!anchor) return false;
  if (!anchors.has(container)) anchors.set(container, new Map());
  anchors.get(container).set(node, anchor);
  place(node, anchor);
  return true;
}

function reposition(container) {
  const pairs = anchors.get(container);
  if (!pairs) return;
  for (const [popup, anchor] of pairs) {
    if (container.contains(popup) && container.contains(anchor)) place(popup, anchor);
    else pairs.delete(popup);
  }
}

const modal = '[aria-modal="true"]:is([role="dialog"], [role="alertdialog"])';
const documents = new WeakMap();

function stops(dialog) {
  return Array.from(dialog.querySelectorAll('button, input, a[href], [tabindex]'))
    .filter(node => node.tabIndex >= 0 && !node.disabled && !node.closest('[inert]') &&
      node.getClientRects().length && getComputedStyle(node).visibility === 'visible');
}

function focusDialog(dialog, target) {
  if (!target && !dialog.hasAttribute('tabindex')) dialog.tabIndex = -1;
  (target ?? dialog).focus();
}

// Preserve pre-existing inert subtrees. Several roots can have a modal open,
// but only the most recently opened one owns the document's tab sequence.
function syncDialogs(container, closing) {
  const doc = container.ownerDocument;
  const open = closing ? [] : Array.from(container.querySelectorAll(modal))
    .filter(node => !node.closest('[hidden]'));
  if (!open.length && !documents.has(doc)) return;
  const state = documents.get(doc) ?? { stack: [], inert: new Set() };
  const previous = state.stack.at(-1);
  state.stack = state.stack.filter(entry => entry.container !== container || open.includes(entry.node));
  for (const node of open) {
    if (!state.stack.some(entry => entry.node === node)) {
      state.stack.push({ node, container, opener: doc.activeElement });
    }
  }
  const current = state.stack.at(-1);
  const background = new Set();
  for (let node = current?.node; node?.parentElement && node !== doc.body; node = node.parentElement) {
    for (const sibling of node.parentElement.children) {
      if (sibling !== node && (!sibling.inert || state.inert.has(sibling))) background.add(sibling);
    }
  }
  for (const node of state.inert) if (!background.has(node)) node.inert = false;
  for (const node of background) if (!node.inert) node.inert = true;
  state.inert = background;
  if (current) documents.set(doc, state);
  else documents.delete(doc);
  if (previous && !state.stack.includes(previous) && previous.opener?.isConnected) {
    previous.opener.focus();
  }
  if (current && !current.node.contains(doc.activeElement)) {
    focusDialog(current.node, stops(current.node)[0]);
  }
}

export function trapTab(container, event) {
  if (event.key !== 'Tab' || event.defaultPrevented) return;
  const current = documents.get(container.ownerDocument)?.stack.at(-1);
  if (current?.container !== container) return;
  const items = stops(current.node);
  const index = items.indexOf(event.target);
  const next = index < 0 ? (event.shiftKey ? -1 : 0) : index + (event.shiftKey ? -1 : 1);
  event.preventDefault();
  focusDialog(current.node, items.at(next) ?? items[0]);
}

export function attachCommands(container, signal) {
  const view = container.ownerDocument.defaultView;
  const update = () => reposition(container);
  view.addEventListener('resize', update, { signal });
  view.addEventListener('scroll', update, { signal, capture: true });
  signal.addEventListener('abort', () => {
    anchors.delete(container);
    syncDialogs(container, true);
  }, { once: true });
  return () => {
    syncDialogs(container, false);
    update();
  };
}
