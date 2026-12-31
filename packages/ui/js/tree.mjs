import { checked } from './state.mjs';

// HTML parsers merge adjacent text. Normalize the projected siblings before
// comparing or touching the DOM, including at a fragment boundary.
function siblings(items) {
  const keys = new Set();
  const result = [];
  for (const item of items) {
    if (item.key !== undefined) {
      if (keys.has(item.key)) throw new Error('Duplicate sibling key');
      keys.add(item.key);
    }
    const last = result.at(-1);
    if (item.tag === undefined && last && last.tag === undefined) last.text += item.text;
    else result.push(item);
  }
  return result;
}

export function projector(project, validate) {
  const render = project({
    text: text => ({ text }),
    element({ tag, generated, attrs, events, key, children }) {
      checked(validate(tag)(attrs)(children.length > 0));
      const handlers = new Map(events.map(event => [event.name, event.dispatch]));
      if (handlers.size !== events.length) throw new Error('Duplicate event binding');
      return {
        tag, key: key.value, handlers, attrs: new Map([...generated, ...attrs].map(a => [a.name, a.value])),
        children: siblings(children),
      };
    },
  });
  return node => siblings(render(node));
}

const svg = new Set(['svg', 'g', 'path', 'circle', 'rect', 'line', 'polyline', 'polygon', 'text']);
function namespace(tag) {
  return svg.has(tag) ? 'http://www.w3.org/2000/svg' : 'http://www.w3.org/1999/xhtml';
}

// A canvas bitmap belongs to its drawing host. Removing the dimensions
// clears it, even when they are immediately restored to the same values.
function managedNames(node, item) {
  const names = node.getAttributeNames();
  if (item.tag !== 'canvas' || !item.attrs.has('data-flick-preserve')) return names;
  return names.filter(name => item.attrs.has(name) || (name !== 'width' && name !== 'height'));
}

function sameKind(node, item) {
  if (item.tag === undefined) return node.nodeType === 3;
  return node.nodeType === 1 && node.localName === item.tag &&
    node.namespaceURI === namespace(item.tag) &&
    node.getAttribute('data-ui') === (item.attrs.get('data-ui') ?? null);
}

// Adoption is read-only. Publish no handlers and replay no pre-boot input
// until every node has matched, including attributes, keys and text.
export function adopt(parent, items, bindings, inputs) {
  if (parent.childNodes.length !== items.length) return false;
  return items.every((item, index) => {
    const node = parent.childNodes[index];
    if (!sameKind(node, item)) return false;
    if (item.tag === undefined) return node.data === item.text;
    const multiline = item.tag === 'textarea';
    const valueAttr = multiline && item.attrs.has('value');
    if (managedNames(node, item).length !== item.attrs.size - Number(valueAttr)) return false;
    for (const [name, value] of item.attrs) {
      if (multiline && name === 'value') continue;
      if (node.getAttribute(name) !== value) return false;
    }
    if (multiline && node.defaultValue !== (item.attrs.get('value') ?? '')) return false;
    if (item.handlers.size) bindings.set(node, item.handlers);
    if ((item.tag === 'input' || multiline) && node.value !== node.defaultValue && item.handlers.has('input')) {
      inputs.push([item.handlers.get('input'), node.value, node]);
    }
    return multiline || (item.attrs.has('data-flick-preserve') && !item.children.length) ||
      adopt(node, item.children, bindings, inputs);
  });
}

function updateElement(node, item, bindings) {
  for (const name of managedNames(node, item)) {
    if (!item.attrs.has(name)) node.removeAttribute(name);
  }
  for (const [name, value] of item.attrs) {
    if (item.tag === 'textarea' && name === 'value') continue;
    if (node.getAttribute(name) !== value) node.setAttribute(name, value);
  }
  if (item.handlers.size) bindings.set(node, item.handlers);
  if (item.tag === 'textarea') {
    const value = item.attrs.get('value') ?? '';
    if (node.defaultValue !== value) node.defaultValue = value;
    if (node.value !== value) node.value = value;
    return;
  }
  if (item.tag === 'input' && item.attrs.has('value') && node.value !== item.attrs.get('value')) {
    node.value = item.attrs.get('value');
  }
  // the attribute no longer moves an option that the reader has once picked
  if (item.tag === 'option' && item.attrs.has('selected') && !node.selected) node.selected = true;
  if (!item.attrs.has('data-flick-preserve') || item.children.length) patch(node, item.children, bindings);
}

function keyOf(node) {
  return node.nodeType === 1 ? node.getAttribute('data-ui-key') ?? undefined : undefined;
}

export function patch(parent, items, bindings) {
  const old = Array.from(parent.childNodes);
  const keyed = new Map();
  for (const node of old) {
    const key = keyOf(node);
    if (key !== undefined) keyed.set(key, node);
  }
  let cursor = parent.firstChild;
  for (const [index, item] of items.entries()) {
    let node = item.key === undefined ? old[index] : keyed.get(item.key);
    if (!node || keyOf(node) !== item.key || !sameKind(node, item)) {
      node = item.tag === undefined
        ? parent.ownerDocument.createTextNode(item.text)
        : parent.ownerDocument.createElementNS(namespace(item.tag), item.tag);
    }
    if (item.tag !== undefined) updateElement(node, item, bindings);
    else if (node.data !== item.text) node.data = item.text;
    if (node !== cursor) parent.insertBefore(node, cursor);
    cursor = node.nextSibling;
  }
  while (cursor) {
    const next = cursor.nextSibling;
    cursor.remove();
    cursor = next;
  }
}
