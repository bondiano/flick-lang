// Hand-written JavaScript counterpart of tools/bench/json.fl.
// Algorithm differences: uses `JSON.stringify` and `JSON.parse` with explicit schema
// field validation instead of building an intermediate `Json` ADT tree, with `null` for `None`.
const items = (round) =>
  Array.from({ length: 5000 }, (_, idx) => {
    const i = idx | 0;
    return {
      active: (i % 3 | 0) === 0,
      id: i,
      name: `item ${i}`,
      note: (i % 5 | 0) === 0 ? "five" : null,
      price: i * 1.25,
      tags: [`t${i % 7 | 0}`, `r${round}`],
    };
  });

const decodeItem = (raw) => {
  if (typeof raw !== "object" || raw === null || Array.isArray(raw)) return null;
  if (typeof raw.active !== "boolean") return null;
  if (typeof raw.id !== "number" || !Number.isInteger(raw.id) || raw.id < -2147483648 || raw.id > 2147483647) {
    return null;
  }
  if (typeof raw.name !== "string") return null;
  if (raw.note !== null && typeof raw.note !== "string") return null;
  if (typeof raw.price !== "number" || !Number.isFinite(raw.price)) return null;
  if (!Array.isArray(raw.tags)) return null;
  const tags = new Array(raw.tags.length);
  for (let i = 0; i < raw.tags.length; i++) {
    if (typeof raw.tags[i] !== "string") return null;
    tags[i] = raw.tags[i];
  }
  return {
    active: raw.active,
    id: raw.id | 0,
    name: raw.name,
    note: raw.note,
    price: raw.price,
    tags,
  };
};

const roundTrip = (round) => {
  const encoded = items(round).map((it) => ({
    active: it.active,
    id: it.id,
    name: it.name,
    note: it.note,
    price: it.price,
    tags: [...it.tags],
  }));
  const text = JSON.stringify(encoded);
  let parsed;
  try {
    parsed = JSON.parse(text);
  } catch {
    return [text.length | 0, 0];
  }
  if (!Array.isArray(parsed)) return [text.length | 0, 0];
  const back = new Array(parsed.length);
  for (let i = 0; i < parsed.length; i++) {
    const decoded = decodeItem(parsed[i]);
    if (decoded === null) return [text.length | 0, 0];
    back[i] = decoded;
  }
  return [text.length | 0, back.length | 0];
};

const out = [1, 2, 3, 4, 5].map((r) => {
  const [a, b] = roundTrip(r);
  return `(${a}, ${b})`;
});
process.stdout.write(`[${out.join(", ")}]\n`);
