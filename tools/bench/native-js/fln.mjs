// Hand-written JavaScript counterpart of tools/bench/fln.fl.
// Algorithm differences: JavaScript has no standard FLN package, so canonical single-line
// FLN formatting, recursive-descent FLN parsing and strict typed `item` encoding/decoding
// are written over plain JavaScript objects, arrays and strings.
const canonicalize = (v) => {
  switch (v.kind) {
    case "list":
      return { kind: "list", items: v.items.map(canonicalize) };
    case "record":
      return {
        kind: "record",
        fields: v.fields
          .map((f) => ({ key: f.key, val: canonicalize(f.val) }))
          .toSorted((a, b) => (a.key < b.key ? -1 : a.key > b.key ? 1 : 0)),
      };
    case "con":
      return { kind: "con", con: v.con, items: v.items.map(canonicalize) };
    default:
      return v;
  }
};

const escapeString = (s) => {
  let out = '"';
  for (let i = 0; i < s.length; i++) {
    const ch = s.charCodeAt(i);
    if (ch === 92) out += "\\\\";
    else if (ch === 34) out += '\\"';
    else if (ch === 10) out += "\\n";
    else if (ch === 13) out += "\\r";
    else if (ch === 9) out += "\\t";
    else if (ch === 0) {
      const next = i + 1 < s.length ? s.charCodeAt(i + 1) : -1;
      out += next >= 48 && next <= 57 ? "\\u{0}" : "\\0";
    } else if (ch < 32 || ch === 127) {
      out += `\\u{${ch.toString(16)}}`;
    } else {
      out += s[i];
    }
  }
  return `${out}"`;
};

const formatFloat = (x) => {
  if (!Number.isFinite(x)) throw new Error("non-finite float");
  const base = String(x);
  return base.includes(".") || base.includes("e") || base.includes("E") ? base : `${base}.0`;
};

const argNeedsParens = (v) =>
  (v.kind === "int" && v.val < 0) ||
  (v.kind === "float" && v.val < 0) ||
  (v.kind === "con" && v.items.length > 0);

const stringifyValue = (v) => {
  switch (v.kind) {
    case "unit":
      return "()";
    case "bool":
      return v.val ? "true" : "false";
    case "int":
      return String(v.val);
    case "float":
      return formatFloat(v.val);
    case "string":
      return escapeString(v.val);
    case "list":
      return `[${v.items.map(stringifyValue).join(", ")}]`;
    case "record":
      if (v.fields.length === 0) return "{}";
      return `{ ${v.fields.map((f) => `${f.key} = ${stringifyValue(f.val)}`).join("; ")} }`;
    case "con":
      if (v.items.length === 0) return v.con;
      return `${v.con} ${v.items
        .map((arg) => {
          const s = stringifyValue(arg);
          return argNeedsParens(arg) ? `(${s})` : s;
        })
        .join(" ")}`;
    default:
      throw new Error("unsupported FLN node");
  }
};

const isIdentStart = (ch) => (ch >= 65 && ch <= 90) || (ch >= 97 && ch <= 122) || ch === 95;
const isIdentCont = (ch) => isIdentStart(ch) || (ch >= 48 && ch <= 57);

const parseFln = (src) => {
  if (src.length > 16777216) throw new Error("input size exceeds limit");
  let pos = 0;
  let nodes = 0;

  const bump = () => {
    if (nodes >= 100000) throw new Error("node count exceeds limit");
    nodes++;
  };

  const skipTrivia = () => {
    let sawNL = false;
    while (pos < src.length) {
      const ch = src.charCodeAt(pos);
      if (ch === 32) pos++;
      else if (ch === 10) {
        pos++;
        sawNL = true;
      } else if (ch === 13 && pos + 1 < src.length && src.charCodeAt(pos + 1) === 10) {
        pos += 2;
        sawNL = true;
      } else if (ch === 9) {
        throw new Error("tabs are not allowed");
      } else if (ch === 47 && pos + 1 < src.length && src.charCodeAt(pos + 1) === 47) {
        pos += 2;
        while (pos < src.length && src.charCodeAt(pos) !== 10) pos++;
      } else {
        break;
      }
    }
    return sawNL;
  };

  const scanIdent = () => {
    const start = pos;
    while (pos < src.length && isIdentCont(src.charCodeAt(pos))) pos++;
    return src.slice(start, pos);
  };

  const isFieldAssignAhead = () => {
    const saved = pos;
    try {
      if (pos >= src.length || !isIdentStart(src.charCodeAt(pos))) return false;
      scanIdent();
      skipTrivia();
      return pos < src.length && src.charCodeAt(pos) === 61 && (pos + 1 >= src.length || src.charCodeAt(pos + 1) !== 61);
    } catch {
      return false;
    } finally {
      pos = saved;
    }
  };

  const canStartConArg = () => {
    if (pos >= src.length) return false;
    const ch = src.charCodeAt(pos);
    if (ch === 40 || ch === 91 || ch === 123 || ch === 34 || (ch >= 48 && ch <= 57)) return true;
    if (ch >= 65 && ch <= 90) return !isFieldAssignAhead();
    if (ch >= 97 && ch <= 122) {
      const saved = pos;
      const w = scanIdent();
      pos = saved;
      return (w === "true" || w === "false") && !isFieldAssignAhead();
    }
    return false;
  };

  const parseQuotedString = () => {
    pos++;
    let start = pos;
    let out = null;
    while (pos < src.length) {
      const ch = src.charCodeAt(pos);
      if (ch === 10 || ch === 13) throw new Error("unterminated string");
      if (ch === 34) {
        const piece = src.slice(start, pos);
        pos++;
        return out === null ? piece : out + piece;
      }
      if (ch === 92) {
        out = (out ?? "") + src.slice(start, pos);
        pos++;
        if (pos >= src.length) throw new Error("unterminated escape");
        const esc = src[pos++];
        if (esc === "n") out += "\n";
        else if (esc === "t") out += "\t";
        else if (esc === "r") out += "\r";
        else if (esc === "\\") out += "\\";
        else if (esc === '"') out += '"';
        else if (esc === "0") out += "\0";
        else if (esc === "u") {
          if (src[pos] !== "{") throw new Error("expected {");
          pos++;
          const hexStart = pos;
          while (pos < src.length && src[pos] !== "}") pos++;
          if (pos >= src.length) throw new Error("unterminated unicode escape");
          const cp = Number.parseInt(src.slice(hexStart, pos), 16);
          pos++;
          out += String.fromCodePoint(cp);
        } else {
          throw new Error("invalid escape");
        }
        start = pos;
        continue;
      }
      pos++;
    }
    throw new Error("unterminated string");
  };

  const parseNumber = () => {
    const start = pos;
    if (pos < src.length && src.charCodeAt(pos) === 45) pos++;
    if (pos >= src.length || src.charCodeAt(pos) < 48 || src.charCodeAt(pos) > 57) {
      throw new Error("expected digit");
    }
    while (pos < src.length && ((src.charCodeAt(pos) >= 48 && src.charCodeAt(pos) <= 57) || src.charCodeAt(pos) === 95)) {
      pos++;
    }
    let isFloat = false;
    if (pos + 1 < src.length && src.charCodeAt(pos) === 46 && src.charCodeAt(pos + 1) >= 48 && src.charCodeAt(pos + 1) <= 57) {
      isFloat = true;
      pos++;
      while (pos < src.length && ((src.charCodeAt(pos) >= 48 && src.charCodeAt(pos) <= 57) || src.charCodeAt(pos) === 95)) {
        pos++;
      }
    }
    if (pos < src.length && (src.charCodeAt(pos) === 101 || src.charCodeAt(pos) === 69)) {
      isFloat = true;
      pos++;
      if (pos < src.length && (src.charCodeAt(pos) === 43 || src.charCodeAt(pos) === 45)) pos++;
      if (pos >= src.length || src.charCodeAt(pos) < 48 || src.charCodeAt(pos) > 57) {
        throw new Error("expected exponent digits");
      }
      while (pos < src.length && ((src.charCodeAt(pos) >= 48 && src.charCodeAt(pos) <= 57) || src.charCodeAt(pos) === 95)) {
        pos++;
      }
    }
    const raw = src.slice(start, pos).replaceAll("_", "");
    const n = Number(raw);
    if (!Number.isFinite(n)) throw new Error("invalid number");
    return isFloat ? { kind: "float", val: n } : { kind: "int", val: n };
  };

  const parseList = (depth) => {
    bump();
    pos++;
    const items = [];
    for (;;) {
      skipTrivia();
      if (pos < src.length && src.charCodeAt(pos) === 93) {
        pos++;
        return { kind: "list", items };
      }
      if (items.length >= 10000) throw new Error("collection length exceeds limit");
      items.push(parseValue(depth + 1));
      skipTrivia();
      if (pos < src.length && src.charCodeAt(pos) === 44) pos++;
      else if (pos < src.length && src.charCodeAt(pos) === 93) {
        pos++;
        return { kind: "list", items };
      } else throw new Error("expected , or ]");
    }
  };

  const parseRecord = (depth) => {
    bump();
    pos++;
    const fields = [];
    for (;;) {
      skipTrivia();
      if (pos < src.length && src.charCodeAt(pos) === 125) {
        pos++;
        return { kind: "record", fields };
      }
      if (pos >= src.length || !isIdentStart(src.charCodeAt(pos))) throw new Error("expected field");
      if (fields.length >= 10000) throw new Error("collection length exceeds limit");
      const key = scanIdent();
      for (let i = 0; i < fields.length; i++) {
        if (fields[i].key === key) throw new Error("duplicate field");
      }
      skipTrivia();
      if (pos >= src.length || src.charCodeAt(pos) !== 61) throw new Error("expected =");
      pos++;
      skipTrivia();
      const val = parseValue(depth + 1);
      fields.push({ key, val });
      const sawNL = skipTrivia();
      if (pos < src.length && src.charCodeAt(pos) === 125) {
        pos++;
        return { kind: "record", fields };
      }
      if (pos < src.length && src.charCodeAt(pos) === 59) pos++;
      else if (!sawNL) throw new Error("expected ;, newline, or }");
    }
  };

  const parseAtom = (depth) => {
    if (depth > 200) throw new Error("depth limit");
    if (pos >= src.length) throw new Error("unexpected EOF");
    const ch = src.charCodeAt(pos);
    if (ch === 40) {
      pos++;
      skipTrivia();
      if (pos < src.length && src.charCodeAt(pos) === 41) {
        bump();
        pos++;
        return { kind: "unit" };
      }
      const inner = parseValue(depth + 1);
      skipTrivia();
      if (pos >= src.length || src.charCodeAt(pos) !== 41) throw new Error("expected )");
      pos++;
      return inner;
    }
    if (ch === 91) return parseList(depth);
    if (ch === 123) return parseRecord(depth);
    if (ch === 34) {
      bump();
      return { kind: "string", val: parseQuotedString() };
    }
    if (ch >= 48 && ch <= 57) {
      bump();
      return parseNumber();
    }
    if (ch >= 65 && ch <= 90) {
      bump();
      return { kind: "con", con: scanIdent(), items: [] };
    }
    if (ch >= 97 && ch <= 122) {
      const w = scanIdent();
      if (w === "true" || w === "false") {
        bump();
        return { kind: "bool", val: w === "true" };
      }
    }
    throw new Error("unexpected token");
  };

  const parseValue = (depth) => {
    if (depth > 200) throw new Error("depth limit");
    if (pos >= src.length) throw new Error("unexpected EOF");
    const ch = src.charCodeAt(pos);
    if (ch === 45) {
      bump();
      return parseNumber();
    }
    if (ch >= 65 && ch <= 90) {
      const con = scanIdent();
      bump();
      const items = [];
      for (;;) {
        skipTrivia();
        if (!canStartConArg()) break;
        if (items.length >= 10000) throw new Error("collection length exceeds limit");
        items.push(parseAtom(depth + 1));
      }
      return { kind: "con", con, items };
    }
    return parseAtom(depth);
  };

  skipTrivia();
  const root = parseValue(0);
  skipTrivia();
  if (pos !== src.length) throw new Error("trailing tokens");
  return root;
};

const encodeItems = (xs) => {
  const elems = xs.map((it) => ({
    kind: "record",
    fields: [
      { key: "id", val: { kind: "int", val: it.id } },
      { key: "name", val: { kind: "string", val: it.name } },
      { key: "tags", val: { kind: "list", items: it.tags.map((t) => ({ kind: "string", val: t })) } },
      { key: "price", val: { kind: "float", val: it.price } },
      { key: "active", val: { kind: "bool", val: it.active } },
      {
        key: "note",
        val:
          it.note === null
            ? { kind: "con", con: "None", items: [] }
            : { kind: "con", con: "Some", items: [{ kind: "string", val: it.note }] },
      },
    ],
  }));
  return stringifyValue(canonicalize({ kind: "list", items: elems }));
};

const decodeItem = (v) => {
  if (v.kind !== "record" || v.fields.length !== 6) return null;
  const out = { id: 0, name: "", tags: [], price: 0, active: false, note: null };
  let seen = 0;
  for (let i = 0; i < v.fields.length; i++) {
    const f = v.fields[i];
    switch (f.key) {
      case "id":
        if (f.val.kind !== "int" || f.val.val < -2147483648 || f.val.val > 2147483647) return null;
        out.id = f.val.val | 0;
        seen |= 1 << 0;
        break;
      case "name":
        if (f.val.kind !== "string") return null;
        out.name = f.val.val;
        seen |= 1 << 1;
        break;
      case "tags":
        if (f.val.kind !== "list") return null;
        out.tags = new Array(f.val.items.length);
        for (let j = 0; j < f.val.items.length; j++) {
          if (f.val.items[j].kind !== "string") return null;
          out.tags[j] = f.val.items[j].val;
        }
        seen |= 1 << 2;
        break;
      case "price":
        if (f.val.kind !== "float" && f.val.kind !== "int") return null;
        out.price = f.val.val;
        seen |= 1 << 3;
        break;
      case "active":
        if (f.val.kind !== "bool") return null;
        out.active = f.val.val;
        seen |= 1 << 4;
        break;
      case "note":
        if (f.val.kind !== "con") return null;
        if (f.val.con === "None" && f.val.items.length === 0) out.note = null;
        else if (f.val.con === "Some" && f.val.items.length === 1 && f.val.items[0].kind === "string") {
          out.note = f.val.items[0].val;
        } else return null;
        seen |= 1 << 5;
        break;
      default:
        return null;
    }
  }
  return seen === 0x3f ? out : null;
};

const decodeItems = (text) => {
  const root = parseFln(text);
  if (root.kind !== "list") return null;
  const out = new Array(root.items.length);
  for (let i = 0; i < root.items.length; i++) {
    const it = decodeItem(root.items[i]);
    if (it === null) return null;
    out[i] = it;
  }
  return out;
};

const items = (round) =>
  Array.from({ length: 500 }, (_, idx) => {
    const i = idx | 0;
    return {
      id: i,
      name: `item ${i}`,
      tags: [`t${i % 7 | 0}`, `r${round}`],
      price: i * 1.25,
      active: (i % 3 | 0) === 0,
      note: (i % 5 | 0) === 0 ? "five" : null,
    };
  });

const roundTrip = (round) => {
  let text;
  try {
    text = encodeItems(items(round));
  } catch {
    return [0, 0];
  }
  try {
    const back = decodeItems(text);
    return back === null ? [text.length | 0, 0] : [text.length | 0, back.length | 0];
  } catch {
    return [text.length | 0, 0];
  }
};

const out = [1, 2, 3, 4, 5].map((r) => {
  const [a, b] = roundTrip(r);
  return `(${a}, ${b})`;
});
process.stdout.write(`[${out.join(", ")}]\n`);
