// Optimize the compiler after linking several Rust crates. Keep every
// import/export and wasm-bindgen's metadata while minimizing instruction size.
import { execFileSync } from "node:child_process";
import { readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

const shape = (module) => {
  const ordered = (entries) => entries.map((entry) => JSON.stringify(entry)).sort();
  return JSON.stringify({
    imports: ordered(WebAssembly.Module.imports(module)),
    exports: ordered(WebAssembly.Module.exports(module)),
  });
};
const metadata = (module) => JSON.stringify(WebAssembly.Module.customSections(
  module, "__wasm_bindgen_unstable",
).map((section) => Buffer.from(section).toString("hex")));

// Browser wasm-bindgen bundles never run through wasm-tools componentize, so
// wit-bindgen's `component-type:*` custom sections emitted by shared crates
// are dead weight. Remove them while preserving `__wasm_bindgen_unstable`.
const readLeb = (bytes, offset) => {
  let value = 0;
  let shift = 0;
  while (true) {
    const byte = bytes[offset++];
    value |= (byte & 0x7f) << shift;
    if ((byte & 0x80) === 0) return [value, offset];
    shift += 7;
  }
};
const writeLeb = (value) => {
  const bytes = [];
  do {
    const next = value & 0x7f;
    value >>>= 7;
    bytes.push(next | (value ? 0x80 : 0));
  } while (value);
  return bytes;
};
// Rust v0 symbols (`_R...`) lead with mangled path-depth tags (`_RNvM`, `_RINvX`),
// scattering functions from the same module under plain lexical sort. Rewriting
// the symbol as `<crate::module::...>|<symbol>` lets
// `--reorder-functions-by-name` group related functions for gzip before
// `--strip-debug` removes the section.
export const rustNameSortKey = (name) => {
  if (!name.startsWith("_R")) return name;
  const buf = Buffer.from(name, "utf8");
  const len = buf.length;
  const isDigit = (b) => b >= 0x30 && b <= 0x39;
  const isBase62 = (b) =>
    (b >= 0x30 && b <= 0x39) || (b >= 0x41 && b <= 0x5a) || (b >= 0x61 && b <= 0x7a);
  const isAsciiAlpha = (b) => (b >= 0x41 && b <= 0x5a) || (b >= 0x61 && b <= 0x7a);

  const parseStrict = () => {
    let pos = 2;
    while (pos < len && isDigit(buf[pos])) pos++;
    const parts = [];

    const skipBase62 = () => {
      while (pos < len && isBase62(buf[pos])) pos++;
      if (pos >= len || buf[pos] !== 0x5f) return false;
      pos++;
      return true;
    };

    const parseDisambigOpt = () => {
      if (pos < len && buf[pos] === 0x73) {
        pos++;
        return skipBase62();
      }
      return true;
    };

    const parseIdent = () => {
      if (!parseDisambigOpt()) return false;
      if (pos < len && buf[pos] === 0x75) pos++;
      if (pos >= len || !isDigit(buf[pos])) return false;
      let n = 0;
      while (pos < len && isDigit(buf[pos])) {
        n = n * 10 + (buf[pos++] - 0x30);
        if (n > len) return false;
      }
      if (pos < len && buf[pos] === 0x5f) pos++;
      if (pos + n > len) return false;
      if (n > 0) parts.push(buf.subarray(pos, pos + n).toString("utf8"));
      pos += n;
      return true;
    };

    const parsePath = () => {
      if (pos >= len) return false;
      const tag = buf[pos++];
      switch (tag) {
        case 0x43: // C
          return parseIdent();
        case 0x4d: // M
          return parseDisambigOpt() && parsePath() && parseType();
        case 0x58: // X
          return parseDisambigOpt() && parsePath() && parseType() && parsePath();
        case 0x59: // Y
          return parseType() && parsePath();
        case 0x4e: // N
          if (pos >= len || !isAsciiAlpha(buf[pos])) return false;
          pos++;
          return parsePath() && parseIdent();
        case 0x49: // I
          if (!parsePath()) return false;
          while (pos < len && buf[pos] !== 0x45) {
            if (!parseGenericArg()) return false;
          }
          if (pos >= len || buf[pos] !== 0x45) return false;
          pos++;
          return true;
        case 0x42: // B
          return skipBase62();
        default:
          return false;
      }
    };

    const parseGenericArg = () => {
      if (pos >= len) return false;
      const b = buf[pos];
      if (b === 0x4c) {
        pos++;
        return skipBase62();
      }
      if (b === 0x4b) {
        pos++;
        return parseConst();
      }
      return parseType();
    };

    const parseConstData = () => {
      if (pos >= len) return false;
      if (buf[pos] === 0x70) {
        pos++;
        return true;
      }
      if (buf[pos] === 0x6e) pos++;
      let digits = 0;
      while (
        pos < len &&
        ((buf[pos] >= 0x30 && buf[pos] <= 0x39) || (buf[pos] >= 0x61 && buf[pos] <= 0x66))
      ) {
        pos++;
        digits++;
      }
      if (digits === 0 || pos >= len || buf[pos] !== 0x5f) return false;
      pos++;
      return true;
    };

    const parseConst = () => {
      if (pos >= len) return false;
      if (buf[pos] === 0x42) {
        pos++;
        return skipBase62();
      }
      if (buf[pos] === 0x70) {
        pos++;
        return true;
      }
      return parseType() && parseConstData();
    };

    const parseDynBounds = () => {
      if (pos < len && buf[pos] === 0x47) {
        pos++;
        if (!skipBase62()) return false;
      }
      while (pos < len && buf[pos] !== 0x45) {
        if (!parsePath()) return false;
        while (pos < len && buf[pos] === 0x70) {
          pos++;
          if (!parseIdent() || !parseType()) return false;
        }
      }
      if (pos >= len || buf[pos] !== 0x45) return false;
      pos++;
      return true;
    };

    const parseFnSig = () => {
      if (pos < len && buf[pos] === 0x47) {
        pos++;
        if (!skipBase62()) return false;
      }
      if (pos < len && buf[pos] === 0x55) pos++;
      if (pos < len && buf[pos] === 0x4b) {
        pos++;
        if (pos >= len) return false;
        if (buf[pos] === 0x43) {
          pos++;
        } else if (!parseIdent()) {
          return false;
        }
      }
      while (pos < len && buf[pos] !== 0x45) {
        if (!parseType()) return false;
      }
      if (pos >= len || buf[pos] !== 0x45) return false;
      pos++;
      return parseType();
    };

    const parseType = () => {
      if (pos >= len) return false;
      const b = buf[pos];
      if (b >= 0x61 && b <= 0x7a) {
        pos++;
        return true;
      }
      switch (b) {
        case 0x41: // A
          pos++;
          return parseType() && parseConst();
        case 0x53: // S
        case 0x50: // P
        case 0x4f: // O
          pos++;
          return parseType();
        case 0x52: // R
        case 0x51: // Q
          pos++;
          if (pos < len && buf[pos] === 0x4c) {
            pos++;
            if (!skipBase62()) return false;
          }
          return parseType();
        case 0x54: // T
          pos++;
          while (pos < len && buf[pos] !== 0x45) {
            if (!parseType()) return false;
          }
          if (pos >= len || buf[pos] !== 0x45) return false;
          pos++;
          return true;
        case 0x46: // F
          pos++;
          return parseFnSig();
        case 0x44: // D
          pos++;
          if (!parseDynBounds()) return false;
          if (pos >= len || buf[pos] !== 0x4c) return false;
          pos++;
          return skipBase62();
        case 0x42: // B
          pos++;
          return skipBase62();
        case 0x43:
        case 0x4d:
        case 0x58:
        case 0x59:
        case 0x4e:
        case 0x49:
          return parsePath();
        default:
          return false;
      }
    };

    if (!parsePath()) return null;
    if (pos < len && buf[pos] !== 0x2e && buf[pos] !== 0x24) {
      if (!parsePath()) return null;
    }
    if (pos < len && buf[pos] !== 0x2e && buf[pos] !== 0x24) return null;
    return parts;
  };

  const parseFallback = () => {
    const parts = [];
    let pos = 2;
    while (pos < len) {
      const b = buf[pos];
      if (b === 0x4e && pos + 1 < len && isAsciiAlpha(buf[pos + 1])) {
        pos += 2;
      } else if ((b === 0x42 || b === 0x4c || b === 0x73) && pos + 1 < len) {
        let p = pos + 1;
        while (p < len && isBase62(buf[p])) p++;
        if (p < len && buf[p] === 0x5f) {
          pos = p + 1;
        } else {
          pos++;
        }
      } else if (b === 0x75 && pos + 1 < len && isDigit(buf[pos + 1])) {
        pos++;
      } else if (isDigit(b)) {
        let n = 0;
        let p = pos;
        while (p < len && isDigit(buf[p])) {
          n = n * 10 + (buf[p++] - 0x30);
          if (n > len) break;
        }
        if (p < len && buf[p] === 0x5f) p++;
        if (p + n <= len) {
          if (n > 0) parts.push(buf.subarray(p, p + n).toString("utf8"));
          pos = p + n;
        } else {
          pos++;
        }
      } else if (b === 0x2e || b === 0x24) {
        break;
      } else {
        pos++;
      }
    }
    return parts;
  };

  const parts = parseStrict() ?? parseFallback();
  return parts.length ? `${parts.join("::")}|${name}` : name;
};
// Section 3 lists a type index per defined function. Imported functions
// occupy the first indices in the name section but have no entry here.
const functionTypes = (bytes, module) => {
  for (let pos = 8; pos < bytes.length;) {
    const id = bytes[pos++];
    const [len, body] = readLeb(bytes, pos);
    if (id === 3) {
      const imported = WebAssembly.Module.imports(module).filter((entry) => entry.kind === "function").length;
      let [count, offset] = readLeb(bytes, body);
      const types = Array.from({ length: imported + count });
      for (let i = imported; i < types.length; i++) {
        [types[i], offset] = readLeb(bytes, offset);
      }
      return types;
    }
    pos = body + len;
  }
  return [];
};

// Binaryen has assigned the shortest indices to the most frequently used
// functions. Group related bodies for gzip within each LEB128 index width.
const groupFunctionNames = (bytes, types) => {
  const chunks = [bytes.subarray(0, 8)];
  let pos = 8;
  while (pos < bytes.length) {
    const start = pos;
    const id = bytes[pos++];
    const [len, bodyStart] = readLeb(bytes, pos);
    const end = bodyStart + len;
    if (id === 0) {
      const [nameLen, nameStart] = readLeb(bytes, bodyStart);
      const sectionName = bytes.subarray(nameStart, nameStart + nameLen).toString("utf8");
      if (sectionName === "name") {
        let p = nameStart + nameLen;
        const subChunks = [];
        while (p < end) {
          const subStart = p;
          const sub = bytes[p++];
          const [subLen, subBody] = readLeb(bytes, p);
          const subEnd = subBody + subLen;
          if (sub === 1) {
            let [count, fp] = readLeb(bytes, subBody);
            const entries = [Buffer.from(writeLeb(count))];
            for (let i = 0; i < count; i++) {
              const [idx, fp2] = readLeb(bytes, fp);
              const [fnLen, fp3] = readLeb(bytes, fp2);
              const rawName = bytes.subarray(fp3, fp3 + fnLen).toString("utf8");
              const index = writeLeb(idx);
              // Binaryen assigns numeric names to anonymous helpers. Sort
              // those after the one- and two-byte groups, before wider ones.
              const prefix = index.length <= 2 ? "!" : "~";
              const signature = types[idx] === undefined ? "" : `${types[idx]}|`;
              const encoded = Buffer.from(`${prefix}${index.length}|${signature}${rustNameSortKey(rawName)}`, "utf8");
              entries.push(Buffer.from(index), Buffer.from(writeLeb(encoded.length)), encoded);
              fp = fp3 + fnLen;
            }
            const body = Buffer.concat(entries);
            subChunks.push(Buffer.from([1, ...writeLeb(body.length)]), body);
          } else {
            subChunks.push(bytes.subarray(subStart, subEnd));
          }
          p = subEnd;
        }
        const sectionBody = Buffer.concat([Buffer.from(writeLeb(4)), Buffer.from("name"), ...subChunks]);
        chunks.push(Buffer.from([0, ...writeLeb(sectionBody.length)]), sectionBody);
        pos = end;
        continue;
      }
    }
    chunks.push(bytes.subarray(start, end));
    pos = end;
  }
  return Buffer.concat(chunks);
};
const stripComponentTypeSections = (bytes) => {
  const chunks = [bytes.subarray(0, 8)];
  let pos = 8;
  let changed = false;
  while (pos < bytes.length) {
    const start = pos;
    const id = bytes[pos++];
    const [len, bodyStart] = readLeb(bytes, pos);
    const end = bodyStart + len;
    if (id === 0) {
      const [nameLen, nameStart] = readLeb(bytes, bodyStart);
      const name = bytes.subarray(nameStart, nameStart + nameLen).toString("utf8");
      if (name.startsWith("component-type:wit-bindgen:")) {
        changed = true;
        pos = end;
        continue;
      }
    }
    chunks.push(bytes.subarray(start, end));
    pos = end;
  }
  return changed ? Buffer.concat(chunks) : bytes;
};

const main = () => {
  const file = process.argv[2];
  if (!file || process.argv.length > 4 || (process.argv[3] && process.argv[3] !== "--vm")) {
    throw new Error("usage: node tools/wasm-dedup/index.mjs <module.wasm> [--vm]");
  }

  const version = execFileSync("wasm-opt", ["--version"], { encoding: "utf8" }).trim();
  if (!/^wasm-opt version 133(?:\s|$)/.test(version)) {
    throw new Error(`expected Binaryen 133, got ${version}; nix develop provides the pinned tool`);
  }

  // The VM benefits from inlining more single-use helpers. Keep the
  // compiler's smaller limit to preserve repetition for gzip.
  const vm = process.argv[3] === "--vm";
  const singleCallerLimit = vm ? "68" : "40";
  const before = readFileSync(file);
  const original = new WebAssembly.Module(before);
  const temporary = `${file}.${process.pid}.dedup`;
  const polished = `${file}.${process.pid}.dedup2`;
  try {
    // Merge similar bodies before local optimization obscures their shared structure.
    const hasNames = WebAssembly.Module.customSections(original, "name").length > 0;
    execFileSync("wasm-opt", [
      file, "--strip-dwarf",
      "--duplicate-function-elimination", "--merge-similar-functions", "--converge", "-Oz",
      "-ocimfs", singleCallerLimit,
      "--skip-pass=memory-packing",
      // Retain function names for the second pass only on named inputs.
      ...(hasNames ? ["--reorder-functions", "-g"] : ["--strip-debug"]),
      "--strip-producers",
      "-o", temporary,
    ], { stdio: "inherit" });
    if (hasNames) {
      const named = readFileSync(temporary);
      // Compiler helpers with the same signature often share prologues
      // and call sequences, even across Rust modules.
      writeFileSync(temporary, groupFunctionNames(named, vm ? [] : functionTypes(named, original)));
      execFileSync("wasm-opt", [
        temporary,
        "--vacuum", "--remove-unused-brs", "--merge-blocks",
        "--coalesce-locals-learning", "--reorder-locals", "-Oz",
        "-ocimfs", singleCallerLimit,
        "--skip-pass=memory-packing", "--reorder-functions-by-name", "--strip-debug",
        "-o", polished,
      ], { stdio: "inherit" });
    }
    const after = stripComponentTypeSections(readFileSync(hasNames ? polished : temporary));
    const optimized = new WebAssembly.Module(after);
    if (shape(optimized) !== shape(original)) throw new Error("WASM optimization changed imports or exports");
    if (metadata(optimized) !== metadata(original)) throw new Error("WASM optimization changed wasm-bindgen metadata");
    if (after.length > before.length) throw new Error("WASM optimization increased the artifact size");
    writeFileSync(temporary, after);
    renameSync(temporary, file);
    console.log(`WASM size optimization: ${before.length} → ${after.length} bytes (${version})`);
  } finally {
    rmSync(temporary, { force: true });
    rmSync(polished, { force: true });
  }
};

if (process.argv[1] === fileURLToPath(import.meta.url)) main();
