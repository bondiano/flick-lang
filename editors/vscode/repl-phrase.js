// Zero-dependency Flick lexical + bracket/string/comment + column-0 layout phrase extractor.
// Produces 0-based UTF-16 LSP ranges matching `flick/src/repl/listen/phrase.rs`.

const CONTINUATION_START_WORDS = new Set([
  "|",
  "else",
  "then",
  "catch",
  "deriving",
  "where",
  "in",
]);

const CONTINUATION_END_TOKENS = new Set([
  "=",
  "->",
  "=>",
  "with",
  "then",
  "else",
  "do",
  "in",
  "|>",
  "<|",
  "++",
  "+",
  "-",
  "*",
  "/",
  "&&",
  "||",
]);

const RESERVED_NON_SIGNATURE_HEADS = new Set([
  "module",
  "import",
  "let",
  "type",
  "opaque",
  "class",
  "instance",
  "service",
  "error",
  "foreign",
  "if",
  "then",
  "else",
  "match",
  "with",
  "try",
  "catch",
  "fun",
  "for",
  "do",
  "in",
  "task",
  "await",
  "lazy",
  "scope",
  "provide",
  "ignore",
  "todo",
  "echo",
  "assert",
  "true",
  "false",
  "not",
  "none",
  "where",
  "deriving",
  "forall",
]);

function isIdentStart(ch) {
  return (ch >= "a" && ch <= "z") || (ch >= "A" && ch <= "Z") || ch === "_";
}

function isIdentContinue(ch) {
  return isIdentStart(ch) || (ch >= "0" && ch <= "9");
}

function isLowerIdent(word) {
  return word.length > 0 && ((word[0] >= "a" && word[0] <= "z") || word[0] === "_");
}

function computeLines(source) {
  const lines = [];
  let start = 0;
  for (let i = 0; i < source.length; i++) {
    if (source[i] === "\n") {
      const end = i > start && source[i - 1] === "\r" ? i - 1 : i;
      lines.push({ start, end });
      start = i + 1;
    }
  }
  if (start < source.length) {
    const end = source[source.length - 1] === "\r" ? source.length - 1 : source.length;
    lines.push({ start, end });
  }
  return lines;
}

function lineIndexAt(lines, offset) {
  let lo = 0;
  let hi = lines.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (lines[mid].start <= offset) {
      if (mid + 1 === lines.length || lines[mid + 1].start > offset) {
        return mid;
      }
      lo = mid + 1;
    } else {
      hi = mid - 1;
    }
  }
  return 0;
}

function scanLexTokens(source) {
  const tokens = [];
  let i = 0;
  const n = source.length;

  while (i < n) {
    const ch = source[i];
    if (ch === "\n") {
      tokens.push({ kind: "newline", start: i, end: i + 1, text: "\n" });
      i += 1;
      continue;
    }
    if (ch === " " || ch === "\t" || ch === "\r") {
      const start = i;
      while (i < n && (source[i] === " " || source[i] === "\t" || source[i] === "\r")) {
        i += 1;
      }
      tokens.push({ kind: "ws", start, end: i, text: source.slice(start, i) });
      continue;
    }

    // Line comments & `///` doc comments.
    if (ch === "/" && i + 1 < n && source[i + 1] === "/") {
      const start = i;
      const isDoc = i + 2 < n && source[i + 2] === "/" && (i + 3 >= n || source[i + 3] !== "/");
      while (i < n && source[i] !== "\n") {
        i += 1;
      }
      tokens.push({ kind: isDoc ? "doc" : "comment", start, end: i, text: source.slice(start, i) });
      continue;
    }

    // Nested block comments `/* ... */`.
    if (ch === "/" && i + 1 < n && source[i + 1] === "*") {
      const start = i;
      i += 2;
      let commentDepth = 1;
      while (i < n && commentDepth > 0) {
        if (source[i] === "/" && i + 1 < n && source[i + 1] === "*") {
          commentDepth += 1;
          i += 2;
        } else if (source[i] === "*" && i + 1 < n && source[i + 1] === "/") {
          commentDepth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      tokens.push({ kind: "comment", start, end: i, text: source.slice(start, i) });
      continue;
    }

    // Triple-quoted multiline strings `"""..."""`.
    if (ch === '"' && source.startsWith('"""', i)) {
      const start = i;
      i += 3;
      let quotes = 0;
      while (i < n && quotes < 3) {
        if (source[i] === '"') {
          quotes += 1;
          i += 1;
        } else {
          quotes = 0;
          if (source[i] === "\\" && i + 1 < n) {
            i += 2;
          } else {
            i += 1;
          }
        }
      }
      tokens.push({ kind: "string", start, end: i, text: source.slice(start, i) });
      continue;
    }

    // Raw strings `r"..."`, `r#"..."#`.
    if (ch === "r" && i + 1 < n && (source[i + 1] === '"' || source[i + 1] === "#")) {
      let j = i + 1;
      let hashes = 0;
      while (j < n && source[j] === "#") {
        hashes += 1;
        j += 1;
      }
      if (j < n && source[j] === '"') {
        const start = i;
        i = j + 1;
        const closer = `"${"#".repeat(hashes)}`;
        const found = source.indexOf(closer, i);
        i = found === -1 ? n : found + closer.length;
        tokens.push({ kind: "string", start, end: i, text: source.slice(start, i) });
        continue;
      }
    }

    // Standard strings `"..."` with `\{...}` interpolation support.
    if (ch === '"') {
      const start = i;
      i += 1;
      let interpBraceDepth = 0;
      while (i < n) {
        const c = source[i];
        if (interpBraceDepth > 0) {
          if (c === "{") {
            interpBraceDepth += 1;
            i += 1;
          } else if (c === "}") {
            interpBraceDepth -= 1;
            i += 1;
          } else if (c === '"') {
            // Nested string inside interpolation.
            i += 1;
            while (i < n && source[i] !== '"') {
              i += source[i] === "\\" && i + 1 < n ? 2 : 1;
            }
            if (i < n) i += 1;
          } else if (c === "\n") {
            break;
          } else {
            i += 1;
          }
          continue;
        }
        if (c === "\\" && i + 1 < n) {
          if (source[i + 1] === "{") {
            interpBraceDepth = 1;
          }
          i += 2;
          continue;
        }
        if (c === '"') {
          i += 1;
          break;
        }
        if (c === "\n") {
          break;
        }
        i += 1;
      }
      tokens.push({ kind: "string", start, end: i, text: source.slice(start, i) });
      continue;
    }

    // Char literal `'a'` / `'\n'` vs label `'lbl`.
    if (ch === "'") {
      const start = i;
      if (i + 1 < n && source[i + 1] === "\\") {
        let j = i + 2;
        if (j < n && source[j] === "u" && j + 1 < n && source[j + 1] === "{") {
          const closeBrace = source.indexOf("}", j + 2);
          if (closeBrace !== -1 && source[closeBrace + 1] === "'") {
            i = closeBrace + 2;
            tokens.push({ kind: "code", start, end: i, text: source.slice(start, i) });
            continue;
          }
        } else if (j + 1 < n && source[j + 1] === "'") {
          i = j + 2;
          tokens.push({ kind: "code", start, end: i, text: source.slice(start, i) });
          continue;
        }
      } else if (i + 2 < n && source[i + 1] !== "'" && source[i + 1] !== "\n" && source[i + 2] === "'") {
        i += 3;
        tokens.push({ kind: "code", start, end: i, text: source.slice(start, i) });
        continue;
      }
      i += 1;
      while (i < n && isIdentContinue(source[i])) {
        i += 1;
      }
      tokens.push({ kind: "code", start, end: i, text: source.slice(start, i) });
      continue;
    }

    // Attributes `@name` / `@pkg.name`.
    if (ch === "@") {
      const start = i;
      i += 1;
      while (i < n && (isIdentContinue(source[i]) || source[i] === ".")) {
        i += 1;
      }
      tokens.push({ kind: "attr", start, end: i, text: source.slice(start, i) });
      continue;
    }

    // Brackets.
    if (ch === "(" || ch === "[" || ch === "{") {
      tokens.push({ kind: "open", start: i, end: i + 1, text: ch });
      i += 1;
      continue;
    }
    if (ch === ")" || ch === "]" || ch === "}") {
      tokens.push({ kind: "close", start: i, end: i + 1, text: ch });
      i += 1;
      continue;
    }

    // Identifiers and keywords.
    if (isIdentStart(ch)) {
      const start = i;
      i += 1;
      while (i < n && isIdentContinue(source[i])) {
        i += 1;
      }
      tokens.push({ kind: "word", start, end: i, text: source.slice(start, i) });
      continue;
    }

    // Numbers.
    if (ch >= "0" && ch <= "9") {
      const start = i;
      i += 1;
      while (i < n && /[0-9a-zA-Z_.]/.test(source[i])) {
        i += 1;
      }
      tokens.push({ kind: "code", start, end: i, text: source.slice(start, i) });
      continue;
    }

    // Multi-character operators.
    const two = source.slice(i, i + 2);
    const three = source.slice(i, i + 3);
    if (three === "..." || three === "..<") {
      tokens.push({ kind: "op", start: i, end: i + 3, text: three });
      i += 3;
      continue;
    }
    if (
      two === "->" ||
      two === "<-" ||
      two === "=>" ||
      two === "==" ||
      two === "!=" ||
      two === "<=" ||
      two === ">=" ||
      two === "|>" ||
      two === "<|" ||
      two === ">>" ||
      two === "<<" ||
      two === "||" ||
      two === "&&" ||
      two === "++" ||
      two === "**" ||
      two === ".." ||
      two === ".?"
    ) {
      tokens.push({ kind: "op", start: i, end: i + 2, text: two });
      i += 2;
      continue;
    }

    tokens.push({ kind: "op", start: i, end: i + 1, text: ch });
    i += 1;
  }

  return tokens;
}

function analyzeLines(source) {
  const lines = computeLines(source);
  const infos = lines.map((line) => ({
    start: line.start,
    end: line.end,
    depthAtStart: 0,
    continuedTokenAtStart: false,
    startsProvideBody: false,
    indent: null,
    role: "blank",
    firstCode: null,
    secondCode: null,
    lastCode: null,
    isSignature: false,
    firstCodeIsPrivateModule: false,
    hasTopLevelEq: false,
    hasTopLevelExposing: false,
  }));

  const tokens = scanLexTokens(source);
  let depth = 0;
  let pendingProvide = false;
  const depthRecorded = new Array(infos.length).fill(false);
  const sigTokens = Array.from({ length: infos.length }, () => []);
  const firstNonWs = new Array(infos.length).fill(null);

  for (const tok of tokens) {
    if (tok.start >= source.length) break;
    const startLine = lineIndexAt(lines, tok.start);
    const endLine = tok.end > tok.start ? lineIndexAt(lines, tok.end - 1) : startLine;

    if (!depthRecorded[startLine]) {
      infos[startLine].depthAtStart = depth;
      depthRecorded[startLine] = true;
    }
    if (endLine > startLine && tok.kind !== "newline") {
      for (let l = startLine + 1; l <= endLine; l++) {
        infos[l].continuedTokenAtStart = true;
        if (!depthRecorded[l]) {
          infos[l].depthAtStart = depth;
          depthRecorded[l] = true;
        }
      }
    }

    if (tok.kind !== "ws" && tok.kind !== "newline") {
      if (infos[startLine].indent === null) {
        infos[startLine].indent = tok.start - infos[startLine].start;
      }
      if (firstNonWs[startLine] === null) {
        firstNonWs[startLine] = tok.kind;
      }
    }

    if (tok.kind !== "ws" && tok.kind !== "newline" && tok.kind !== "comment" && tok.kind !== "doc") {
      if (depth === 0) {
        // A provider list can end with its opening brace back at column zero.
        const info = infos[startLine];
        if (tok.start === info.start) {
          info.startsProvideBody = pendingProvide && tok.text === "{";
          pendingProvide = false;
        }
        if (tok.text === "{") pendingProvide = false;
        if (tok.text === "provide" && sigTokens[startLine].at(-1)?.text !== ".") pendingProvide = true;
        if (tok.kind === "op" && tok.text === "=") {
          infos[startLine].hasTopLevelEq = true;
        }
        if (tok.kind === "word" && tok.text === "exposing") {
          infos[startLine].hasTopLevelExposing = true;
        }
      }
      sigTokens[startLine].push(tok);
    }

    if (tok.kind === "open") {
      depth += 1;
    } else if (tok.kind === "close") {
      depth = Math.max(0, depth - 1);
    }
  }

  let runningDepth = 0;
  for (let idx = 0; idx < infos.length; idx++) {
    if (depthRecorded[idx]) {
      runningDepth = infos[idx].depthAtStart;
    } else {
      infos[idx].depthAtStart = runningDepth;
    }
  }

  for (let idx = 0; idx < infos.length; idx++) {
    const info = infos[idx];
    const row = sigTokens[idx];
    if (row.length > 0) {
      info.firstCode = row[0];
      info.secondCode = row[1] ?? null;
      info.lastCode = row[row.length - 1];
      if (row[0].kind === "attr") {
        info.role = "attr";
      } else {
        info.role = "code";
        if (row[0].kind === "word" && row[0].text === "private" && row[1]?.kind === "word" && row[1].text === "module") {
          info.firstCodeIsPrivateModule = true;
        }
        if (
          row[0].kind === "word" &&
          isLowerIdent(row[0].text) &&
          !RESERVED_NON_SIGNATURE_HEADS.has(row[0].text) &&
          row[1]?.kind === "op" &&
          row[1].text === ":" &&
          !info.hasTopLevelEq
        ) {
          info.isSignature = true;
        }
      }
    } else if (firstNonWs[idx] === null) {
      info.role = "blank";
    } else if (firstNonWs[idx] === "doc") {
      info.role = "doc";
    } else {
      info.role = "comment";
    }
  }

  return infos;
}

function startsContinuation(info) {
  return info.startsProvideBody || (info.firstCode !== null && CONTINUATION_START_WORDS.has(info.firstCode.text));
}

function endsWithOpenContinuation(info) {
  return info.lastCode !== null && CONTINUATION_END_TOKENS.has(info.lastCode.text);
}

function isModuleHead(info) {
  return (
    info.role === "code" &&
    ((info.firstCode?.kind === "word" && info.firstCode.text === "module") || info.firstCodeIsPrivateModule)
  );
}

function extractTopLevelPhrases(source) {
  if (!source) {
    return [];
  }
  const lines = analyzeLines(source);
  const phrases = [];
  let i = 0;

  while (i < lines.length) {
    const first = lines[i];
    if (first.role === "blank" || first.role === "comment") {
      i += 1;
      continue;
    }

    const startLine = i;
    let endLine = i;
    let lastNonBlank = i;
    let phase = first.role === "doc" || first.role === "attr" ? "meta" : first.isSignature ? "sig" : "body";
    let hasCode = first.role === "code";
    let firstCodeIsModule = isModuleHead(first);
    let hasExposing = first.hasTopLevelExposing;
    let hasTopEq = first.hasTopLevelEq;

    let j = i + 1;
    while (j < lines.length) {
      const line = lines[j];
      if (line.depthAtStart > 0 || line.continuedTokenAtStart) {
        if (line.role === "code" && !hasCode) {
          hasCode = true;
          firstCodeIsModule = isModuleHead(line);
        }
        hasExposing = hasExposing || line.hasTopLevelExposing;
        hasTopEq = hasTopEq || line.hasTopLevelEq;
        endLine = j;
        if (line.role !== "blank") lastNonBlank = j;
        j += 1;
        continue;
      }

      if (line.role === "blank") {
        let nextNonBlank = -1;
        for (let k = j + 1; k < lines.length; k++) {
          if (lines[k].role !== "blank") {
            nextNonBlank = k;
            break;
          }
        }
        if (
          nextNonBlank !== -1 &&
          ((lines[nextNonBlank].indent ?? 0) > 0 || startsContinuation(lines[nextNonBlank]))
        ) {
          j += 1;
          continue;
        }
        break;
      }

      if ((line.indent ?? 0) > 0) {
        if (line.role === "code" && !hasCode) {
          hasCode = true;
          firstCodeIsModule = isModuleHead(line);
        }
        hasExposing = hasExposing || line.hasTopLevelExposing;
        hasTopEq = hasTopEq || line.hasTopLevelEq;
        endLine = j;
        lastNonBlank = j;
        j += 1;
        continue;
      }

      if (line.role === "comment") {
        break;
      }

      if (startsContinuation(line)) {
        hasExposing = hasExposing || line.hasTopLevelExposing;
        hasTopEq = hasTopEq || line.hasTopLevelEq;
        endLine = j;
        lastNonBlank = j;
        j += 1;
        continue;
      }

      if (phase === "meta") {
        if (line.role === "code") {
          if (!hasCode) {
            hasCode = true;
            firstCodeIsModule = isModuleHead(line);
          }
          phase = line.isSignature ? "sig" : "body";
        }
        hasExposing = hasExposing || line.hasTopLevelExposing;
        hasTopEq = hasTopEq || line.hasTopLevelEq;
        endLine = j;
        lastNonBlank = j;
        j += 1;
      } else if (phase === "sig") {
        if (line.firstCode?.kind === "word" && (line.firstCode.text === "let" || line.firstCode.text === "foreign")) {
          phase = "body";
          hasExposing = hasExposing || line.hasTopLevelExposing;
          hasTopEq = hasTopEq || line.hasTopLevelEq;
          endLine = j;
          lastNonBlank = j;
          j += 1;
        } else if (line.role === "doc" || line.role === "attr") {
          endLine = j;
          lastNonBlank = j;
          j += 1;
        } else {
          break;
        }
      } else if (line.role === "code" && endsWithOpenContinuation(lines[lastNonBlank])) {
        hasExposing = hasExposing || line.hasTopLevelExposing;
        hasTopEq = hasTopEq || line.hasTopLevelEq;
        endLine = j;
        lastNonBlank = j;
        j += 1;
      } else {
        break;
      }
    }

    i = j;

    if (!hasCode) continue;
    if (firstCodeIsModule && hasExposing && !hasTopEq) continue;

    const startOffset = lines[startLine].start;
    const endOffset = lines[endLine].end;
    const text = source.slice(startOffset, endOffset);
    if (!text.trim()) continue;

    phrases.push({
      text,
      startLine,
      endLine,
      range: {
        start: { line: startLine, character: 0 },
        end: { line: endLine, character: lines[endLine].end - lines[endLine].start },
      },
    });
  }

  return phrases;
}

function phraseAtLine(source, line) {
  const phrases = extractTopLevelPhrases(source);
  for (const phrase of phrases) {
    if (phrase.startLine <= line && line <= phrase.endLine) {
      return phrase;
    }
  }
  return null;
}

module.exports = {
  extractTopLevelPhrases,
  phraseAtLine,
};
