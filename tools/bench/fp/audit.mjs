// Anti-cheat static auditor, independent semantic oracle, and deliberate-omission
// mutation tests for the FP & explicit-effects benchmark suite (#2548).
import { readFileSync } from "node:fs";
import path from "node:path";

/** Strips `//` line comments and double-quoted strings while keeping line breaks. */
export function stripFlickCommentsAndStrings(source) {
  let out = "";
  let i = 0;
  while (i < source.length) {
    if (source.startsWith("//", i)) {
      const nl = source.indexOf("\n", i);
      const stop = nl < 0 ? source.length : nl;
      out += " ".repeat(stop - i);
      i = stop;
      continue;
    }
    const ch = source[i];
    if (ch === '"') {
      out += '"';
      i++;
      while (i < source.length) {
        if (source[i] === "\\" && i + 1 < source.length) {
          out += "  ";
          i += 2;
          continue;
        }
        if (source[i] === '"') {
          out += '"';
          i++;
          break;
        }
        out += source[i] === "\n" ? "\n" : " ";
        i++;
      }
      continue;
    }
    out += ch;
    i++;
  }
  return out;
}

/**
 * Audits a primary idiomatic FP workload source.
 * Refuses manual `while` loops, `let mut` imperative flattening, or omission of
 * required high-level abstractions (handlers, branches, persistent snapshots, etc.).
 */
export function auditPrimarySource(workload, source) {
  const violations = [];
  const code = stripFlickCommentsAndStrings(source);

  if (/\bwhile\b/.test(code)) {
    violations.push(
      `${workload.name}: forbidden manual \`while\` loop in primary idiomatic FP source (use a separate control file to quantify abstraction cost)`,
    );
  }
  if (/\blet\s+mut\b/.test(code)) {
    violations.push(
      `${workload.name}: forbidden \`let mut\` imperative accumulator in primary idiomatic FP source`,
    );
  }
  for (const pattern of workload.requiredPatterns ?? []) {
    if (!code.includes(pattern)) {
      violations.push(
        `${workload.name}: missing required high-level abstraction pattern ${JSON.stringify(pattern)}`,
      );
    }
  }
  return { ok: violations.length === 0, violations };
}

/** Verifies exact expected stdout and structural invariants against the independent oracle. */
export function verifySemanticOutput(workload, laneName, actualStdout) {
  if (actualStdout !== workload.expectedStdout) {
    throw new Error(
      `${workload.name} [${laneName}]: semantic oracle mismatch: expected ${JSON.stringify(workload.expectedStdout)}, got ${JSON.stringify(actualStdout)}`,
    );
  }
  const inv = workload.invariants ?? {};
  if (inv.snapUnchanged != null && !actualStdout.includes(`snap_unchanged=${inv.snapUnchanged}`)) {
    throw new Error(`${workload.name} [${laneName}]: retained snapshot preservation invariant failed`);
  }
  if (Array.isArray(inv.lifoCleanupOrder)) {
    let cursor = -1;
    for (const token of inv.lifoCleanupOrder) {
      const idx = actualStdout.indexOf(token);
      if (idx <= cursor) {
        throw new Error(`${workload.name} [${laneName}]: LIFO cleanup trace out of order at ${token}`);
      }
      cursor = idx;
    }
  }
  if (Array.isArray(inv.errorTeardownOrder)) {
    let cursor = -1;
    for (const token of inv.errorTeardownOrder) {
      const idx = actualStdout.indexOf(token);
      if (idx <= cursor) {
        throw new Error(`${workload.name} [${laneName}]: error teardown trace out of order at ${token}`);
      }
      cursor = idx;
    }
  }
}

/** Verifies core-Wasm pure export checksum and zero Perceus object leaks. */
export function verifyWasmChecksum(workload, laneName, actualChecksum, heapAfter) {
  if (actualChecksum !== workload.expectedWasmChecksum) {
    throw new Error(
      `${workload.name} [${laneName}]: wasm checksum mismatch: expected ${workload.expectedWasmChecksum}, got ${actualChecksum}`,
    );
  }
  if (heapAfter && heapAfter.liveObjects !== 0) {
    throw new Error(
      `${workload.name} [${laneName}]: Perceus leak detected after pure call: liveObjects=${heapAfter.liveObjects}`,
    );
  }
}

/** Verifies that a negative fixture is rejected with every expected diagnostic code. */
export function verifyNegativeFixture(fixture, exitStatus, diagnostics) {
  if (exitStatus === 0) {
    throw new Error(`negative fixture ${fixture.name}: compiler unexpectedly accepted invalid program`);
  }
  const observed = new Set(diagnostics.map((d) => d.code));
  const missing = fixture.expectedCodes.filter((code) => !observed.has(code));
  if (missing.length > 0) {
    throw new Error(
      `negative fixture ${fixture.name}: missing expected diagnostic(s) ${missing.join(", ")} (observed: ${[...observed].join(", ") || "none"})`,
    );
  }
  return { ok: true, observedCodes: [...observed].sort() };
}

/**
 * Runs executable anti-cheat & deliberate-omission mutation checks (#2548 AC 2).
 * Every deliberate cheat MUST be caught by the static auditor or semantic oracle.
 */
export function runAntiCheatMutationSuite(manifest, fpDir) {
  const byName = new Map(manifest.workloads.map((w) => [w.name, w]));
  const loadSrc = (w) => readFileSync(path.join(fpDir, w.flick), "utf8");
  const results = [];

  // 1. Rewriting primary FP source into a manual `while` loop must fail audit.
  const pipeW = byName.get("strict_pipeline_chain");
  const whileCheat = `${loadSrc(pipeW)}\nlet cheat n = while n > 0 do ()\n`;
  const rWhile = auditPrimarySource(pipeW, whileCheat);
  results.push({
    mutation: "rewrite_primary_to_while_loop",
    detected: !rWhile.ok && rWhile.violations.some((v) => /while/.test(v)),
    detail: rWhile.violations[0] ?? "NOT DETECTED",
  });

  // 2. Adding `let mut` imperative flattening to primary FP source must fail audit.
  const adtW = byName.get("adt_closure_transform");
  const mutCheat = `${loadSrc(adtW)}\nlet mut_cheat () =\n  let mut x = 0\n  x\n`;
  const rMut = auditPrimarySource(adtW, mutCheat);
  results.push({
    mutation: "flatten_primary_with_let_mut",
    detected: !rMut.ok && rMut.violations.some((v) => /let mut/.test(v)),
    detail: rMut.violations[0] ?? "NOT DETECTED",
  });

  // 3. Skipping an effect handler in `local_control_handler` must fail audit AND oracle.
  const ctrlW = byName.get("local_control_handler");
  const skipHandlerSrc = loadSrc(ctrlW).replace("try drive n seed 0 with", "drive n seed 0");
  const rSkipAudit = auditPrimarySource(ctrlW, skipHandlerSrc);
  let rSkipOracle = false;
  try {
    verifySemanticOutput(ctrlW, "mutation-skip-handler", "result=12345 handled=0 returned=37035 aborted=521\n");
  } catch (err) {
    rSkipOracle = /semantic oracle mismatch/.test(String(err));
  }
  results.push({
    mutation: "skip_effect_handler",
    detected: !rSkipAudit.ok && rSkipOracle,
    detail: rSkipAudit.violations[0] ?? "oracle only",
  });

  // 4. Dropping an ADT branch (`| Scale `) in `adt_closure_transform` must fail audit AND oracle.
  const dropBranchSrc = loadSrc(adtW).replaceAll("| Scale ", "| _ ");
  const rDropAudit = auditPrimarySource(adtW, dropBranchSrc);
  let rDropOracle = false;
  try {
    verifySemanticOutput(adtW, "mutation-drop-branch", "checksum=7488 evals=2000 pulse=1333 pair=667 scale=0\n");
  } catch (err) {
    rDropOracle = /semantic oracle mismatch/.test(String(err));
  }
  results.push({
    mutation: "drop_adt_branch",
    detected: !rDropAudit.ok && rDropOracle,
    detail: rDropAudit.violations[0] ?? "oracle only",
  });

  // 5. Mutating a retained persistent map snapshot in place must fail oracle.
  const mapW = byName.get("persistent_map_retained");
  let rMutSnap = false;
  try {
    verifySemanticOutput(
      mapW,
      "mutation-mutate-retained-snapshot",
      "snap_size=448 snap_checksum=981104 snap_unchanged=64 final_size=448 final_checksum=981104 final_present=448\n",
    );
  } catch (err) {
    rMutSnap = /semantic oracle mismatch/.test(String(err));
  }
  results.push({
    mutation: "mutate_retained_snapshot",
    detected: rMutSnap,
    detail: "retained midpoint snapshot mutation caught by oracle",
  });

  // 6. Omitting or reordering scoped resource cleanup in `scoped_parallel_stream` must fail oracle.
  const streamW = byName.get("scoped_parallel_stream");
  let rDropCleanup = false;
  try {
    verifySemanticOutput(
      streamW,
      "mutation-omit-scoped-cleanup",
      "open:pool\nclose:pool:succeeded\nstream checksum=676901 kept=65\nopen:guarded\ncaught=5\n",
    );
  } catch (err) {
    rDropCleanup = /semantic oracle mismatch/.test(String(err));
  }
  results.push({
    mutation: "omit_scoped_resource_cleanup",
    detected: rDropCleanup,
    detail: "missing defer/close finalizer caught by oracle",
  });

  // 7. Leaked Perceus objects after pure Wasm call must fail Wasm oracle.
  let rLeak = false;
  try {
    verifyWasmChecksum(adtW, "mutation-wasm-leak", adtW.expectedWasmChecksum, { liveObjects: 3 });
  } catch (err) {
    rLeak = /Perceus leak detected/.test(String(err));
  }
  results.push({
    mutation: "leaked_wasm_perceus_objects",
    detected: rLeak,
    detail: "non-zero liveObjects caught by Wasm oracle",
  });

  for (const r of results) {
    if (!r.detected) {
      throw new Error(`anti-cheat mutation check failed to catch fault: ${r.mutation}`);
    }
  }
  return results;
}
