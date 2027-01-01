// The statement about a published machine, from its rows alone. Nothing here
// reads a proof.

/** Why there is no theorem: one of the outcomes of `bind.mjs`, and a text. */
export class Stop extends Error {
  constructor(kind, why) {
    super(why);
    this.kind = kind;
  }
}

const unbound = (why) => {
  throw new Stop("unbound", why);
};

/** How a name of Flick is written in `Flick.Upload`. A name that is not here is an error. */
const NAMES = {
  Writing: "writing", Sealed: "sealed", Publishing: "publishing", Uncertain: "uncertain", Published: "published",
  Append: "append", Seal: "seal", Publish: "publish",
  Confirmed: "confirmed", Failed: "failed", Unknown: "unknown", FoundPublished: "found-published", FoundAbsent: "found-absent",
  Audit: "audit", Commit: "commit",
  GuardFailed: "guard-failed", Unhandled: "unhandled", Terminal: "terminated", Pending: "denied-pending",
};

const split = (text) => text.split(" ");

/** The rows as the machine printed them, checked against the graph that the compiler publishes. */
export const table = ({ text, graph }) => {
  const rows = text.replace(/\n$/, "").split("\n").map((line) => {
    const cells = line.split(" | ");
    if (cells.length !== 4) unbound(`not a row: ${line}`);
    const [from, input, to, rest] = cells;
    return to === "refused" ? { line, from, input, refusal: rest } : { line, from, input, to, sent: rest === "" ? [] : rest.split(", ") };
  });

  const inputs = [...graph.events, ...graph.completions].map((one) => one.name);
  const states = [...new Set(rows.map((row) => row.from))];
  const asked = new Set(rows.map((row) => `${row.from} | ${row.input}`));
  const each = [...new Set(rows.map((row) => row.input))];
  const ends = new Set(graph.states.filter((state) => state.terminal).map((state) => state.name));
  if (split(states[0])[0] !== graph.start) unbound(`the first state is ${states[0]}`);
  for (const name of inputs) if (!each.some((input) => split(input)[0] === name)) unbound(`no row has the input ${name}`);
  if (asked.size !== rows.length || rows.length !== states.length * each.length) unbound("an input is missing in a state, or there twice");
  for (const row of rows) {
    if (row.to !== undefined && !states.includes(row.to)) unbound(`no rows from ${row.to}`);
    const [state] = split(row.from);
    const [input] = split(row.input);
    const way = graph.transitions.find((one) => one.from === state && one.input === input);
    // The graph lists the ways that accept. The others follow from the block:
    // the end, a rule that rejects, and no rule.
    const refusals = way
      ? (way.rejected ?? [])
      : ends.has(state)
        ? ["Terminal"]
        : graph.rules.some((rule) => rule.state === state && rule.input === input && rule.target === "reject")
          ? graph.reasons.map((reason) => reason.name)
          : ["Unhandled"];
    const told =
      row.to === undefined
        ? refusals.includes(row.refusal)
        : (way?.accepted ?? []).some((end) => end.to === split(row.to)[0] && end.commands.join() === row.sent.map((one) => split(one)[0]).join());
    if (!told) unbound(`the graph does not have ${row.line}`);
  }

  // The laws of the statement, read off the rows: a broken one is refuted here
  // and not only left without a proof.
  for (const row of rows) {
    if (row.to === undefined) continue;
    if (ends.has(split(row.from)[0])) throw new Stop("refuted", `the end takes an input: ${row.line}`);
    if (split(row.input)[0] !== "Append" && split(row.to)[1] !== split(row.from)[1]) throw new Stop("refuted", `the bytes change: ${row.line}`);
  }
  return rows;
};

const named = (name) => {
  return NAMES[name] ?? unbound(`no name in Agda for ${name}`);
};

const state = (text) => {
  const [phase, bytes] = split(text);
  return `(${named(phase)} , num ${bytes})`;
};

const value = (text) => {
  const [name, held] = split(text);
  return held === undefined ? named(name) : `${named(name)} (num ${held})`;
};

const outcome = (row) =>
  row.to === undefined ? `rejected ${named(row.refusal)}` : `accepted ${state(row.to)} ${row.sent.length === 0 ? "[]" : `(${[...row.sent.map(value), "[]"].join(" ∷ ")})`}`;

export const statement = ({ digest, graph }, rows) => `-- Made by \`cubical/bind/bind.mjs --write\`. Do not edit.
--
-- The decisions of the machine \`${graph.name}\` of \`Shop.Upload\`, digest
-- ${digest},
-- and what is claimed of an implementation with numbers.
module Flick.Published where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.List
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using () renaming (fromℕ to num)
open import Cubical.Data.Unit using (Unit)
open import Flick.Protocol
open import Flick.Upload

record Row : Type where
  constructor row
  field
    from : Phase × Bytes
    input : Input
    outcome : Decision (Phase × Bytes) Command Reason

open Row public

rows : List Row
rows =
${rows.map((one) => `  row ${state(one.from)} ${split(one.input).length === 1 ? value(one.input) : `(${value(one.input)})`} (${outcome(one)}) ∷`).join("\n")}
  []

Every : {A : Type} → (A → Type) → List A → Type
Every P [] = Unit
Every P (x ∷ xs) = P x × Every P xs

-- Each row is a step of \`P\`, with its states written by \`at\`.

record Follows {S : Type} (P : Protocol S) : Type where
  field
    at : Phase × Bytes → S
    starts : at ${state(rows[0].from)} ≡ initial P
    answers : Every (λ r → onto at (outcome r) ≡ step P (at (from r)) (input r)) rows
    shows : Every (λ r → from r ≡ observe P (at (from r))) rows

open Follows public

appended : Input → Bool
appended (append _) = true
appended _ = false

Statement : Type
Statement =
  Follows coded
  × ((s : Code × Bytes) (i : Input) → terminal coded s ≡ true → refuses (step coded s i) ≡ true)
  × ((s t : Code × Bytes) (i : Input) (sent : List Command) →
      step coded s i ≡ accepted t sent → appended i ≡ false → snd (observe coded s) ≡ snd (observe coded t))
`;
