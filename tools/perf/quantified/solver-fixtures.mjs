// Compile-time solver stress fixture generator for quantified superclasses (#1982).
import { classesSource, nestCall, nestType } from "./templates.mjs";

/**
 * Generates compile-time solver stress fixtures for:
 *   - `pass`:           clean quantified superclass resolution at `depth` & `repeats`
 *   - `missing`:        missing base `Monad m` obligation -> expected `FLICK-C001`
 *   - `overlap_quant`:  two distinct quantified superclasses matching `Monad (t m)` -> expected `FLICK-C003`
 *   - `overlap_global`: quantified superclass overlapping global `Monad (BoxT m)` -> expected `FLICK-C003`
 */
export function generateSolverProject({
  kind,
  depth = 4,
  repeats = 1,
  importedClasses = true,
} = {}) {
  if (!["pass", "missing", "overlap_quant", "overlap_global"].includes(kind)) {
    throw new Error(`unknown solver case kind: ${kind}`);
  }
  const manifest = `schema-version = 1

[project]
kind = "lib"
source-dir = "src"

[dependencies]
std = "0.5.0"
`;
  const tVars = Array.from({ length: depth }, (_, i) => `t${i}`);
  const genericStack = nestType(tVars, "m");
  const lifted = nestCall("quant_lift", depth, "action");
  const expectedError =
    kind === "pass" ? null : kind === "missing" ? "FLICK-C001" : "FLICK-C003";

  if (kind === "pass" || kind === "missing") {
    const ctx =
      kind === "pass"
        ? [...tVars.map((t) => `QuantTrans ${t}`), "Monad m"].join(", ")
        : tVars.map((t) => `QuantTrans ${t}`).join(", ");
    const fns = [];
    for (let r = 0; r < repeats; r++) {
      fns.push(`solve_${r} : (${ctx}) => Int -> (m Int)^c -> (${genericStack} Int)^c`);
      fns.push(`let solve_${r} fee action = do {`);
      fns.push(`  subtotal <- ${lifted}`);
      fns.push(`  pure (subtotal + fee)`);
      fns.push(`}`);
      fns.push("");
    }
    const exports = Array.from({ length: repeats }, (_, r) => `solve_${r}`).join(", ");
    if (importedClasses) {
      return {
        expectedError,
        files: {
          "flick.toml": manifest,
          "src/Bench/Classes.fl": classesSource({ includeExplicit: false, includeQuant: true }),
          "src/Bench/SolverCase.fl": `module Bench.SolverCase exposing (${exports})

import Bench.Classes exposing (QuantTrans(..))

${fns.join("\n")}`,
        },
      };
    }
    return {
      expectedError,
      files: {
        "flick.toml": manifest,
        "src/Bench/SolverCase.fl": `module Bench.SolverCase exposing (${exports})

class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =
  quant_lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

${fns.join("\n")}`,
      },
    };
  }

  if (kind === "overlap_quant") {
    const classDecls = `class (forall m. Monad m => Monad (t m)) => TransA (t : (Type -> Type) -> Type -> Type) =
  lift_a : forall c m a. Monad m => (m a)^c -> (t m a)^c

class (forall m. Applicative m => Monad (t m)) => TransB (t : (Type -> Type) -> Type -> Type) =
  lift_b : forall c m a. Applicative m => (m a)^c -> (t m a)^c`;
    const ctx = [...tVars.map((t) => `TransA ${t}`), `TransB ${tVars[0]}`, "Monad m"].join(", ");
    const liftedA = nestCall("lift_a", depth, "action");
    const fns = [];
    for (let r = 0; r < repeats; r++) {
      fns.push(`conflict_${r} : (${ctx}) => Int -> (m Int)^c -> (${genericStack} Int)^c`);
      fns.push(`let conflict_${r} fee action = do {`);
      fns.push(`  subtotal <- ${liftedA}`);
      fns.push(`  pure (subtotal + fee)`);
      fns.push(`}`);
      fns.push("");
    }
    const exports = Array.from({ length: repeats }, (_, r) => `conflict_${r}`).join(", ");
    if (importedClasses) {
      return {
        expectedError,
        files: {
          "flick.toml": manifest,
          "src/Bench/OverlapClasses.fl": `module Bench.OverlapClasses exposing (TransA(..), TransB(..))\n\n${classDecls}\n`,
          "src/Bench/SolverCase.fl": `module Bench.SolverCase exposing (${exports})

import Bench.OverlapClasses exposing (TransA(..), TransB(..))

${fns.join("\n")}`,
        },
      };
    }
    return {
      expectedError,
      files: {
        "flick.toml": manifest,
        "src/Bench/SolverCase.fl": `module Bench.SolverCase exposing (${exports})

${classDecls}

${fns.join("\n")}`,
      },
    };
  }

  // overlap_global: quantified superclass `QuantTrans BoxT` overlaps global `instance Monad m => Monad (BoxT m)`.
  const boxDecls = `type BoxT (m : Type -> Type) a = BoxT (m a)

instance Functor m => Functor (BoxT m) =
  let map f (BoxT ma) = BoxT (map f ma)

instance Applicative m => Applicative (BoxT m) =
  let pure x = BoxT (pure x)
  let map2 f (BoxT a) (BoxT b) = BoxT (map2 f a b)

instance Monad m => Monad (BoxT m) =
  let flat_map f (BoxT ma) = BoxT (flat_map (fun a -> match f a with | BoxT mb -> mb) ma)

instance QuantTrans BoxT =
  let quant_lift ma = BoxT ma`;
  const innerVars = tVars.slice(1);
  const stackWithBox = nestType(["BoxT", ...innerVars], "m");
  const ctx = ["QuantTrans BoxT", ...innerVars.map((t) => `QuantTrans ${t}`), "Monad m"].join(", ");
  const fns = [];
  for (let r = 0; r < repeats; r++) {
    fns.push(`conflict_${r} : (${ctx}) => Int -> (m Int)^c -> (${stackWithBox} Int)^c`);
    fns.push(`let conflict_${r} fee action = do {`);
    fns.push(`  subtotal <- ${lifted}`);
    fns.push(`  pure (subtotal + fee)`);
    fns.push(`}`);
    fns.push("");
  }
  const exports = Array.from({ length: repeats }, (_, r) => `conflict_${r}`).join(", ");
  if (importedClasses) {
    return {
      expectedError,
      files: {
        "flick.toml": manifest,
        "src/Bench/Classes.fl": classesSource(),
        "src/Bench/BoxT.fl": `module Bench.BoxT exposing (BoxT(..))\n\nimport Bench.Classes exposing (QuantTrans(..))\n\n${boxDecls}\n`,
        "src/Bench/SolverCase.fl": `module Bench.SolverCase exposing (${exports})

import Bench.Classes exposing (QuantTrans(..))
import Bench.BoxT exposing (BoxT(..))

${fns.join("\n")}`,
      },
    };
  }
  return {
    expectedError,
    files: {
      "flick.toml": manifest,
      "src/Bench/SolverCase.fl": `module Bench.SolverCase exposing (${exports})

class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =
  quant_lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

${boxDecls}

${fns.join("\n")}`,
    },
  };
}
