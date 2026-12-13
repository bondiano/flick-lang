// Transformer and class Flick source templates shared by the quantified
// constraint runtime and solver fixture generators (#1982).

/** Formats a nested type application `layers[0] (layers[1] (... base))`. */
export function nestType(layers, base) {
  let acc = base;
  for (let i = layers.length - 1; i >= 0; i--) {
    const wrapped = acc.includes(" ") ? `(${acc})` : acc;
    acc = `${layers[i]} ${wrapped}`;
  }
  return acc;
}

/** Formats nested unary function applications `fn (fn (... arg))`. */
export function nestCall(fn, depth, arg) {
  let acc = arg;
  for (let i = 0; i < depth; i++) {
    acc = acc.includes(" ") ? `${fn} (${acc})` : `${fn} ${acc}`;
  }
  return acc;
}

/** Concrete transformer layers for stack depth `d`, outermost (0) to innermost (d-1). */
export function concreteLayers(depth, kind = "primary") {
  const layers = [];
  for (let i = 0; i < depth; i++) {
    if (kind === "primary") {
      layers.push(i % 2 === 0 ? "ReaderT Int" : "ExceptT String");
    } else if (kind === "alt") {
      layers.push(i % 2 === 0 ? "TagReaderT Int" : "TagExceptT String");
    } else if (kind === "bias") {
      if (i === depth - 1) layers.push("TallyT");
      else layers.push(i % 2 === 0 ? "ReaderT Int" : "ExceptT String");
    } else {
      throw new Error(`unknown stack kind: ${kind}`);
    }
  }
  return layers;
}

/** Generates a Flick expression that peels every concrete layer of `kind` at `depth` down to `Int`. */
export function unwrapExpr(expr, depth, kind = "primary") {
  const layers = concreteLayers(depth, kind);
  let cur = expr;
  const steps = [];
  for (let i = 0; i < layers.length; i++) {
    const v = `u${i}`;
    const layer = layers[i];
    if (layer === "ReaderT Int") {
      steps.push(`  let ${v} = run_reader ${cur} 1`);
    } else if (layer === "TagReaderT Int") {
      steps.push(`  let ${v} = run_tag_reader ${cur} 1`);
    } else if (layer === "ExceptT String") {
      steps.push(`  let ${v} = run_except ${cur}`);
    } else if (layer === "TagExceptT String") {
      steps.push(`  let ${v} = run_tag_except ${cur}`);
    } else if (layer === "TallyT") {
      steps.push(`  let ${v} = run_tally ${cur}`);
    }
    cur = v;
  }
  // Unwrap base Identity. Because `TallyT` sits innermost (when present), the
  // tuple `(inner, tally)` is outermost around any nested `Result String ...`.
  steps.push(`  let raw = run_id ${cur}`);
  const hasTally = layers.at(-1) === "TallyT";
  let val = "raw";
  if (hasTally) {
    steps.push(`  let (tally_inner, tally_cnt) = raw`);
    val = "tally_inner";
  }
  // Every ExceptT layer adds a Result wrapper; innermost ExceptT is outermost in the Result nesting.
  const resultCount = layers.filter(
    (l) => l === "ExceptT String" || l === "TagExceptT String",
  ).length;
  if (resultCount === 0) {
    steps.push(hasTally ? `  ${val} + tally_cnt` : `  ${val}`);
    return steps.join("\n");
  }
  let indent = "  ";
  let scrutinee = val;
  for (let r = 0; r < resultCount; r++) {
    const nextVar = `ok${r}`;
    steps.push(`${indent}match ${scrutinee} with`);
    steps.push(`${indent}| Err _ -> 0`);
    if (r === resultCount - 1) {
      steps.push(`${indent}| Ok ${nextVar} -> ${hasTally ? `${nextVar} + tally_cnt` : nextVar}`);
    } else {
      steps.push(`${indent}| Ok ${nextVar} ->`);
      indent += "  ";
      scrutinee = nextVar;
    }
  }
  return steps.join("\n");
}

export function classesSource({ includeExplicit = true, includeQuant = true } = {}) {
  const exports = [];
  const decls = [];
  if (includeExplicit) {
    exports.push("ExplicitTrans(..)");
    decls.push(`class ExplicitTrans (t : (Type -> Type) -> Type -> Type) =
  explicit_lift : forall c m a. Monad m => (m a)^c -> (t m a)^c`);
  }
  if (includeQuant) {
    exports.push("QuantTrans(..)");
    decls.push(`class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =
  quant_lift : forall c m a. Monad m => (m a)^c -> (t m a)^c`);
  }
  return `// Transformer classes separating explicit (Variants A/C) and quantified (Variants B/D) evidence.
module Bench.Classes exposing (${exports.join(", ")})

${decls.join("\n\n")}
`;
}

export function transDecls({ includeExplicit = true, includeQuant = true, includeDynamic = true } = {}) {
  const readerInstances = [];
  if (includeExplicit) {
    readerInstances.push(`instance ExplicitTrans (ReaderT r) =
  let explicit_lift ma = ReaderT (fun _ -> ma)`);
  }
  if (includeQuant) {
    readerInstances.push(`instance QuantTrans (ReaderT r) =
  let quant_lift ma = ReaderT (fun _ -> ma)`);
  }

  const exceptInstances = [];
  if (includeExplicit) {
    exceptInstances.push(`instance ExplicitTrans (ExceptT e) =
  let explicit_lift ma = ExceptT (map Ok ma)`);
  }
  if (includeQuant) {
    exceptInstances.push(`instance QuantTrans (ExceptT e) =
  let quant_lift ma = ExceptT (map Ok ma)`);
  }

  const base = `type Identity a = Identity a

run_id : Identity a -> a
let run_id (Identity x) = x

instance Functor Identity =
  let map f (Identity x) = Identity (f x)

instance Applicative Identity =
  let pure x = Identity x
  let map2 f (Identity a) (Identity b) = Identity (f a b)

instance Monad Identity =
  let flat_map f (Identity x) = f x

type ReaderT r (m : Type -> Type) a = ReaderT (r -> m a)

run_reader : (ReaderT r m a)^c -> r^d -> (m a)^(c + d)
let run_reader (ReaderT f) r = f r

instance Functor m => Functor (ReaderT r m) =
  let map f (ReaderT g) = ReaderT (fun r -> map f (g r))

instance Applicative m => Applicative (ReaderT r m) =
  let pure x = ReaderT (fun _ -> pure x)
  let map2 f left right = ReaderT (fun r -> map2 f (run_reader left r) (run_reader right r))

instance Monad m => Monad (ReaderT r m) =
  let flat_map f action =
    ReaderT (fun r -> do {
      x <- run_reader action r
      run_reader (f x) r
    })

${readerInstances.join("\n\n")}

type ExceptT e (m : Type -> Type) a = ExceptT (m (Result e a))

run_except : (ExceptT e m a)^c -> (m (Result e a))^c
let run_except (ExceptT ma) = ma

instance Functor m => Functor (ExceptT e m) =
  let map f (ExceptT ma) = ExceptT (map (Result.map f) ma)

instance Monad m => Applicative (ExceptT e m) =
  let pure x = ExceptT (pure (Ok x))
  let map2 f left right =
    ExceptT
      (do {
        first <- run_except left
        match first with
        | Err e -> pure (Err e)
        | Ok a -> do {
          second <- run_except right
          pure (map (f a) second)
        }
      })

instance Monad m => Monad (ExceptT e m) =
  let flat_map f action =
    ExceptT
      (do {
        res <- run_except action
        match res with
        | Err e -> pure (Err e)
        | Ok x -> run_except (f x)
      })

${exceptInstances.join("\n\n")}`;

  if (!includeDynamic) return base;

  const dyn = `

type TagReaderT r (m : Type -> Type) a = TagReaderT (r -> m a)

run_tag_reader : (TagReaderT r m a)^c -> r^d -> (m a)^(c + d)
let run_tag_reader (TagReaderT f) r = f r

instance Functor m => Functor (TagReaderT r m) =
  let map f (TagReaderT g) = TagReaderT (fun r -> map f (g r))

instance Applicative m => Applicative (TagReaderT r m) =
  let pure x = TagReaderT (fun _ -> pure x)
  let map2 f left right =
    TagReaderT (fun r -> map2 f (run_tag_reader left r) (run_tag_reader right r))

instance Monad m => Monad (TagReaderT r m) =
  let flat_map f action =
    TagReaderT (fun r -> do {
      x <- run_tag_reader action r
      run_tag_reader (f x) r
    })

instance QuantTrans (TagReaderT r) =
  let quant_lift ma = TagReaderT (fun _ -> ma)

type TagExceptT e (m : Type -> Type) a = TagExceptT (m (Result e a))

run_tag_except : (TagExceptT e m a)^c -> (m (Result e a))^c
let run_tag_except (TagExceptT ma) = ma

instance Functor m => Functor (TagExceptT e m) =
  let map f (TagExceptT ma) = TagExceptT (map (Result.map f) ma)

instance Monad m => Applicative (TagExceptT e m) =
  let pure x = TagExceptT (pure (Ok x))
  let map2 f left right =
    TagExceptT
      (do {
        first <- run_tag_except left
        match first with
        | Err e -> pure (Err e)
        | Ok a -> do {
          second <- run_tag_except right
          pure (map (f a) second)
        }
      })

instance Monad m => Monad (TagExceptT e m) =
  let flat_map f action =
    TagExceptT
      (do {
        res <- run_tag_except action
        match res with
        | Err e -> pure (Err e)
        | Ok x -> run_tag_except (f x)
      })

instance QuantTrans (TagExceptT e) =
  let quant_lift ma = TagExceptT (map Ok ma)

type TallyT (m : Type -> Type) a = TallyT (m (a, Int))

run_tally : (TallyT m a)^c -> (m (a, Int))^c
let run_tally (TallyT ma) = ma

instance Functor m => Functor (TallyT m) =
  let map f (TallyT ma) = TallyT (map (fun (a, n) -> (f a, n)) ma)

instance Applicative m => Applicative (TallyT m) =
  let pure x = TallyT (pure (x, 0))
  let map2 f (TallyT l) (TallyT r) =
    TallyT (map2 (fun (a, n1) (b, n2) -> (f a b, n1 + n2)) l r)

instance Monad m => Monad (TallyT m) =
  let flat_map f (TallyT ma) =
    TallyT
      (do {
        (a, n1) <- ma
        (b, n2) <- run_tally (f a)
        pure (b, n1 + n2)
      })

instance QuantTrans TallyT =
  let quant_lift ma = TallyT (map (_, 1) ma)`;

  return base + dyn;
}

export function transModuleSource({ includeExplicit = true, includeQuant = true, includeDynamic = true } = {}) {
  const dynExports = includeDynamic
    ? ",\n  TagReaderT(..),\n  run_tag_reader,\n  TagExceptT(..),\n  run_tag_except,\n  TallyT(..),\n  run_tally,"
    : ",";
  const classImports = [];
  if (includeExplicit) classImports.push("ExplicitTrans(..)");
  if (includeQuant) classImports.push("QuantTrans(..)");
  return `// Transformer implementations shared identically across variants.
module Bench.Trans exposing (
  Identity(..),
  run_id,
  ReaderT(..),
  run_reader,
  ExceptT(..),
  run_except${dynExports}
)

import Bench.Classes exposing (${classImports.join(", ")})

${transDecls({ includeExplicit, includeQuant, includeDynamic })}
`;
}
