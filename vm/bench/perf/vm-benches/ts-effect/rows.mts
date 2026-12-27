// Non-budgeted TypeScript + Effect comparison point for the Rows benchmark.
import { Effect } from "../../../../../packages/effect-ts/node_modules/effect/dist/index.js";

type Row = { readonly id: number; readonly price: number; readonly count: number; readonly total: number };

const recomputed = (passes: number, start: ReadonlyArray<Row>): ReadonlyArray<Row> => {
  let rows = start;
  for (let pass = passes; pass > 0; pass--) {
    rows = rows.map((r) => ({ ...r, total: (r.total + r.price * r.count + pass) % 10007 }));
  }
  return rows;
};

const program = Effect.sync(() => {
  const rows = Array.from({ length: 10_000 }, (_, i) => ({
    id: i,
    price: (i * 7) % 100,
    count: i % 13,
    total: 0,
  }));
  return recomputed(100, rows).reduce((sum, r) => sum + r.total, 0);
});
console.log(String(Effect.runSync(program)));
