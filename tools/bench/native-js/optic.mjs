// Hand-written JavaScript counterpart of tools/bench/optic.fl.
// Algorithm differences: JavaScript has no standard optics package, so Lens, Prism,
// Optional and Traversal are written as plain objects of closures, and `rounds` uses a `while` loop.
const okRes = (val) => ({ isOk: true, val, err: undefined });
const errRes = (err) => ({ isOk: false, val: undefined, err });
const resBind = (f, r) => (r.isOk ? f(r.val) : r);
const resMapErr = (f, r) => (r.isOk ? r : errRes(f(r.err)));
const rootErr = (message) => ({ issues: [{ message, path: "(root)" }] });

const makeLens = (read, write) => ({ read, write });
const makePrism = (find, build) => ({ find, build });
const composeLens = (inner, outer) => ({
  read: (whole) => inner.read(outer.read(whole)),
  write: (part, whole) => outer.write(inner.write(part, outer.read(whole)), whole),
});
const lensOptional = (l) => ({
  find: (whole) => okRes(l.read(whole)),
  write: (part, whole) => okRes(l.write(part, whole)),
});
const prismOptional = (p) => ({
  find: p.find,
  write: (part, _whole) => okRes(p.build(part)),
});
const compose = (inner, outer) => ({
  find: (whole) => resBind(inner.find, outer.find(whole)),
  write: (part, whole) => {
    const r1 = resBind((mid) => inner.write(part, mid), outer.find(whole));
    return resBind((mid) => outer.write(mid, whole), r1);
  },
});
const traversal = (opt) => ({ opt });

const opticGet = (l, whole) => l.read(whole);
const getResult = (o, whole) => resMapErr(rootErr, o.find(whole));
const replaceResult = (o, part, whole) =>
  resMapErr(rootErr, resBind((_) => o.write(part, whole), o.find(whole)));
const replace = (o, part, whole) => {
  const r = replaceResult(o, part, whole);
  return r.isOk ? r.val : whole;
};
const modify = (o, f, whole) => {
  const r = o.find(whole);
  return r.isOk ? replace(o, f(r.val), whole) : whole;
};
const getAll = (t, whole) => {
  const r = t.opt.find(whole);
  return r.isOk ? r.val : [];
};
const modifyAll = (t, f, whole) => modify(t.opt, (xs) => xs.map(f), whole);

const size = 200000;
const corner = makeLens(
  (s) => s.corner,
  (c, s) => ({ id: s.id, corner: c, tags: s.tags }),
);
const xOf = makeLens(
  (p) => p.x,
  (x, p) => ({ x, y: p.y }),
);
const cornerX = composeLens(xOf, corner);
const even = makePrism(
  (n) => ((n % 2 | 0) === 0 ? okRes(n) : errRes("odd")),
  (n) => n,
);
const evenX = compose(prismOptional(even), lensOptional(cornerX));
const tags = traversal(
  lensOptional(
    makeLens(
      (s) => s.tags,
      (ts, s) => ({ id: s.id, corner: s.corner, tags: ts }),
    ),
  ),
);

const shapes = (seed) =>
  Array.from({ length: size }, (_, idx) => {
    const i = idx | 0;
    const x = ((Math.imul(i, 1103515245) + seed) | 0) % 1000003 | 0;
    return {
      id: i,
      corner: { x, y: x % 97 | 0 },
      tags: [x % 5 | 0, x % 7 | 0, x % 11 | 0],
    };
  });

const one = (shape) => {
  const moved = replace(lensOptional(cornerX), (opticGet(cornerX, shape) + 1) | 0, shape);
  const halved = modify(evenX, (x) => (x / 2) | 0, moved);
  const tagged = modifyAll(tags, (t) => (t + 1) | 0, halved);
  const r = getResult(evenX, tagged);
  const read = r.isOk ? r.val : 1;
  const tagSum = getAll(tags, tagged).reduce((acc, t) => (acc + t) | 0, 0);
  return (read + opticGet(cornerX, tagged) + tagSum) | 0;
};

const rounds = (left0, acc0) => {
  let left = left0 | 0;
  let acc = acc0 | 0;
  while (left !== 0) {
    acc = (acc + shapes(left).reduce((sum, s) => (sum + one(s)) | 0, 0)) | 0;
    left = (left - 1) | 0;
  }
  return acc;
};

process.stdout.write(`${rounds(3, 0)}\n`);
