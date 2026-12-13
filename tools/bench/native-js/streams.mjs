// Hand-written JavaScript counterpart of tools/bench/streams/src/App/Main.fl.
// Algorithm differences: plain loop for the pure range/map/filter/fold part,
// and async generators for the effectful Ref stage and queue-backed source (#1081).
const purePart = () => {
  let acc = 0;
  for (let x = 1; x <= 1000000; x++) {
    const y = (Math.imul(x, 3) + 1) | 0;
    if ((y % 2 | 0) === 0) acc = (acc + y) | 0;
  }
  return acc;
};

async function* effectSource() {
  let state = 0;
  for (let x = 1; x <= 200000; x++) {
    state = (state + x) | 0;
    yield state;
  }
}

const effectPart = async () => {
  let acc = 0;
  for await (const v of effectSource()) {
    acc = (acc + v) | 0;
  }
  return acc;
};

async function* queueSource() {
  const batchSize = 256;
  const total = 100000;
  for (let i = 1; i <= total; i += batchSize) {
    const hi = i + batchSize - 1 > total ? total : i + batchSize - 1;
    const batch = [];
    for (let k = i; k <= hi; k++) batch.push(k);
    yield batch;
  }
}

const queuePart = async () => {
  let acc = 0;
  for await (const batch of queueSource()) {
    for (let i = 0; i < batch.length; i++) {
      acc = (acc + batch[i]) | 0;
    }
  }
  return acc;
};

const a = purePart();
const b = await effectPart();
const c = await queuePart();
process.stdout.write(`${a} ${b} ${c}\n`);
