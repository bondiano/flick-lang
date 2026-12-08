// Hand-written JavaScript counterpart of tools/bench/console.fl.
// Algorithm differences: writes each line directly to `process.stdout.write`.
let i = 0;
while (i < 100000) {
  process.stdout.write("line\n");
  i = (i + 1) | 0;
}
