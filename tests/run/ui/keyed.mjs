// What a source of keyed changes and its query leave outside the program.
let looks = 0;
const sources = [];

/** `value`, counted: how often the query looked at a row. */
export const looked = (value) => {
  looks += 1;
  return value;
};

/** How often the query looked at a row since the last call. */
export const looksSince = () => {
  const seen = looks;
  looks = 0;
  return seen;
};

/** The queue the next run of the source reads. */
export const plug = (queue) => {
  sources.push(queue);
};

/** The queue of this run; one is never read by two runs. */
export const source = () => sources.shift();
