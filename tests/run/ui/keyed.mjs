// What a source of keyed changes and its query leave outside the program.
let looks = 0;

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
