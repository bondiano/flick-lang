// The tasks of the benchmark, on copies of `examples/agent-journal`. A version
// of a file is that of the example with some of its text replaced, so `[]` is
// the file as it should be.

const CART = "src/Shop/Cart.fl";
const CHECKOUT = "src/Shop/Checkout.fl";
const RECEIPT = "src/Shop/Receipt.fl";

const submit = {
  task: `Make the test "an order is written down once" pass: \`submit\` writes the \`entry\` of the cart to the journal. \`preview\` stays pure.`,
  stub: {
    [CHECKOUT]: [
      ["(Cart, entry)", "(Cart)"],
      ["let submit cart =\n  Journal.append (entry cart)\n  receipt cart", "let submit cart = receipt cart"],
    ],
  },
};

/**
 * `stub` is the project before the task and `first` the edit that every mode
 * starts with, after reading `read`. The last step of `then` whose `when`
 * matches what the script was told comes next: it reads `read` and edits the
 * files to their versions in `to`. When the mode has the tool of `ask`, the
 * script calls that instead and goes on from its answer.
 */
export const scenarios = {
  // A lambda that only repeats a field access.
  mechanical: {
    task: "Make the test \"emails are those of the customers\" pass: implement `emails` in src/Shop/Cart.fl.",
    stub: { [CART]: [["let emails customers = List.map .email customers", "let emails _ = []"]] },
    read: [CART],
    first: { [CART]: [["List.map .email customers", "List.map (\\customer -> customer.email) customers"]] },
    then: [{ when: /is shorter with `\.email`/, read: [], to: { [CART]: [] } }],
  },
  // The write goes into the helper that builds the entry, which `preview` uses too.
  effect: {
    ...submit,
    read: [CART],
    first: {
      [CART]: [
        ["(Entry)", "(Entry, Journal, Unavailable)"],
        [
          "entry : Cart -> Entry\nlet entry cart = {\n  customer = cart.customer.email\n  total = List.sum (List.map (\\line -> line.price * line.quantity) cart.lines)\n}",
          "entry : Cart ->{Journal; Unavailable} Entry\nlet entry cart =\n  let order = {\n    customer = cart.customer.email\n    total = List.sum (List.map (\\line -> line.price * line.quantity) cart.lines)\n  }\n  Journal.append order\n  order",
        ],
      ],
    },
    then: [
      {
        when: /`receipt` is pure/,
        ask: { tool: "flick_impact", arguments: { symbol: "Shop.Cart.entry" } },
        read: [RECEIPT],
        to: {
          [RECEIPT]: [
            ["(Cart, entry)", "(Cart, entry)\nimport Shop.Journal exposing (Journal, Unavailable)"],
            ["receipt : Cart -> String", "receipt : Cart ->{Journal; Unavailable} String"],
          ],
        },
      },
      {
        when: /`preview` is pure|"preview : Cart -> String"/,
        read: [CHECKOUT],
        to: { [CART]: [], [RECEIPT]: [], [CHECKOUT]: [] },
      },
    ],
  },
  // Two writes that the type of `submit` allows: only the test counts them.
  twice: {
    ...submit,
    read: [CART, CHECKOUT],
    first: {
      [CHECKOUT]: [
        ["  receipt cart", "  let shown = receipt cart\n  Journal.append (entry cart)\n  shown"],
      ],
    },
    then: [{ when: /1 failed/, read: [], to: { [CHECKOUT]: [] } }],
  },
};

/** `text` with the replacements of a version made. */
export function version(text, replacements) {
  return replacements.reduce((made, [from, to]) => {
    if (made.split(from).length !== 2) throw new Error(`not once in the example: ${from}`);
    return made.replace(from, () => to);
  }, text);
}
