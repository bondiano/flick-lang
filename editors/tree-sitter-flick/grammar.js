// Token-level grammar for highlighting: Flick's layout rules live in the
// compiler, so this tree only nests brackets and keeps every token flat.

const KEYWORDS = [
  'module', 'exposing', 'import', 'as', 'let', 'mut', 'rec', 'assert', token(choice('fun', '\\')),
  'match', 'with',
  'try', 'catch', 'if', 'then', 'else', 'task', 'await', 'lazy', 'scope', 'provide', 'ignore',
  'todo', 'echo',
  'type', 'opaque', 'refined', 'where', 'kind', 'error', 'service', 'class',
  'instance', 'deriving', 'forall', 'not', 'orelse', 'none',
  'ui', 'in', 'when', 'for', 'yield', 'do', 'break', 'continue',
];

// A clause bar and an or-pattern bar are both operators. A comma can separate
// curried pattern columns at the row level or tuple components inside parens.
// Ellipsis covers record spreads, type-row spreads, and list rest patterns.
// In `->Sets.Held`, keep the arrow separate from the constructor path.
const OPERATORS = [
  '...', '..<', '..', '->', '<-', '=>', '==', '|>', '<|', '>>', '<<', '||', '&&', '!=', '!', '<=', '>=',
  '++=', '+=', '-=', '*=', '/=', '%=', '++', '**',
  ',', ';', ':', '.', '=', '|', '<', '>', '+', '-', '*', '/', '%', '^', '?', '~',
];

module.exports = grammar({
  name: 'flick',

  // `proof` or `law` first on its line before a name: the scanner sees the line
  externals: $ => [$.block_comment, $.raw_string, $.multiline_string, $._proof],

  extras: $ => [/[ \t\r]/, $.doc_comment, $.line_comment, $.block_comment],

  word: $ => $._identifier,

  conflicts: $ => [
    [$._loop, $.identifier], [$._defer, $.identifier], [$._result, $.identifier], [$._while, $.identifier], [$._case, $.identifier], [$._hook, $.identifier],
    [$._fixture, $.identifier], [$._case], [$._fixture], [$._foreign],
    [$._await_signature, $.keyword], [$._await_definition, $.keyword],
    [$._use, $.identifier],
    [$._ownership_type, $.identifier], [$._ownership_binder, $.identifier],
    [$._field_mode, $.identifier], [$._field_mode, $.keyword],
    [$.braces, $.operator], [$.braces, $._token],
    [$.projection, $.operator], [$.projection, $._condition_token],
  ],

  rules: {
    source_file: $ => repeat($._token),

    _token: $ => choice(
      $._newline,
      $._loop,
      $._defer,
      $._result,
      $._while,
      $._case,
      $._hook,
      $._fixture,
      $._each,
      $._await_signature,
      $._await_definition,
      $._use,
      alias($._proof, $.keyword),
      $._native,
      $._specialize,
      $._inline,
      $._optimize,
      $.attribute,
      $.char,
      $.label,
      $._foreign,
      $._from,
      $._plugin,
      $._server_fn,
      $._private_module,
      $._packaged_import,
      $._type_refinement_and,
      $._ownership_type,
      $.parens,
      $.brackets,
      $.braces,
      $.keyword,
      $.boolean,
      $.member,
      $.projection,
      $._optional_member,
      $.identifier,
      $.constructor,
      $.number,
      $.string,
      $.raw_string,
      $.multiline_string,
      $.operator,
    ),

    parens: $ => seq('(', optional($._ownership_binder), repeat($._token), ')'),
    brackets: $ => seq('[', repeat($._token), ']'),
    // Both branches must accept a tight brace after a dot until the first
    // name disambiguates a projection from a grouped import.
    braces: $ => seq(choice('{', token.immediate('{')), optional($._field_mode), repeat(choice(
      seq(choice(alias(';', $.operator), $._newline), $._field_mode),
      $._token,
    )), '}'),

    // Only the modifier before a record label and colon. In `{ atomic : Int }`
    // the same word is the label itself.
    _field_mode: $ => prec.dynamic(1, seq(
      alias(choice('mut', 'atomic'), $.field_mode),
      choice($.identifier, alias(choice('catch', 'orelse'), $.keyword)),
      alias(':', $.operator),
    )),

    _newline: _ => '\n',
    _loop: $ => prec.dynamic(1, seq(alias('loop', $.keyword), $.braces)),
    _defer: $ => prec.dynamic(1, seq(alias(choice('defer', 'errdefer'), $.keyword), $.braces)),
    _result: $ => prec.dynamic(1, seq(alias('result', $.keyword), $.braces)),
    _while: $ => prec.dynamic(1, seq(alias('while', $.keyword), repeat1($._condition_token), alias('do', $.keyword))),
    // `suite "name"` and `test "name"`, maybe `.skip` or `.only`, `parallel`
    // before the name and `timeout` after it, start a case of the test DSL, a
    // hook's word before `{` a hook of a suite, and `fixture`, maybe `shared`
    // and `concurrent`, before a name and `=` a fixture; elsewhere the words
    // are names
    _case: $ => prec.dynamic(1, seq(
      alias(choice('suite', 'test'), $.keyword),
      optional(alias(choice('.skip', '.only'), $.keyword)),
      optional(alias('parallel', $.keyword)),
      $.string,
      optional($._timeout),
    )),
    _timeout: $ => prec.dynamic(1, alias('timeout', $.keyword)),
    _hook: $ => prec.dynamic(1, seq(
      alias(choice('before_all', 'before_each', 'after_each', 'after_all'), $.keyword),
      $.braces,
    )),
    // `test.each` starts the cases of a test's rows, whatever its rows are
    _each: $ => prec.dynamic(1, seq(alias('test', $.keyword), alias('.each', $.keyword))),
    _fixture: $ => prec.dynamic(1, seq(
      alias('fixture', $.keyword),
      optional(alias('shared', $.keyword)),
      optional(alias('concurrent', $.keyword)),
      $.identifier,
      alias('=', $.operator),
    )),
    _condition_token: $ => choice(
      $.parens, $.brackets, $.braces, $.char, $.label, $.identifier, $.constructor, $.boolean,
      $.number, $.string, $.raw_string, $.multiline_string, $.member, $.projection, $._optional_member,
      alias(choice(...KEYWORDS.filter(k => !['do', 'let', 'module', 'import', 'type', 'service', 'class', 'instance'].includes(k))), $.keyword),
      alias(choice(...OPERATORS.filter(k => ![',', ';', '='].includes(k))), $.operator),
    ),

    keyword: _ => choice(...KEYWORDS),

    // the mode after `foreign`, `module inline` after `foreign`, and
    // `global`/`inline` after `from` are keywords only there
    _foreign: $ => seq(
      alias('foreign', $.keyword),
      optional(choice(
        alias(choice('pure', 'sync', 'async', 'effect', 'blocked'), $.keyword),
        seq(alias('module', $.keyword), alias('inline', $.keyword)),
      )),
    ),
    _from: $ => seq(alias('from', $.keyword), optional(alias(choice('global', 'inline'), $.keyword))),
    _native: $ => seq(
      alias('@native', $.attribute),
      optional(alias('pure', $.keyword)),
      optional(alias(choice('global', 'inline'), $.keyword)),
    ),
    _specialize: $ => seq(alias('@specialize', $.attribute), $.specialize_mode),
    specialize_mode: _ => choice('pure', 'sync'),
    // `always`/`never` after `@inline` are keywords only there
    _inline: $ => seq(alias('@inline', $.attribute), optional(alias(choice('always', 'never'), $.keyword))),
    _optimize: $ => seq(
      alias('@optimize', $.attribute),
      choice($.optimize_mode, alias($._optimize_parens, $.parens)),
    ),
    _optimize_parens: $ => seq('(', $.optimize_mode, ')'),
    optimize_mode: _ => choice('speed', 'size', 'none'),
    // `plugin head` in an import's `exposing`, and `server fn`
    _plugin: $ => seq(alias('plugin', $.keyword), $.identifier),
    _server_fn: $ => seq(alias('server', $.keyword), alias('fn', $.keyword)),
    _private_module: $ => seq(alias('private', $.keyword), alias('module', $.keyword)),
    // `my-lib` in `import my-lib.Duration` is one name; its parts may spell
    // keywords or numbers
    _packaged_import: $ => seq(alias('import', $.keyword), alias($._package, $.identifier)),
    _package: _ => token(/[a-z][A-Za-z0-9_]*(-[A-Za-z0-9_]+)+/),
    _type_refinement_and: $ => seq(alias('and', $.keyword), alias('type', $.keyword)),
    _ownership_type: $ => prec.dynamic(1, seq(
      alias(choice('linear', 'affine'), $.keyword),
      optional(alias(choice('unboxed', 'untagged'), $.keyword)),
      alias('type', $.keyword),
    )),
    _ownership_binder: $ => prec.dynamic(1, seq(
      alias(choice('linear', 'affine'), $.keyword),
      $.identifier,
    )),
    boolean: _ => choice('true', 'false'),
    // `@lang int` or `@pkg.rename "x"`: plain or namespaced attribute name
    attribute: _ => token(seq('@', /[a-z_][A-Za-z0-9_]*/, optional(seq('.', /[a-z_][A-Za-z0-9_]*/)))),
    label: _ => token(seq("'", /[a-z_][A-Za-z0-9_]*/)),
    // a type-level Char: one scalar or one escape between single quotes,
    // which no label closes with
    char: _ => token(seq("'", choice(/[^'\\\n]/, /\\(u\{[0-9a-fA-F]*\}|[^{\n])/), "'")),
    operator: _ => choice(...OPERATORS),

    // `.name` is a field or module member even when it spells a keyword
    member: _ => token(seq('.', /[a-z_][A-Za-z0-9_]*/)),
    projection: $ => prec.dynamic(1, seq(
      alias('.', $.operator), token.immediate('{'),
      repeat(choice(
        $._newline,
        alias(';', $.operator),
        alias(choice($.identifier, 'catch', 'orelse'), $.projection_field),
      )),
      '}',
    )),
    // `.?name`, an optional step: `.?` is an operator, the name right after it a member
    _optional_member: $ => seq(
      alias('.?', $.operator),
      alias(token.immediate(/[a-z_][A-Za-z0-9_]*/), $.member),
    ),

    _identifier: _ => /[a-z_][A-Za-z0-9_]*/,
    identifier: $ => choice(
      $._identifier, 'loop', 'defer', 'errdefer', 'result', 'while', 'suite', 'test', 'timeout', 'before_all', 'before_each', 'after_each', 'after_all',
      'fixture', 'shared', 'concurrent', 'parallel',
      'use', 'atomic', 'linear', 'affine',
    ),
    constructor: _ => /[A-Z][A-Za-z0-9_]*/,

    number: _ => token(choice(
      /0[xX][0-9a-fA-F_]+(n|[iu](8|16|32|64))?/,
      /0[oO][0-7_]+(n|[iu](8|16|32|64))?/,
      /0[bB][01_]+(n|[iu](8|16|32|64))?/,
      /[0-9][0-9_]*(\.[0-9][0-9_]*([eE][+-]?[0-9_]+)?|[eE][+-]?[0-9_]+)(f32)?/,
      /[0-9][0-9_]*(n|[iu](8|16|32|64)|f32)?/,
    )),

    // a hole `\{…}` holds tokens, so the string is a node, not one token
    string: $ => seq(
      '"',
      repeat(choice($._string_content, $._escape_sequence, $.interpolation)),
      token.immediate('"'),
    ),
    _string_content: _ => token.immediate(prec(1, /[^"\\\n]+/)),
    _escape_sequence: _ => token.immediate(/\\(u\{[0-9a-fA-F]*\}|[^{\n])/),
    interpolation: $ => seq(token.immediate('\\{'), repeat($._token), '}'),

    doc_comment: _ => token(seq('///', optional(seq(/[^/\n]/, /[^\n]*/)))),
    line_comment: _ => token(seq('//', /[^\n]*/)),

    // The keyword is an identifier in a method header. Dotted member names
    // already accept any word.
    _await_signature: $ => prec.dynamic(1, seq(alias('await', $.identifier), alias(':', $.operator))),
    _await_definition: $ => prec.dynamic(1, seq(alias('let', $.keyword), alias('await', $.identifier))),

    // `use`, then the atom patterns and `<-` of a `use` statement; elsewhere
    // the word is a name
    _use: $ => prec.dynamic(1, seq(
      alias('use', $.keyword),
      repeat(choice($.parens, $.brackets, $.braces, $.identifier, $.constructor, $.number, $.string, $.boolean)),
      alias('<-', $.operator),
    )),
  },
});
