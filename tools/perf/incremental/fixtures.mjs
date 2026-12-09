// Fixed source snapshots for the incremental compilation workloads in RFC §25.2.
// Each successful program prints one line, including on an empty argument list.
const manifest = `schema-version = 1

[project]
kind = "app"
entry = "App.Main"
source-dir = "src"

[build]
out-dir = "dist"
profile = "release"

[tools]
"flick/go" = ["go"]

[dependencies]
std = "0.3.0"
`;

const libPath = "src/App/Lib.fl";
const mainPath = "src/App/Main.fl";

function main(imports, expression) {
  return `module App.Main exposing (main)

import Host
import Platform

${imports}

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (${expression}))
`;
}

function project(mainSource, files) {
  return { "flick.toml": manifest, [mainPath]: mainSource, ...files };
}

function edit(before, changes, expectedBefore, expectedAfter, errorAfter) {
  const fixture = { before, after: { ...before, ...changes }, expectedBefore, expectedAfter };
  if (errorAfter) fixture.errorAfter = errorAfter;
  return fixture;
}

function functionEdit(name) {
  const library = `module App.Lib exposing (step)

step : Int -> Int
let step value = value + 1
`;
  const reader = `module App.Reader exposing (answer)
import App.Lib

answer : Int
let answer = App.Lib.step 41
`;
  const before = project(main("import App.Reader", "App.Reader.answer"), {
    [libPath]: library,
    "src/App/Reader.fl": reader,
  });
  switch (name) {
    case "noop":
      return edit(before, {}, "42", "42");
    case "comment":
      return edit(before, { [libPath]: library + "// public signature unchanged\n" }, "42", "42");
    case "body":
      return edit(before, { [libPath]: library.replace("value + 1", "value + 2") }, "42", "43");
    case "signature":
      return edit(before, {
        [libPath]: library.replace("Int -> Int", "Int -> String").replace("value + 1", "show value"),
      }, "42", "", "FLICK-T003");
  }
}

function instanceEdit(name) {
  const library = `module App.Lib exposing (Label(..), Token(..))

type Token = Token Int

class Label a =
  label : a -> Int

instance Label Token =
  let label token = 7

instance Label a => Label (List a) =
  let label items = 11
`;
  const source = main("import App.Lib exposing (Label(..), Token(..))", "label [Token 0] + label (Token 0)");
  const before = project(source, { [libPath]: library });
  if (name === "instance-body") {
    return edit(before, { [libPath]: library.replace("token = 7", "token = 8") }, "18", "19");
  }
  return edit(before, { [libPath]: library + `
instance Label (List Token) =
  let label items = 99
` }, "18", "", "FLICK-C003");
}

function nominalEdit() {
  const library = `module App.Lib exposing (Ticket(..), Badge(..), token, redeem)

type Ticket = Ticket Int
type Badge = Badge Int

token : Ticket
let token = Ticket 17

redeem : Ticket -> Int
let redeem ticket =
  match ticket with
  | Ticket value -> value
`;
  const before = project(main("import App.Lib", "App.Lib.redeem App.Lib.token"), { [libPath]: library });
  const changed = library.replace("token : Ticket\nlet token = Ticket", "token : Badge\nlet token = Badge");
  return edit(before, { [libPath]: changed }, "17", "", "FLICK-T003");
}

function layoutEdit() {
  const library = `module App.Lib exposing (Record, record)

type alias Record = { result : Int }
record : Record
let record = { result = 17 }
`;
  const before = project(main("import App.Lib", "App.Lib.record.result"), { [libPath]: library });
  const changed = library
    .replace("{ result : Int }", "{ extra : Int; result : Int }")
    .replace("{ result = 17 }", "{ extra = 99; result = 17 }");
  return edit(before, { [libPath]: changed }, "17", "17");
}

function inlineEdit() {
  const library = `module App.Lib exposing (User, get)
type alias User = { name : String; nick : String }

get : User -> String
let get = .name
`;
  // The release projection inliner embeds get in App.Main. Runtime arguments
  // keep the input dynamic. The first element gives an oracle with no arguments.
  const source = `module App.Main exposing (main)
import App.Lib
import Host
import Platform

user : String -> App.Lib.User
let user name =
  let nick = name ++ "!"
  { name = name; nick = nick }

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let users = List.map user (List.append ["Ada"] (Platform.args ()))
  Platform.stdout_line (show (List.map App.Lib.get users))
`;
  const before = project(source, { [libPath]: library });
  return edit(before, { [libPath]: library.replace("= .name", "= .nick") }, '["Ada"]', '["Ada!"]');
}

const width = 64;
const depth = 32;
const instantiations = 32;

function importGraph(wide) {
  const size = wide ? width : depth;
  const modules = Array.from({ length: size }, (_, i) => `App.Node${i}`);
  const files = {};
  for (const [i, module] of modules.entries()) {
    const imported = wide || i === 0 ? "" : `import ${modules[i - 1]}\n`;
    const value = wide || i === 0 ? i : `${modules[i - 1]}.value + 1`;
    files[`src/App/Node${i}.fl`] = `module ${module} exposing (value)\n${imported}\nvalue : Int\nlet value = ${value}\n`;
  }
  const observed = wide ? modules : [modules.at(-1)];
  const imports = observed.map((module) => `import ${module}`).join("\n");
  const sum = observed.map((module) => `${module}.value`).join(" + ");
  const before = project(main(imports, sum), files);
  const leaf = "src/App/Node0.fl";
  const changed = { [leaf]: files[leaf].replace("value = 0", "value = 1") };
  return wide ? edit(before, changed, "2016", "2017") : edit(before, changed, "31", "32");
}

function genericEdit() {
  const library = `module App.Lib exposing (choose)

choose : forall a. Bool -> a -> a -> a
let choose first x y = if first then x else y
`;
  // Every use has its own structural record type and both values flow through
  // the polymorphic call. The branch depends on the executable's arguments.
  const calls = Array.from({ length: instantiations }, (_, i) => {
    const field = `field${i}`;
    return `  let rec${i} = App.Lib.choose first { ${field} = ${i} } { ${field} = ${i + 1} }`;
  });
  const sum = Array.from({ length: instantiations }, (_, i) => `rec${i}.field${i}`).join(" + ");
  const source = `module App.Main exposing (main)
import App.Lib
import Host
import Platform

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let first = List.is_empty (Platform.args ())
${calls.join("\n")}
  Platform.stdout_line (show (${sum}))
`;
  const before = project(source, { [libPath]: library });
  return edit(before, { [libPath]: library.replace("then x else y", "then y else x") }, "496", "528");
}

export const fixtureNames = [
  "noop", "comment", "body", "signature", "instance-body", "instance-overlap",
  "nominal", "layout", "inline-body", "wide", "deep", "generic",
];

export function makeFixture(name) {
  switch (name) {
    case "noop":
    case "comment":
    case "body":
    case "signature":
      return functionEdit(name);
    case "instance-body":
    case "instance-overlap":
      return instanceEdit(name);
    case "nominal": return nominalEdit();
    case "layout": return layoutEdit();
    case "inline-body": return inlineEdit();
    case "wide": return importGraph(true);
    case "deep": return importGraph(false);
    case "generic": return genericEdit();
    default: throw new Error(`unknown incremental fixture: ${name}`);
  }
}
