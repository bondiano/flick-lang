{
  lib,
  go,
  nodejs_24,
  rustPlatform,
}:

rustPlatform.buildRustPackage {
  pname = "flick";
  version = (lib.importTOML ../flick/Cargo.toml).package.version;

  # Build scripts embed runtime-go/ (every .go file, go.mod and go.sum) and
  # tests read the .fl corpus outside the crate, so the whole checkout ships.
  # Only build products and installed package trees are dropped; the
  # `node_modules` under tests/check/projects are checked-in fixtures.
  src = lib.cleanSourceWith {
    src = ../.;
    filter =
      path: _type:
      let
        name = baseNameOf path;
        fixture = builtins.match ".*/tests/check/projects/[^/]+/node_modules(/.*)?" (toString path) != null;
      in
      (name != "node_modules" || fixture)
      && !(builtins.elem name [
        ".direnv"
        ".git"
        ".lake"
        "dist"
        "result"
        "target"
      ]);
  };

  cargoLock.lockFile = ../Cargo.lock;

  # The workspace also holds the wasm bindings, the reference model and the
  # pretty printer; install the CLI and standalone VM runtime binaries.
  cargoBuildFlags = [
    "--package"
    "flick"
    "--package"
    "flick-vm"
  ];
  # plugins built as WebAssembly components, as in the released binaries;
  # the tests below are of flick-core, which has no such feature
  buildFeatures = [ "flick/wasm-plugins" ];
  checkFeatures = [ ];

  # The full suite needs pnpm, Docker and network access. The library's
  # codegen tests run self-contained JS and Go programs in the sandbox.
  # Wall-clock scaling ratios are unstable inside the build sandbox.
  doCheck = true;
  nativeCheckInputs = [
    go
    nodejs_24
  ];
  # Go codegen fixtures compile and run emitted modules without a writable HOME.
  preCheck = ''
    export GOCACHE="$TMPDIR/go-build" GOPATH="$TMPDIR/go" GOPROXY=off
  '';
  cargoTestFlags = [
    "--package"
    "flick-core"
    "--lib"
    "--test"
    "check"
    "--test"
    "corpus"
    "--test"
    "features"
    "--test"
    "fuzz"
    "--test"
    "projection"
    "--test"
    "stdlib_signatures"
    "--test"
    "transformer_captures"
  ];

  postCheck = ''
    cargo test --offline --package flick-effect-surface --test coverage
    cargo test --offline --package flick-diagnostics --package flick-syntax --package flick-ffi
    cargo test --offline --package flick-backend-support --package flick-backend-js --features flick-backend-js/source-maps
  '';

  meta = {
    description = "Compiler and language server for the Flick language";
    homepage = "https://github.com/bondiano/flick-lang";
    license = lib.licenses.mit;
    mainProgram = "flick";
    platforms = [
      "x86_64-linux"
      "aarch64-linux"
      "aarch64-darwin"
    ];
  };
}
