# Record types computed at the type level

A record type can be the result of a `type let` over another record type.
The program then builds values of the computed type as it would any record.
This example shows three uses of that:
- [`Records.Sql`](src/Records/Sql.fl) turns the columns of a table into the
  row a read gives. It uses the public SQL index `Sql.Nullability`:
  `ReadField Sql.Nullable Int` is `Option Int`.
- [`Records.Dto`](src/Records/Dto.fl) derives three types from
  `{ id : Int; display : String; internal_token : String }`:
  - what a service exposes of a user;
  - a patch of that;
  - its second version.
- [`Jobs.Jobs`](src/Jobs/Jobs.fl) takes the error `Missing` out of every
  task of a record. A handler gives the value of that computed type.

## Run it from the repository root

Use the checkout's [source setup](../../README.md#try-it-from-source), including
the pinned Rust toolchain, Node.js and pnpm:

```sh
pnpm install --frozen-lockfile
cargo build -p flick

./target/debug/flick check --project examples/type-level-records
./target/debug/flick prove --project examples/type-level-records
./target/debug/flick test --project examples/type-level-records --seed 7
./target/debug/flick run --project examples/type-level-records
./target/debug/flick build --project examples/type-level-records --target go
```

If `flick` is already on your `PATH`, replace `./target/debug/flick` with `flick`.
The program prints what [`expected.stdout`](expected.stdout) holds.

- `flick check` checks each computed type against the type written next
  to it.
- `flick prove` checks [`proofs/Records/Laws.fl`](proofs/Records/Laws.fl).
  The proof kernel reduces both sides of each `same_type` again, on its
  own.
- `flick test` runs [`test/Jobs/JobsTest.fl`](test/Jobs/JobsTest.fl), which
  covers the three paths of the jobs.

## What the compiler computes

- `List.Map (ReadField Sql.Nullable) [Int, String]` is
  `[Option Int, Option String]`, a partial application mapped over a list
  of types.
- The columns
  `{ id : Sql.Column Int Sql.NonNull Sql.Generated; nickname : Sql.Column String Sql.Nullable Sql.Defaulted }`
  read as `{ id : Int; nickname : Option String }`.
  `{ id = 2; nickname = None }` is a value of that row.
- From the user:
  - `Public User` is `{ api_id : Int; api_display : String }`. The token stays behind, and the other fields gain an `api_` prefix.
  - `Patch (Public User)` is `{ api_id : Option Int; api_display : Option String }`. A patch has both fields, and `None` leaves one as it is.
  - `V2 (Public User)` is `Row.Overlay` of it with `{ api_id : String; revision : Int }`. The right record wins, so `api_id` becomes a `String`, and `revision` is new.
- `PublicJobs { fetch : Eff {Clock} {; Missing, Timeout} Int; version : Int }`
  is `{ fetch : Eff {Clock} {; Timeout} Int; version : Int }`. The
  services, the result and `version` are kept, and only `Timeout` is
  left. `Row.Lookup "owner"` of it is `None`.

## Where computation ends

A `type let` only says which type a value must have. The code that makes
such a value is ordinary Flick, checked against that type:
- `public` copies two fields of a user;
- `apply` applies a patch;
- `upgrade` builds the second version;
- `public_jobs` wraps each fetch in a handler. `Missing` gives `0` and
  `Timeout` goes out as it was.

The tests run the three paths: a fetch gives `42`, a missing one `0`, and a
timeout fails with `Timeout`.

The checker refuses code that does not give the computed type. Both cases
are pinned in
[`tests/check/fail/types/type_level_records.fl`](../../tests/check/fail/types/type_level_records.fl):
- a patch without `api_display` is `FLICK-T003`;
- `public_jobs` written as the identity is `FLICK-E002`, because its fetch
  could still fail with `Missing`.
