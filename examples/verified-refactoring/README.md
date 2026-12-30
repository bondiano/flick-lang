# Verified refactoring

One function with a contract, and three changes to it. `flick check`,
`flick test` and `flick prove` accept all three. `flick prove --against` accepts
only the one that keeps what callers rely on.

| File | What it does | `flick prove --against` |
| - | - | - |
| `changes/preserving.fl` | moves the decision into a helper with a type of its own | `preserved` |
| `changes/weaker-promise.fl` | keeps the body and deletes an `ensure` | `changed`: the contract also allows the result 1 for an order for 0 |
| `changes/wrong-result.fl` | the first change with a mistake | `changed`: an order for 2 of 1 part got 1 and gets 0 |

Run it from this directory. It needs Git and a Flick newer than 0.5.0:

```sh
./review.sh
```

The script copies the project to a temporary directory, commits it there as the
baseline, tries each change and deletes the directory. Your checkout and its
branch stay as they are. `FLICK=/path/to/flick ./review.sh` takes another
compiler.

`.github/workflows/prove.yml` compares each pull request of a project with its
base branch. Copy it to your own repository to use it.

[Checking a refactoring](https://flick-lang.dev/handbook/verified-refactoring/)
explains the report.
