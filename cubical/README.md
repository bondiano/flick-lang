# Experiments in Cubical Agda

What a proof about one representation is worth for another one. The results, the
comparison with Lean and the assumptions are in
[docs/formal/cubical.md](../docs/formal/cubical.md). Nothing of Flick depends on
this directory, and no build or CI job runs it.

```sh
nix-shell --pure cubical/shell.nix --run cubical/check.sh
```

This needs Nix and nothing else. The first run downloads Agda and its library;
a run then takes about 25 seconds.

| Path | What |
| - | - |
| `src/Flick/Judgments.agda` | `same_type`, `TypeEq`, `cast` and `funext` of Flick, each in this theory |
| `src/Flick/Transport.agda`, `Lengths.agda` | what a transport does to `Bool` and to vectors |
| `src/Flick/Erased.agda`, `run/` | what is left of it in a compiled program |
| `src/Flick/Protocol.agda` | protocols, and a path between two that agree |
| `src/Flick/Upload*.agda` | one machine with names and with numbers, its laws, wrong ones, codes that are no phase |
| `src/Flick/Bags*.agda`, `Permuted.agda` | bags as lists and as counts |
| `src/Flick/Chart*.agda` | a chart with events raised inside, its flat table, and where the table says too little |
| `refused/` | files that must not check; the first line of each names the text of the refusal |

## Rules

- `src/` is `--safe`: no postulates, no holes, no module without it.
- A new negative case goes to `refused/` with the text that it must be refused
  with. `check.sh` fails when it is accepted or refused for another reason.
- The Lean side of a model is in `formal/Formal/Representation/`. Keep the two
  models alike.
