#!/usr/bin/env bash
# Checks each file of `src/` from nothing, and that each of `refused/` is
# refused with the text that its first line names. Runs the program of `run/`.
# Needs `agda` of `shell.nix`. Exits with 1 when something is not as it says.
set -u
export LC_ALL=C.UTF-8
cd "$(dirname "$0")"
bad=0
say() { printf '%-9s %s\n' "$1" "$2"; }

agda --version | head -1
rm -rf _build run/_build

for file in $(find src -name '*.agda' | sort); do
  if out=$(agda "$file" </dev/null 2>&1); then
    say checked "$file"
  else
    say FAILED "$file"
    printf '%s\n' "$out" | tail -20
    bad=1
  fi
done

for file in refused/*.agda; do
  want=$(sed -n 's/^-- refused: //p' "$file" | head -1)
  if out=$(agda -i src -i refused "$file" </dev/null 2>&1); then
    say ACCEPTED "$file"
    bad=1
  elif [ -n "$want" ] && printf '%s' "$out" | tr -s ' \n' '  ' | grep -qF -- "$want"; then
    say refused "$file ($want)"
  else
    say "NOT SO" "$file: expected \"$want\""
    printf '%s\n' "$out" | tail -20
    bad=1
  fi
done

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd run && agda --compile --compile-dir="$out" Main.agda </dev/null >"$out/log" 2>&1) || cat "$out/log"
if [ "$("$out/Main" 2>/dev/null)" = "$(cat run/expected.txt)" ]; then
  say ran run/Main.agda
else
  say FAILED run/Main.agda
  bad=1
fi
exit $bad
