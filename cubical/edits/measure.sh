#!/usr/bin/env bash
# Makes each edit of docs/formal/cubical.md, section 7, in a copy of both
# proofs. Prints the lines that it changed, how long each side checks, and what
# each says first. Edits 1 to 3 must check, 4 must fail on both sides.
# Needs `agda` of `shell.nix` and `lean` of `formal/lean-toolchain`.
set -u
export LC_ALL=C.UTF-8
here=$(cd "$(dirname "$0")" && pwd)
root=$here/../..
bad=0

agda_side() {
  cd "$box/cubical" || return 1
  local file status=0
  for file in UploadLaws UploadWrong UploadSpare UploadPacked; do
    [ -f "src/Flick/$file.agda" ] || continue
    agda "src/Flick/$file.agda" </dev/null || status=1
  done
  return $status
}

lean_side() {
  cd "$box/formal" || return 1
  mkdir -p out/Formal/Representation
  local file status=0
  for file in Formal/Representation Formal/Representation/Upload; do
    LEAN_PATH=out lean -DautoImplicit=true -DrelaxedAutoImplicit=false -o "out/$file.olean" "$file.lean" || status=1
  done
  return $status
}

for edit in none "$here"/*.patch; do
  box=$(mktemp -d)
  mkdir -p "$box/cubical" "$box/formal/Formal/Representation"
  cp -r "$root/cubical/src" "$root/cubical/flick-cubical.agda-lib" "$box/cubical/"
  cp "$root/formal/Formal/Representation.lean" "$box/formal/Formal/"
  cp "$root/formal/Formal/Representation/Upload.lean" "$box/formal/Formal/Representation/"
  echo "== $(basename "$edit" .patch)"
  if [ "$edit" != none ]; then
    (cd "$box" && patch -s -p1 <"$edit") || bad=1
    for side in cubical formal; do
      awk -v side="$side" '/^diff /{on = index($0, " a/" side "/")} on && /^[+]([^+]|$)/{a++} on && /^-([^-]|$)/{d++} END{printf "%-8s +%d -%d\n", side, a, d}' "$edit"
    done
  fi
  for side in agda_side lean_side; do
    from=$(date +%s%N)
    if ($side) >"$box/said" 2>&1; then told=checked; else told=refused; fi
    printf '%-9s %s in %d ms\n' "$side" "$told" $((($(date +%s%N) - from) / 1000000))
    [ $told = checked ] || grep -v '^ *Checking' "$box/said" | sed "s|$box/||" | head -4
    case $edit in *4-*) want=refused ;; *) want=checked ;; esac
    [ $told = $want ] || bad=1
  done
  rm -rf "$box"
done
exit $bad
