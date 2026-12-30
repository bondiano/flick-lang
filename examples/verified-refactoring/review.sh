#!/bin/sh
# Compares each change of `changes/` with the baseline, `src/`. The Git history
# is made in a temporary directory and removed at the end, so your own checkout
# and its branch stay as they are.
set -eu

flick="${FLICK:-flick}"
here="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
# some shells run the trap above only when the script ends by itself
trap 'exit 130' INT TERM

cp -R "$here/flick.toml" "$here/src" "$here/test" "$work"
cd "$work"
# your own settings may sign commits and tags or run hooks
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
git init --quiet
git add .
git -c user.name=example -c user.email=example@example.invalid \
  commit --quiet --message baseline
git tag baseline

# runs quietly and says how it ended
says() {
  if "$@" > output.log 2>&1; then echo "passes"; else echo "fails"; fi
}

for change in preserving weaker-promise wrong-result; do
  cp "$here/changes/$change.fl" src/App/Stock.fl
  echo "== $change"
  echo "flick check: $(says "$flick" check)"
  echo "flick test: $(says "$flick" test --target vm)"
  echo "flick prove: $(says "$flick" prove)"
  echo "flick prove --against baseline:"
  status=0
  "$flick" prove --against baseline || status=$?
  echo "exit code $status"
  echo
done
