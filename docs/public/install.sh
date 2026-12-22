#!/bin/sh
# Installs the flick binary from a GitHub release:
#   curl -fsSL https://flick-lang.dev/install.sh | sh
# FLICK_VERSION picks a compiler release, `v0.1.0` or `0.1.0` (default: the
# latest), FLICK_BIN_DIR the install directory (default: ~/.local/bin).
# Optional VM distribution controls:
#   FLICK_VM_RUNTIMES=server,client  also install VM runtimes under $FLICK_BIN_DIR/runtimes/<name>/
#   FLICK_VM_ONLY=server|client|dev  install only the standalone flick-vm distribution
set -eu

repo=bondiano/flick-lang
bin_dir=${FLICK_BIN_DIR:-$HOME/.local/bin}
api="https://api.github.com/repos/$repo/releases?per_page=30"

fail() {
  echo "flick: $*" >&2
  exit 1
}

# A compiler release is `v<major>.<minor>.<patch>`. A package release, such as
# `std-v0.1.0`, is a release of the same repository, and GitHub counts it in
# `releases/latest`: only the tag of a compiler release is downloaded here.
compiler_tag() {
  normalized=v${1#v}
  printf '%s' "$normalized" | grep -Eq '^v[0-9]+\.[0-9]+\.[0-9]+$' ||
    fail "no compiler release \`$1\`: FLICK_VERSION takes v0.1.0, or 0.1.0"
  printf '%s' "$normalized"
}

# The newest compiler tag on the bootstrap installer's release list.
latest_tag() {
  curl -fsSL --proto '=https' -H 'accept: application/vnd.github+json' "$api" 2>/dev/null |
    tr ',' '\n' |
    sed -nE 's/.*"tag_name":[[:space:]]*"(v[0-9]+\.[0-9]+\.[0-9]+)".*/\1/p' |
    head -n 1
}

# Both versions have already passed compiler_tag.
skip_if_current() {
  if LC_ALL=C awk -v installed="${1#v}" -v release="${2#v}" 'BEGIN {
    split(installed, a, "[.]"); split(release, b, "[.]")
    for (i = 1; i <= 3; i++) {
      if (length(a[i]) != length(b[i])) exit (length(a[i]) < length(b[i]))
      if ("v" a[i] != "v" b[i]) exit ("v" a[i] < "v" b[i])
    }
  }'; then
    echo "flick ${1#v} is up to date"
    exit 0
  fi
}

case $(uname -s) in
  Darwin) os=apple-darwin ;;
  Linux) os=unknown-linux-gnu ;;
  *) fail "no prebuilt binary for $(uname -s); see https://github.com/$repo/releases" ;;
esac
case $(uname -m) in
  x86_64 | amd64) arch=x86_64 ;;
  arm64 | aarch64) arch=aarch64 ;;
  *) fail "no prebuilt binary for $(uname -m); see https://github.com/$repo/releases" ;;
esac
# an x86-64 shell under Rosetta still gets the native Apple silicon binary
if [ "$os" = apple-darwin ] && [ "$(sysctl -n hw.optional.arm64 2>/dev/null)" = 1 ]; then
  arch=aarch64
fi

# Validate a VM runtime distribution name (`server`, `client`, `dev`).
validate_vm_dist() {
  case $1 in
    server | client | dev) ;;
    *) fail "unknown VM runtime \`$1\`: expected server, client, or dev" ;;
  esac
}

# Download and verify `<archive>` and `<archive>.sha256` from `$url` into `$tmp`.
download_verified() {
  dl_archive=$1
  dl_url=$2
  echo "Downloading $dl_url"
  curl -fsSL --proto '=https' "$dl_url" -o "$tmp/$dl_archive" || fail "download failed: $dl_url"
  curl -fsSL --proto '=https' "$dl_url.sha256" -o "$tmp/$dl_archive.sha256" || fail "download failed: $dl_url.sha256"
  dl_digest=$(cd "$tmp" && if command -v sha256sum >/dev/null; then
    sha256sum "$dl_archive"
  else
    shasum -a 256 "$dl_archive"
  fi)
  [ "$dl_digest" = "$(cat "$tmp/$dl_archive.sha256")" ] || fail "checksum mismatch for $dl_archive"
}

# Install a validated flick-vm binary into `$bin_dir/runtimes/<dist>/flick-vm`.
publish_runtime() {
  pr_dist=$1
  pr_src=$2
  pr_dir=$bin_dir/runtimes/$pr_dist
  mkdir -p "$pr_dir"
  pr_dest=$pr_dir/flick-vm
  if [ -L "$pr_dest" ] || { [ -e "$pr_dest" ] && [ ! -f "$pr_dest" ]; }; then
    fail "cannot replace $pr_dest: expected a regular file"
  fi
  cp "$pr_src" "$pr_dest.$$.part" || fail "could not stage $pr_dest"
  chmod 755 "$pr_dest.$$.part"
  mv -f "$pr_dest.$$.part" "$pr_dest" || { rm -f "$pr_dest.$$.part"; fail "could not replace $pr_dest"; }
}

# Download, verify, and stage one `flick-vm-<dist>-<target>.tar.gz` archive.
fetch_vm_runtime() {
  fr_dist=$1
  fr_tag=$2
  validate_vm_dist "$fr_dist"
  fr_archive=flick-vm-$fr_dist-$arch-$os.tar.gz
  if [ -n "$fr_tag" ]; then
    fr_url=https://github.com/$repo/releases/download/$fr_tag/$fr_archive
  else
    fr_url=https://github.com/$repo/releases/latest/download/$fr_archive
  fi
  download_verified "$fr_archive" "$fr_url"
  tar -xzOf "$tmp/$fr_archive" flick-vm > "$tmp/flick-vm-$fr_dist" || fail "$fr_archive holds no flick-vm"
  chmod 755 "$tmp/flick-vm-$fr_dist"
  fr_ver=$("$tmp/flick-vm-$fr_dist" --version) || fail "cannot run the downloaded flick-vm ($fr_dist)"
  case $fr_ver in
    'flick-vm '*) fr_rel=$(compiler_tag "${fr_ver#flick-vm }") ;;
    *) fail "unexpected version from flick-vm ($fr_dist): $fr_ver" ;;
  esac
  [ -z "$fr_tag" ] || [ "$fr_tag" = "$fr_rel" ] || fail "$fr_archive contains $fr_ver instead of $fr_tag"
  if fr_info=$("$tmp/flick-vm-$fr_dist" --runtime-info 2>/dev/null); then
    printf '%s' "$fr_info" | grep -Eq "\"distribution\"[[:space:]]*:[[:space:]]*\"$fr_dist\"" ||
      fail "$fr_archive runtime-info does not match distribution $fr_dist"
  fi
}

archive=flick-$arch-$os.tar.gz
tag=
current=
vm_only=${FLICK_VM_ONLY:-}
vm_runtimes=${FLICK_VM_RUNTIMES:-}
if [ "${1:-}" = --upgrade ]; then
  [ -z "$vm_only" ] || fail "FLICK_VM_ONLY cannot be combined with --upgrade"
  current=$(compiler_tag "${2:?missing current version}")
  if [ "${3:?missing release}" != latest ]; then tag=$(compiler_tag "$3"); fi
elif [ -n "${FLICK_VERSION:-}" ]; then
  tag=$(compiler_tag "$FLICK_VERSION")
else
  tag=$(latest_tag)
fi
if [ -n "$vm_only" ]; then
  validate_vm_dist "$vm_only"
fi
if [ -n "$vm_runtimes" ]; then
  old_ifs=$IFS
  IFS=,
  for dist in $vm_runtimes; do
    IFS=$old_ifs
    validate_vm_dist "$dist"
  done
  IFS=$old_ifs
fi
if [ -n "$tag" ]; then
  if [ -n "$current" ]; then skip_if_current "$current" "$tag"; fi
  url=https://github.com/$repo/releases/download/$tag/$archive
else
  # the release list is unreachable, perhaps over its rate limit: the download
  # of `latest` still names the release it leads to, or fails with the URL
  url=https://github.com/$repo/releases/latest/download/$archive
fi

mkdir -p "$bin_dir"
tmp=$(mktemp -d "$bin_dir/.flick-install.XXXXXXXX")
lock=$bin_dir/.flick-install.lock
locked=
new_receipt=
cleanup() {
  if [ -n "$new_receipt" ]; then rm -f "$bin_dir/.flick-install"; fi
  if [ -n "$locked" ]; then rmdir "$lock"; fi
  rm -rf "$tmp"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

if [ -n "$vm_only" ]; then
  fetch_vm_runtime "$vm_only" "$tag"
  trap '' HUP INT TERM
  if ! mkdir "$lock"; then
    [ -d "$lock" ] || fail "cannot lock $bin_dir for installation"
    fail "installation is locked: retry when it finishes. If it was killed, remove the empty lock directory $lock"
  fi
  locked=yes
  publish_runtime "$vm_only" "$tmp/flick-vm-$vm_only"
  if [ -L "$bin_dir/flick-vm" ] || { [ -e "$bin_dir/flick-vm" ] && [ ! -f "$bin_dir/flick-vm" ]; }; then
    fail "cannot replace $bin_dir/flick-vm: expected a regular file"
  fi
  mv -f "$tmp/flick-vm-$vm_only" "$bin_dir/flick-vm" || fail "could not replace $bin_dir/flick-vm"
  echo "Installed $fr_ver ($vm_only) to $bin_dir/flick-vm and $bin_dir/runtimes/$vm_only/flick-vm"
  exit 0
fi

download_verified "$archive" "$url"

# Extract each executable to a file we own, regardless of archive metadata.
tar -xzOf "$tmp/$archive" flick > "$tmp/flick" || fail "$archive holds no flick"
chmod 755 "$tmp/flick"
version=$("$tmp/flick" --version) || fail "cannot run the downloaded flick"
case $version in
  'flick '*) release=$(compiler_tag "${version#flick }") ;;
  *) fail "unexpected version from the downloaded flick: $version" ;;
esac
[ -z "$tag" ] || [ "$tag" = "$release" ] || fail "$archive contains $version instead of $tag"
if [ -n "$current" ]; then skip_if_current "$current" "$release"; fi

vm_version=
if tar -xzOf "$tmp/$archive" flick-vm > "$tmp/flick-vm" 2>/dev/null; then
  chmod 755 "$tmp/flick-vm"
  vm_version=$("$tmp/flick-vm" --version) || fail "cannot run the downloaded flick-vm"
  [ "$vm_version" = "flick-vm ${release#v}" ] || fail "flick-vm version mismatch: $vm_version"
else
  [ -z "$current" ] || fail "$archive holds no flick-vm"
  rm "$tmp/flick-vm"
fi

has_seed=
if tar -tzf "$tmp/$archive" 2>/dev/null | grep -qx 'seed/seed\.json'; then
  # Validate every seed member path before unpacking so no path traversal can escape.
  tar -tzf "$tmp/$archive" | while IFS= read -r member; do
    case $member in
      seed | seed/*)
        case "/$member/" in
          */../* | */./*) fail "$archive contains invalid seed path: $member" ;;
        esac
        ;;
      *) ;;
    esac
  done
  mkdir -p "$tmp/seed-stage"
  tar -xzf "$tmp/$archive" -C "$tmp/seed-stage" seed || fail "cannot extract seed packages from $archive"
  if [ -L "$tmp/seed-stage/seed" ] || [ ! -d "$tmp/seed-stage/seed" ] || [ ! -f "$tmp/seed-stage/seed/seed.json" ]; then
    fail "$archive holds an invalid seed directory"
  fi
  if [ -n "$(find "$tmp/seed-stage/seed" \( -type l -o \( ! -type f ! -type d \) \) -print 2>/dev/null | head -n 1)" ]; then
    fail "$archive seed directory contains a symlink or non-regular file"
  fi
  has_seed=yes
fi

# Publish by rename on the destination filesystem, including when flick is
# still running. Recheck under the lock in case another upgrade finished first.
trap '' HUP INT TERM
if ! mkdir "$lock"; then
  [ -d "$lock" ] || fail "cannot lock $bin_dir for installation"
  fail "installation is locked: retry when it finishes. If it was killed, remove the empty lock directory $lock"
fi
locked=yes
for target in flick flick-vm .flick-install; do
  path=$bin_dir/$target
  if [ -L "$path" ] || { [ -e "$path" ] && [ ! -f "$path" ]; }; then
    fail "cannot replace $path: expected a regular file"
  fi
done
if [ -n "$current" ]; then
  installed=$("$bin_dir/flick" --version) || fail "cannot read the installed flick version"
  installed=$(compiler_tag "${installed#flick }")
  skip_if_current "$installed" "$release"
fi

receipt=$bin_dir/.flick-install
echo 'flick-lang/install.sh' > "$tmp/receipt"
if [ -f "$receipt" ]; then
  cmp -s "$tmp/receipt" "$receipt" || fail "unrecognized installer receipt: $receipt"
elif [ -n "$current" ]; then
  fail "missing installer receipt: $receipt"
else
  mv "$tmp/receipt" "$receipt"
  new_receipt=yes
fi
if [ -n "$has_seed" ]; then
  case "${bin_dir%/}" in
    */bin) seed_parent=$(dirname "${bin_dir%/}")/share/flick ;;
    *) seed_parent=${bin_dir%/} ;;
  esac
  mkdir -p "$seed_parent"
  seed_target=$seed_parent/seed
  if [ -L "$seed_target" ] || { [ -e "$seed_target" ] && [ ! -d "$seed_target" ]; }; then
    fail "cannot replace $seed_target: expected a directory"
  fi
  seed_part=$seed_parent/.seed.$$.part
  seed_old=$seed_parent/.seed.$$.old
  rm -rf "$seed_part" "$seed_old"
  cp -R "$tmp/seed-stage/seed" "$seed_part" || fail "could not stage $seed_target"
  if [ -d "$seed_target" ]; then
    mv "$seed_target" "$seed_old" || { rm -rf "$seed_part"; fail "could not replace $seed_target"; }
  fi
  if ! mv "$seed_part" "$seed_target"; then
    if [ -d "$seed_old" ]; then mv "$seed_old" "$seed_target" || true; fi
    rm -rf "$seed_part"
    fail "could not install $seed_target"
  fi
  rm -rf "$seed_old"
fi
if [ -f "$tmp/flick-vm" ]; then
  publish_runtime dev "$tmp/flick-vm"
  if [ -f "$bin_dir/flick-vm" ]; then
    ln "$bin_dir/flick-vm" "$tmp/previous-vm" 2>/dev/null || cp -p "$bin_dir/flick-vm" "$tmp/previous-vm"
  fi
  mv -f "$tmp/flick-vm" "$bin_dir/flick-vm"
fi
if ! mv -f "$tmp/flick" "$bin_dir/flick"; then
  if [ -f "$tmp/previous-vm" ]; then
    mv -f "$tmp/previous-vm" "$bin_dir/flick-vm"
  elif [ -n "$vm_version" ]; then
    rm -f "$bin_dir/flick-vm"
  fi
  fail "could not replace $bin_dir/flick"
fi
if [ -n "$vm_runtimes" ]; then
  old_ifs=$IFS
  IFS=,
  for dist in $vm_runtimes; do
    IFS=$old_ifs
    fetch_vm_runtime "$dist" "$release"
    publish_runtime "$dist" "$tmp/flick-vm-$dist"
  done
  IFS=$old_ifs
fi
new_receipt=
echo "Installed $version to $bin_dir/flick"

# Seed the standard library into the package store and pre-check its
# interfaces so the first REPL phrase or build starts fast offline.
echo "Preparing the standard library"
(cd / && "$bin_dir/flick" repl --quiet --eval 0 >/dev/null 2>&1) || true
[ -z "$current" ] || exit 0

case :$PATH: in
  *:"$bin_dir":*) ;;
  *) echo "Add $bin_dir to your PATH, e.g.: export PATH=\"$bin_dir:\$PATH\"" ;;
esac
echo "Projects also need Node.js 24.18 or later and pnpm."
