"""Build the record reuse probe from a pinned, disposable copy of Flick."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = "feaee23e3d18d307241784e07732398282abaa3c"
SOURCE_HASH = "660dd7f9b06a43ee11f4206946e55e52308bee4ff013b63e8cb0b0a6cd33e4d4"
TARGET = ROOT / "target/ownership-vm-reuse"

def build(scratch):
    with subprocess.Popen(["git", "-C", ROOT, "archive", BASE], stdout=subprocess.PIPE) as archive:
        subprocess.run(["tar", "-xf", "-", "-C", scratch], stdin=archive.stdout, check=True)
        if archive.wait() != 0:
            raise RuntimeError(f"could not export {BASE}")

    # The pinned revision predates the rename of `tier0` to `reference` and the move to `vm/flick-vm`.
    vm_heap = scratch / "flick-vm/src/tier0"
    update = vm_heap / "record_update.rs"
    if hashlib.sha256(update.read_bytes()).hexdigest() != SOURCE_HASH:
        raise RuntimeError("record_update.rs differs from the pinned baseline")

    source = update.read_text()
    function = source[source.index("fn update_inner<T>("):]
    predicate = "heap.reuse_enabled && heap.object(object)?.references == 1"
    if function.count(predicate) != 1:
        raise RuntimeError("expected exactly one reference-count guard")
    # Keep every existing entry point and the original update function intact.
    specialized = function.replace("fn update_inner<T>(", "fn bench_exclusive_update<T>(", 1)
    specialized = specialized.replace(predicate, "heap.reuse_enabled", 1)
    with update.open("a") as out:
        out.write('\n' + specialized + '\n#[path = "ownership_reuse_probe.rs"]\nmod probe;\n')
        out.write('pub use probe::run_ownership_reuse;\n')
    shutil.copyfile(HERE / "reuse_probe.rs", vm_heap / "ownership_reuse_probe.rs")
    with vm_heap.with_suffix(".rs").open("a") as out:
        out.write("\npub use record_update::run_ownership_reuse;\n")
    binary = scratch / "flick-vm/src/bin/ownership-reuse-probe.rs"
    binary.write_text("fn main() -> Result<(), Box<dyn std::error::Error>> {\n"
                      "    flick_vm::tier0::run_ownership_reuse()\n}\n")
    subprocess.run(["cargo", "build", "--locked", "--release", "-p", "flick-vm",
                    "--no-default-features", "--features", "record-shapes", "--bin",
                    "ownership-reuse-probe", "--target-dir", TARGET], cwd=scratch, check=True)
    print(TARGET / "release/ownership-reuse-probe")

if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="flick-ownership-reuse-") as directory:
        build(Path(directory))
