# Aeneas translates flick-scalar to Lean, where its functions are proved.

# The Aeneas release of the `rev` in flick-scalar/proof/lakefile.toml
aeneas_release := "nightly-2026.11.09-5a392f4"
aeneas_sha256 := "54982f0f6bb8ec7080ef9d2a23932aebe6e3c032f32015963bbccc43103f723a"
aeneas_dir := justfile_directory() + "/target/aeneas"

# Install the pinned Aeneas and the Rust nightly of its Charon; needs x86-64 Linux and rustup
aeneas-setup:
    rm -rf {{aeneas_dir}}/bin && mkdir -p {{aeneas_dir}}/bin
    curl -fsSL --retry 3 -o {{aeneas_dir}}/aeneas.tar.gz https://github.com/AeneasVerif/aeneas/releases/download/{{aeneas_release}}/aeneas-linux-x86_64.tar.gz
    echo "{{aeneas_sha256}}  {{aeneas_dir}}/aeneas.tar.gz" | sha256sum --check
    tar -xzf {{aeneas_dir}}/aeneas.tar.gz -C {{aeneas_dir}}/bin
    toolchain=$(sed -n 's/^channel = "\(.*\)"$/\1/p' {{aeneas_dir}}/bin/rust-toolchain) && rustup toolchain install "$toolchain" --profile minimal --component rustc-dev,llvm-tools,rust-src,miri

# Translate flick-scalar to Lean with Aeneas and prove every function of it (see flick-scalar/AGENTS.md)
aeneas:
    cd flick-scalar && PATH="{{aeneas_dir}}/bin:$PATH" charon cargo --preset=aeneas --dest-file {{aeneas_dir}}/flick_scalar.llbc
    cd flick-scalar && {{aeneas_dir}}/bin/aeneas -backend lean {{aeneas_dir}}/flick_scalar.llbc -dest proof
    cd flick-scalar/proof && lake exe cache get
    cd flick-scalar/proof && lake build --wfail
