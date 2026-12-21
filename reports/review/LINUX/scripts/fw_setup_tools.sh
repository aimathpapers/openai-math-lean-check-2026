#!/bin/bash
# Runs ON the Framework. Installs elan (Lean), Go and Rust under ~/openai_math/tools only (no PATH edits),
# then builds landrun, lean4export (for Lean v4.34.1), comparator and nanoda_bin.
set -u
X=$HOME/openai_math/tools; cd "$X" || exit 2
export ELAN_HOME=$X/elan RUSTUP_HOME=$X/rustup CARGO_HOME=$X/cargo GOPATH=$X/gopath GOCACHE=$X/gocache GOTOOLCHAIN=local
step() { echo "=== $(date +%T) $*"; }
step elan
[ -x $ELAN_HOME/bin/elan ] || sh elan-init.sh -y --default-toolchain none --no-modify-path >/dev/null 2>&1
$ELAN_HOME/bin/elan toolchain install leanprover/lean4:v4.34.1 2>&1 | tail -1
$ELAN_HOME/bin/elan toolchain install leanprover/lean4:v4.35.0 2>&1 | tail -1
L341=$ELAN_HOME/toolchains/leanprover--lean4---v4.34.1/bin; L350=$ELAN_HOME/toolchains/leanprover--lean4---v4.35.0/bin
$L341/lean --version; $L350/lean --version
step go
if [ ! -x $X/go/bin/go ]; then curl -fsSL https://go.dev/dl/go1.27.5.linux-amd64.tar.gz -o go.tgz && tar -xzf go.tgz && rm go.tgz; fi
$X/go/bin/go version
step landrun
(cd landrun && $X/go/bin/go build -o $X/bin/landrun ./cmd/landrun) 2>&1 | tail -3; mkdir -p $X/bin; ls -l $X/bin/landrun
step rust
if [ ! -x $CARGO_HOME/bin/cargo ]; then curl -fsSL https://sh.rustup.rs -o rustup-init.sh && sh rustup-init.sh -y --no-modify-path --profile minimal >/dev/null 2>&1; fi
$CARGO_HOME/bin/cargo --version
step nanoda
(cd nanoda_lib && PATH=$CARGO_HOME/bin:$PATH cargo build --release 2>&1 | tail -2); ls -l nanoda_lib/target/release/nanoda_bin
step lean4export
(cd lean4export && git checkout -q v4.34.0 && echo leanprover/lean4:v4.34.1 > lean-toolchain && PATH=$L341:/usr/bin:/bin lake build 2>&1 | tail -2); ls -l lean4export/.lake/build/bin/
step comparator
(cd comparator && PATH=$L350:/usr/bin:/bin lake build 2>&1 | tail -2); ls -l comparator/.lake/build/bin/
step done
