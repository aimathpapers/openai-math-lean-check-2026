#!/bin/sh
# G9-H07: type-check ONE Lean file against the compiled libraries in the clean build folder,
# inside the no-network sandbox, without running lake and without writing any compiled output.
# usage: G9-H07_check_file.sh Check/SomeFile.lean      (path relative to the build folder)
B=$BUILD
T=$HOME/.elan/toolchains/leanprover--lean4---v4.34.1
P=$WORK/scripts/gen9/G9-H02_build_sandbox.sb
cd "$B" || exit 2
LP="$B/.lake/build/lib/lean"
for d in "$B"/.lake/packages/*/.lake/build/lib/lean; do LP="$LP:$d"; done
env -i HOME="$B/.home" PATH="$T/bin:/usr/bin:/bin" LANG=en_US.UTF-8 LEAN_PATH="$LP" \
  /usr/bin/sandbox-exec -f "$P" "$T/bin/lean" -DautoImplicit=false "$1"
echo "G9-H07: lean exit $?"
