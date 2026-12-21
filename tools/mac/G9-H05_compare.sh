#!/bin/sh
# G9-H05: run tools/Compare.lean for one challenge JSON (read as data) inside the sandbox.
# usage: G9-H05_compare.sh /path/to/Challenge.json
B=$BUILD
T=$HOME/.elan/toolchains/leanprover--lean4---v4.34.1
P=$WORK/scripts/gen9/G9-H02_build_sandbox.sb
ARGS=$(python3 -I -c '
import json,sys
j=json.load(open(sys.argv[1]))
print(j["challenge_module"], j["solution_module"], " ".join(j["theorem_names"]))' "$1") || exit 2
cd "$B" || exit 2
# shellcheck disable=SC2086
env -i HOME="$B/.home" PATH="$T/bin:/usr/bin:/bin" LANG=en_US.UTF-8 \
  /usr/bin/sandbox-exec -f "$P" "$T/bin/lake" env "$T/bin/lean" --run tools/Compare.lean $ARGS
