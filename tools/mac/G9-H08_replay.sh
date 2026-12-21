#!/bin/sh
# G9-H08: bounded kernel replay of the modules listed in a file (one module name per line).
# usage: G9-H08_replay.sh LISTFILE(relative to build folder) LOGNAME [WIDTH]
B=$BUILD
T=$HOME/.elan/toolchains/leanprover--lean4---v4.34.1
P=$WORK/scripts/gen9/G9-H02_build_sandbox.sb
cd "$B" || exit 2
LP="$B/.lake/build/lib/lean"
for d in "$B"/.lake/packages/*/.lake/build/lib/lean; do LP="$LP:$d"; done
S0=$(date +%s)
env -i HOME="$B/.home" PATH="$T/bin:/usr/bin:/bin" LANG=en_US.UTF-8 LEAN_PATH="$LP" \
  /usr/bin/sandbox-exec -f "$P" "$T/bin/lean" --run tools/Replay.lean "$1" "${3:-8}" > "$B/$2.log" 2>&1
RC=$?
echo "G9-H08: replay exit $RC after $(( $(date +%s) - S0 )) s" >> "$B/$2.log"
tail -2 "$B/$2.log"
exit $RC
