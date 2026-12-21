#!/bin/sh
# G9-H03: compile named Lean modules in the clean build folder, inside a no-network sandbox.
# usage: G9-H03_sandboxed_build.sh LOGNAME MODULE [MODULE ...]
# Uses the Lean toolchain binaries directly (no elan proxy), a throwaway HOME inside the build
# folder, and the profile G9-H02_build_sandbox.sb (no network; writes only inside the build folder
# and system temp; home folder unreadable except the toolchain and the build folder).
B=$BUILD
T=$HOME/.elan/toolchains/leanprover--lean4---v4.34.1
P=$WORK/scripts/gen9/G9-H02_build_sandbox.sb
LOG="$B/$1.log"; shift
mkdir -p "$B/.home"
cd "$B" || exit 2
START=$(date +%s)
env -i HOME="$B/.home" PATH="$T/bin:/usr/bin:/bin" LANG=en_US.UTF-8 GIT_TERMINAL_PROMPT=0 \
  /usr/bin/sandbox-exec -f "$P" "$T/bin/lake" build "$@" > "$LOG" 2>&1
RC=$?
END=$(date +%s)
echo "G9-H03: lake build $* -> exit $RC after $((END-START)) s" >> "$LOG"
tail -3 "$LOG"
exit $RC
