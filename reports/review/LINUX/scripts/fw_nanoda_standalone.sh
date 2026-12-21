#!/bin/bash
# Runs ON the Framework.  usage: fw_nanoda_standalone.sh NAME [SKIP_SUBSTRING]
# nanoda without Comparator around it. Inside Comparator, both exports stay in memory while nanoda runs.
#  1. export the solution module of challenges/NAME.json with Comparator's own target list
#     (builtin Quot targets, theorem names, permitted axioms, primitives, definition names) and the same lean4export;
#  2. run tools/nanoda_diag2 (one worker, 1 GiB stack; checking logic unchanged) with Comparator's nanoda settings.
#     If SKIP_SUBSTRING is given, declarations whose name contains it are not checked (each skip is logged).
# The comparison and the axiom check are Comparator's job and are not repeated here.
set -u
NAME=$1; SKIP=${2:-}
O=$HOME/openai_math; X=$O/tools; B=$O/build_abc; R=$O/probes/r4; F=$O/logs/FOLLOWUPS.txt
L=$X/elan/toolchains/leanprover--lean4---v4.34.1/bin
export XDG_RUNTIME_DIR=/run/user/$(id -u)
mkdir -p $R
read -r MOD TARGETS < <(python3 -I -c '
import json, sys
j = json.load(open(sys.argv[1]))
ax = j["permitted_axioms"]
prim = ("Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor "
        "Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char "
        "optParam autoParam semiOutParam outParam").split()
t = (["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] if "Quot.sound" in ax else []) + j["theorem_names"] + ax + prim \
    + (j.get("definition_names") or [])
print(j["solution_module"], " ".join(t))' "$O/challenges/$NAME.json")
SANDBOX=(systemd-run --user --wait --pipe --collect --property=MemorySwapMax=0
         "--property=RestrictAddressFamilies=~AF_UNIX AF_INET AF_INET6")
PEAK='echo CGROUP-PEAK-BYTES $(cat /sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak)'
{ echo "module: $MOD"; echo "targets: $TARGETS"; df -h $R | tail -1; } > $R/$NAME.export.log
S=$(date +%s)
"${SANDBOX[@]}" --property=MemoryMax=40G --property=RuntimeMaxSec=7200 --working-directory=$B \
  -E PATH=$L:/usr/bin:/bin -E HOME=$HOME -E LEAN_ABORT_ON_PANIC=1 \
  -- /bin/bash -c "$L/lake env $X/lean4export/.lake/build/bin/lean4export $MOD -- $TARGETS > $R/$NAME.export; rc=\$?; $PEAK; exit \$rc" \
  >> $R/$NAME.export.log 2>&1
echo "FW: export exit $? after $(( $(date +%s) - S )) s, $(wc -c < $R/$NAME.export) bytes" >> $R/$NAME.export.log
python3 -I -c '
import json, sys
j = json.load(open(sys.argv[1]))
json.dump({"use_stdin": False, "export_file_path": sys.argv[2], "permitted_axioms": j["permitted_axioms"],
           "unpermitted_axiom_hard_error": True, "num_threads": 4, "nat_extension": True,
           "string_extension": True, "print_success_message": True}, open(sys.argv[3], "w"), indent=1)' \
  "$O/challenges/$NAME.json" "$R/$NAME.export" "$R/$NAME.nanoda_cfg.json"
ENVSKIP=(); [ -n "$SKIP" ] && ENVSKIP=(-E "NANODA_DIAG_SKIP=$SKIP")
S=$(date +%s)
"${SANDBOX[@]}" --property=MemoryMax=56G --property=RuntimeMaxSec=43200 --working-directory=$R \
  -E NANODA_DIAG_CAP=20000 "${ENVSKIP[@]}" \
  -- /bin/bash -c "$X/nanoda_diag2/target/release/nanoda_bin $R/$NAME.nanoda_cfg.json; rc=\$?; $PEAK; exit \$rc" \
  > $R/$NAME.nanoda.log 2>&1
echo "FW: nanoda_diag2 exit $? after $(( $(date +%s) - S )) s" >> $R/$NAME.nanoda.log
f=$R/$NAME.nanoda.log
echo "$(date '+%F %T') $NAME [nanoda standalone${SKIP:+, skip $SKIP}] | $(tail -1 $f) | $(tail -1 $R/$NAME.export.log) | $(grep -m1 -oE 'NANODA-DIAG def_eq failed.{0,200}|overflowed its stack' $f) | $(grep -m1 -oE 'NANODA-DIAG progress [0-9]+/[0-9]+ done.*' $f) | $(grep -c 'NANODA-DIAG skipped' $f) skipped | $(grep -m1 -ioE '.{0,60}(success|no errors|checked).{0,80}' $f) | $(grep -m1 -oE 'Finished with result: [a-z-]+' $f) | peak $(awk '/CGROUP-PEAK-BYTES/ {printf "%.1f GB", $2/1e9}' $f)" >> $F
