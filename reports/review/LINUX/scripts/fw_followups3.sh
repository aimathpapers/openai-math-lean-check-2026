#!/bin/bash
# Third follow-up round (2026-12-19). Runs ON the Framework. Waits until round two is finished (one heavy job
# at a time), then:
#  1. exports, with the same lean4export Comparator uses, only the closure of the public theorem
#     OAI.Geometry.ExoticSphere.SlotAction.PolynomialAction.baseChange (it uses the private baseChange_fixed that
#     nanoda rejected), plus Comparator's usual extra export targets;
#  2. runs tools/nanoda_diag2 on that export with Comparator's nanoda settings, checking only baseChange_fixed
#     (every declaration before it in dependency order was accepted in the full run), to report where def_eq fails;
#  3. runs the unmodified Comparator on SmoothPoincareClearing with enable_nanoda false, to get the Lean v4.35.0
#     kernel's verdict, which neither nanoda run reached.
set -u
O=$HOME/openai_math; X=$O/tools; B=$O/build_abc; F=$O/logs/FOLLOWUPS.txt; R=$O/probes/r3
L=$X/elan/toolchains/leanprover--lean4---v4.34.1/bin
export XDG_RUNTIME_DIR=/run/user/$(id -u)
mkdir -p $R
while [ ! -f $O/followups2.done ]; do sleep 60; done
echo "$(date '+%F %T') round 3 starting" >> $F

SANDBOX=(systemd-run --user --wait --pipe --collect --property=MemorySwapMax=0
         "--property=RestrictAddressFamilies=~AF_UNIX AF_INET AF_INET6")
PEAK='echo CGROUP-PEAK-BYTES $(cat /sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak)'

# 1. narrow export
T="Quot Quot.mk Quot.lift Quot.ind OAI.Geometry.ExoticSphere.SlotAction.PolynomialAction.baseChange propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
S=$(date +%s)
"${SANDBOX[@]}" --property=MemoryMax=40G --property=RuntimeMaxSec=7200 --working-directory=$B \
  -E PATH=$L:/usr/bin:/bin -E HOME=$HOME -E LEAN_ABORT_ON_PANIC=1 \
  -- /bin/bash -c "$L/lake env $X/lean4export/.lake/build/bin/lean4export OAI.Geometry.ExoticSphere.SlotAction.BaseChange -- $T > $R/basechange.export; rc=\$?; $PEAK; exit \$rc" \
  > $R/export.log 2>&1
echo "FW: export exit $? after $(( $(date +%s) - S )) s, $(wc -c < $R/basechange.export) bytes, $(wc -l < $R/basechange.export) lines" >> $R/export.log
echo "$(date '+%F %T') baseChange export | $(tail -1 $R/export.log)" >> $F

# 2. nanoda_diag2, checking only baseChange_fixed
python3 -I -c '
import json,sys
json.dump({"use_stdin": False, "export_file_path": sys.argv[1],
           "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
           "unpermitted_axiom_hard_error": True, "num_threads": 4,
           "nat_extension": True, "string_extension": True, "print_success_message": True},
          open(sys.argv[2], "w"), indent=1)' "$R/basechange.export" "$R/nanoda_cfg.json"
S=$(date +%s)
"${SANDBOX[@]}" --property=MemoryMax=40G --property=RuntimeMaxSec=14400 --working-directory=$R \
  -E NANODA_DIAG_ONLY=PolynomialAction.baseChange_fixed -E NANODA_DIAG_CAP=20000 \
  -- /bin/bash -c "$X/nanoda_diag2/target/release/nanoda_bin $R/nanoda_cfg.json; rc=\$?; $PEAK; exit \$rc" \
  > $R/nanoda_only.log 2>&1
echo "FW: nanoda_diag2 exit $? after $(( $(date +%s) - S )) s" >> $R/nanoda_only.log
echo "$(date '+%F %T') baseChange_fixed alone [diag2] | $(tail -1 $R/nanoda_only.log) | $(grep -m1 -oE 'NANODA-DIAG site: .*' $R/nanoda_only.log) | $(grep -m1 -oiE 'checked .{0,80}|success.{0,80}' $R/nanoda_only.log)" >> $F

# 3. Lean kernel only, unmodified Comparator
sed -e 's|j\["enable_nanoda"\]=True|j["enable_nanoda"]=False|' \
    -e 's|\$O/configs/\$NAME\.json|$O/configs/$NAME.leanonly.json|g' \
    -e 's|logs/\$NAME\.log|logs/$NAME.leanonly.log|g' $O/fw_comparator.sh > $O/fw_comparator_leanonly.sh
TMAX=43200 bash $O/fw_comparator_leanonly.sh SmoothPoincareClearing
f=$O/logs/SmoothPoincareClearing.leanonly.log
echo "$(date '+%F %T') SmoothPoincareClearing [lean-only] | $(tail -1 $f) | $(grep -m1 -o 'Your solution is okay!' $f) | $(grep -m1 -oE 'nanoda kernel[^.]*' $f) | $(grep -m1 -oE 'Lean default kernel (accepts|rejects)[^.]*' $f) | $(grep -m1 -oE 'uncaught exception: .{0,120}' $f) | peak $(awk '/CGROUP-PEAK-BYTES/ {printf "%.1f GB", $2/1e9}' $f)" >> $F
touch $O/followups3.done
