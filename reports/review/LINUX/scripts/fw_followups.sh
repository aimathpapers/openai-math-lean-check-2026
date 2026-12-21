#!/bin/bash
# Follow-up runs after the main batch, strictly sequential. Summary: logs/FOLLOWUPS.txt
O=$HOME/openai_math; X=$O/tools; S=$O/logs/FOLLOWUPS.txt
summ() {  # NAME LOGFILE VARIANT
  f=$2
  ok=$(grep -m1 -o "Your solution is okay!" $f)
  nd=$(grep -m1 -oE "nanoda kernel (accepts|rejects)[^.]*|overflowed its stack|Finished with result: [a-z-]+" $f | tr "\n" ";")
  lk=$(grep -m1 -oE "Lean default kernel (accepts|rejects)[^.]*" $f)
  er=$(grep -m1 -oE "uncaught exception: .{0,120}" $f)
  pk=$(awk '/CGROUP-PEAK-BYTES/ {printf "%.1f GB", $2/1e9}' $f)
  echo "$(date '+%F %T') $1 [$3] | $(tail -1 $f) | $ok | $nd | $lk | $er | peak $pk" >> $S
}
for n in PeriodicGroup LogspaceEquality SubexponentialSAT; do
  bash $O/fw_comparator_bigstack.sh $n; summ $n $O/logs/$n.bigstack.log bigstack
done
# Build the proof-irrelevant Comparator variant: same command as tools/fw_setup_tools.sh line 27, no network.
export XDG_RUNTIME_DIR=/run/user/$(id -u)
L350=$X/elan/toolchains/leanprover--lean4---v4.35.0/bin
systemd-run --user --wait --pipe --collect --quiet "--property=RestrictAddressFamilies=~AF_UNIX AF_INET AF_INET6" \
  --property=MemoryMax=16G --working-directory=$X/comparator_pi -E PATH=$L350:/usr/bin:/bin -E HOME=$HOME \
  -- /bin/bash -c "lake build 2>&1 | tail -5" > $O/logs/comparator_pi_build.log 2>&1
echo "$(date '+%F %T') comparator_pi build exit $? : $(tail -2 $O/logs/comparator_pi_build.log | tr '\n' ' ')" >> $S
for n in TruncatedVojta UnboundedVojta EffectiveVojta EffectiveZilberPink MinimalFourTermException; do
  bash $O/fw_comparator_pi.sh $n; summ $n $O/logs/$n.pi.log variant
done
bash $O/fw_comparator_1t.sh SmoothPoincareClearing; summ SmoothPoincareClearing $O/logs/SmoothPoincareClearing.1t.log 1thread
touch $O/followups.done
