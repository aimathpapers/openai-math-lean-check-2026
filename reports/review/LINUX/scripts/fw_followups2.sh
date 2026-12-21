#!/bin/bash
# Second follow-up round (2026-12-19), sequential, with the diagnostic nanoda (tools/nanoda_diag:
# 1 GiB stack, one worker, names the declaration if def_eq fails, progress every 5000 declarations).
O=$HOME/openai_math; X=$O/tools; S=$O/logs/FOLLOWUPS.txt; D=$X/nanoda_diag/target/release/nanoda_bin
sed -e "s|nanoda_bigstack_1t/target/release/nanoda_bin|nanoda_diag/target/release/nanoda_bin|" \
    -e "s|logs/\$NAME.1t.log|logs/\$NAME.diag.log|g" $O/fw_comparator_1t.sh > $O/fw_comparator_diag.sh
sed -e "s|-E HOME=\$HOME|-E HOME=\$HOME -E COMPARATOR_NANODA=$D|" \
    -e "s|logs/\$NAME.pi.log|logs/\$NAME.pidiag.log|g" $O/fw_comparator_pi.sh > $O/fw_comparator_pi_diag.sh
summ() {
  f=$2
  ok=$(grep -m1 -o "Your solution is okay!" $f)
  nd=$(grep -m1 -oE "nanoda kernel (accepts|rejects)[^.]*|overflowed its stack|NANODA-DIAG def_eq failed.{0,200}|Finished with result: [a-z-]+" $f | tr "\n" ";")
  lk=$(grep -m1 -oE "Lean default kernel (accepts|rejects)[^.]*" $f)
  er=$(grep -m1 -oE "uncaught exception: .{0,120}" $f)
  pk=$(awk '/CGROUP-PEAK-BYTES/ {printf "%.1f GB", $2/1e9}' $f)
  echo "$(date '+%F %T') $1 [$3] | $(tail -1 $f) | $ok | $nd | $lk | $er | peak $pk" >> $S
}
TMAX=43200 bash $O/fw_comparator_diag.sh SmoothPoincareClearing
summ SmoothPoincareClearing $O/logs/SmoothPoincareClearing.diag.log diag
TMAX=43200 bash $O/fw_comparator_pi_diag.sh EffectiveZilberPink
summ EffectiveZilberPink $O/logs/EffectiveZilberPink.pidiag.log variant+diag
touch $O/followups2.done
