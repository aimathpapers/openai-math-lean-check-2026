#!/bin/bash
# Round four (2026-12-19). Runs ON the Framework, one job at a time, after round three:
#  1. EffectiveZilberPink, Lean v4.35.0 kernel only (enable_nanoda false), under the proof-irrelevant Comparator
#     variant (the unmodified Comparator stops on helper-proof differences before any kernel runs);
#  2. EffectiveZilberPink, nanoda alone on the solution export (twice OOM-killed inside Comparator);
#  3. SmoothPoincareClearing, nanoda alone on the full solution export, skipping only
#     PolynomialAction.baseChange_fixed (explained: nanoda's let handling), so every other declaration is checked.
set -u
O=$HOME/openai_math; F=$O/logs/FOLLOWUPS.txt
while [ ! -f $O/followups3.done ]; do sleep 60; done
echo "$(date '+%F %T') round 4 starting" >> $F
sed -e 's|j\["enable_nanoda"\]=True|j["enable_nanoda"]=False|' \
    -e 's|\$O/configs/\$NAME\.json|$O/configs/$NAME.pileanonly.json|g' \
    -e 's|logs/\$NAME\.pi\.log|logs/$NAME.pileanonly.log|g' $O/fw_comparator_pi.sh > $O/fw_comparator_pi_leanonly.sh
TMAX=43200 bash $O/fw_comparator_pi_leanonly.sh EffectiveZilberPink
f=$O/logs/EffectiveZilberPink.pileanonly.log
echo "$(date '+%F %T') EffectiveZilberPink [variant, lean-only] | $(tail -1 $f) | $(grep -m1 -o 'Your solution is okay!' $f) | $(grep -m1 -oE 'nanoda kernel[^.]*' $f) | $(grep -m1 -oE 'Lean default kernel (accepts|rejects)[^.]*' $f) | $(grep -m1 -oE 'uncaught exception: .{0,120}' $f) | $(grep -m1 -oE 'Finished with result: [a-z-]+' $f) | peak $(awk '/CGROUP-PEAK-BYTES/ {printf "%.1f GB", $2/1e9}' $f)" >> $F
bash $O/fw_nanoda_standalone.sh EffectiveZilberPink
bash $O/fw_nanoda_standalone.sh SmoothPoincareClearing PolynomialAction.baseChange_fixed
touch $O/followups4.done
