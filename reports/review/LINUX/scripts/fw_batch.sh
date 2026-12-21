#!/bin/bash
# Runs ON the Framework: fw_batch.sh LISTFILE  -> runs fw_comparator.sh on each name, one at a time.
# Summary lines: ~/openai_math/logs/SUMMARY.txt ; writes LISTFILE.done when finished.
O=$HOME/openai_math
while read -r n; do
  [ -z "$n" ] && continue
  bash $O/fw_comparator.sh "$n" >/dev/null 2>&1
  L=$O/logs/$n.log
  echo "$(date '+%F %T') $n | $(tail -1 $L | sed 's/^FW: //') | $(grep -m1 -oE 'Your solution is okay!|[Rr]ejects[^.]*|does not match[^\n]*|not found[^\n]*' $L | head -c 160) | nanoda: $(grep -m1 -oE 'nanoda kernel (accepts|rejects)' $L | cut -d' ' -f3) | peak $(awk '/^CGROUP-PEAK-BYTES/{printf "%.1f GB", $2/1e9}' $L) $(grep -m1 -oE 'CPU time consumed: [^ ]+' $L)" >> $O/logs/SUMMARY.txt
done < "$1"
touch "$1.done"
