#!/bin/bash
# Runs ON the Framework.  usage: fw_nanoda_trace.sh NAME FROM_INDEX [MEMMAX]
# Re-runs nanoda (tools/nanoda_diag3: nanoda_diag2 plus a per-declaration trace; checking logic unchanged)
# on the existing probes/r4/NAME.export with the same config, printing every declaration's name, time and RSS
# from FROM_INDEX on, so the declaration being checked when memory runs out is named.
set -u
NAME=$1; FROM=$2; MEM=${3:-56G}
O=$HOME/openai_math; X=$O/tools; R=$O/probes/r4; F=$O/logs/FOLLOWUPS.txt
export XDG_RUNTIME_DIR=/run/user/$(id -u)
SANDBOX=(systemd-run --user --wait --pipe --collect --property=MemorySwapMax=0
         "--property=RestrictAddressFamilies=~AF_UNIX AF_INET AF_INET6")
PEAK='echo CGROUP-PEAK-BYTES $(cat /sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak)'
f=$R/$NAME.trace.log
S=$(date +%s)
"${SANDBOX[@]}" --property=MemoryMax=$MEM --property=RuntimeMaxSec=7200 --working-directory=$R \
  -E NANODA_DIAG_CAP=20000 -E NANODA_DIAG_TRACE_FROM=$FROM \
  -- /bin/bash -c "$X/nanoda_diag3/target/release/nanoda_bin $R/$NAME.nanoda_cfg.json; rc=\$?; $PEAK; exit \$rc" \
  > $f 2>&1
echo "FW: nanoda_diag3 exit $? after $(( $(date +%s) - S )) s" >> $f
echo "$(date '+%F %T') $NAME [nanoda trace from $FROM, $MEM] | $(tail -1 $f) | last start: $(grep 'NANODA-DIAG start' $f | tail -1 | cut -c1-300) | slow: $(grep -c 'NANODA-DIAG slow' $f) | $(grep -m1 -oE 'Finished with result: [a-z-]+' $f)" >> $F
touch $R/$NAME.trace.done
