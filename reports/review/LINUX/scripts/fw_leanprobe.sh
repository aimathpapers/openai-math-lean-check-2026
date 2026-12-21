#!/bin/bash
# Runs ON the Framework.  usage: fw_leanprobe.sh TAG [MEM_GB] [MAX_S]
# Runs probes/TAG.lean read-only in the build folder with Lean v4.34.1, sandboxed (no sockets,
# memory and time capped). Output: probes/out/TAG.log (+ whatever the probe writes itself).
set -u
TAG=$1; MEM=${2:-14}; MAXS=${3:-1200}
O=$HOME/openai_math; L=$O/tools/elan/toolchains/leanprover--lean4---v4.34.1/bin
export XDG_RUNTIME_DIR=/run/user/$(id -u)
S=$(date +%s)
systemd-run --user --wait --pipe --collect --property=RuntimeMaxSec=$MAXS \
  "--property=RestrictAddressFamilies=~AF_UNIX AF_INET AF_INET6" \
  --property=MemoryMax=${MEM}G --property=MemorySwapMax=0 \
  --working-directory=$O/build_abc -E PATH=$L:/usr/bin:/bin -E HOME=$HOME \
  -- /bin/bash -c "lake env lean $O/probes/$TAG.lean; rc=\$?; echo CGROUP-PEAK-BYTES \$(cat /sys/fs/cgroup\$(cut -d: -f3 /proc/self/cgroup)/memory.peak); exit \$rc" \
  > $O/probes/out/$TAG.log 2>&1
echo "FW: $TAG exit $? after $(( $(date +%s) - S )) s" >> $O/probes/out/$TAG.log
touch $O/probes/out/$TAG.done
