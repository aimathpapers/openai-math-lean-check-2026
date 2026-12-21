#!/bin/bash
# Runs ON the Framework.  usage: fw_comparator.sh NAME [MEMMAX_GB]
# Writes ~/openai_math/configs/NAME.json (the repository's challenge JSON with enable_nanoda forced true,
# everything else unchanged) and runs Comparator on it from ~/openai_math/build_abc inside a transient user
# systemd unit: no UNIX/IP sockets (README's AF_UNIX guard for Linux < 7.1, plus IP), memory capped.
# Log: ~/openai_math/logs/NAME.log ; last line "FW: NAME exit N after S s".
set -u
NAME=$1; MEM=${2:-56}
O=$HOME/openai_math; X=$O/tools; B=$O/build_abc
L=$X/elan/toolchains/leanprover--lean4---v4.34.1/bin
mkdir -p $O/configs $O/logs
python3 -I -c '
import json,sys
j=json.load(open(sys.argv[1])); j.pop("external_kernels",None); j["enable_nanoda"]=False
json.dump(j,open(sys.argv[2],"w"),indent=1)' "$O/challenges/$NAME.json" "$O/configs/$NAME.pileanonly.json" || exit 2
P=$L:$X/bin:$X/lean4export/.lake/build/bin:$X/nanoda_lib/target/release:/usr/bin:/bin
export XDG_RUNTIME_DIR=/run/user/$(id -u)
S=$(date +%s)
systemd-run --user --wait --pipe --collect --property=RuntimeMaxSec=${TMAX:-14400} \
  "--property=RestrictAddressFamilies=~AF_UNIX AF_INET AF_INET6" \
  --property=MemoryMax=${MEM}G --property=MemorySwapMax=0 \
  --working-directory=$B -E PATH=$P -E HOME=$HOME \
  -- /bin/bash -c "lake env $X/comparator_pi/.lake/build/bin/comparator $O/configs/$NAME.pileanonly.json; rc=\$?; echo CGROUP-PEAK-BYTES \$(cat /sys/fs/cgroup\$(cut -d: -f3 /proc/self/cgroup)/memory.peak); exit \$rc" \
  > $O/logs/$NAME.pileanonly.log 2>&1
RC=$?
echo "FW: $NAME exit $RC after $(( $(date +%s) - S )) s" >> $O/logs/$NAME.pileanonly.log
tail -1 $O/logs/$NAME.pileanonly.log
