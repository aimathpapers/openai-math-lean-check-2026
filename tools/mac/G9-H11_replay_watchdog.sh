#!/bin/sh
# G9-H11: "as compiled" kernel replay (tools/Replay2.lean) of a module list in separate short-lived
# sandboxed processes, with a watchdog that (a) kills any ONE worker above PERPROC_GB or stuck on
# one module for IDLE_S seconds, recording the module it was on ("kicked"), and (b) stops the whole
# run if the workers together exceed TOTAL_GB.  Unfinished modules of a killed worker are re-queued
# in the next pass, without the kicked module.  Only processes started by this script are killed.
# usage: G9-H11_replay_watchdog.sh LISTFILE OUTDIR PROCS CHUNK PERPROC_GB IDLE_S TOTAL_GB [MAXPASS]
B=$BUILD
W=$WORK/scripts/gen9/G9-H10_worker.sh
cd "$B" || exit 2
LIST="$1"; OUT="$2"; PROCS="$3"; CHUNK="$4"; PER="$5"; IDLE="$6"; TOTALCAP="$7"; MAXPASS="${8:-4}"
rm -rf "$OUT"; mkdir -p "$OUT"
sort -u "$LIST" > "$OUT/todo.txt"
: > "$OUT/ok.txt"; : > "$OUT/kicked.txt"; : > "$OUT/failed.txt"
S0=$(date +%s); pass=1
while [ -s "$OUT/todo.txt" ] && [ "$pass" -le "$MAXPASS" ] && [ ! -f "$OUT/GUARD.txt" ]; do
  D="$OUT/pass$pass"; mkdir -p "$D"
  split -a 4 -l "$CHUNK" "$OUT/todo.txt" "$D/chunk_"
  find "$D" -name 'chunk_*' ! -name '*.log' | sort > "$D/.chunks"
  xargs -P "$PROCS" -n 1 "$W" < "$D/.chunks" &
  XPID=$!
  while kill -0 "$XPID" 2>/dev/null; do
    NOW=$(date +%s); TOT=0
    ps -Ao pid=,rss=,args= | grep "tools/Replay2.lean $D/chunk_" | grep -v grep > "$D/.ps"
    while read -r pid rss rest; do
      chunk=${rest##* }; gb=$(( rss / 1048576 )); TOT=$(( TOT + gb ))
      cur=$(grep '^start ' "$chunk.log" 2>/dev/null | tail -1)
      if [ "$gb" -ge "$PER" ]; then
        echo "KILL rss ${gb}GB $chunk $(date +%H:%M:%S) $cur" >> "$OUT/WATCHDOG.txt"; kill -9 "$pid"
      elif [ -f "$chunk.log" ]; then
        mt=$(stat -f %m "$chunk.log")
        if [ $(( NOW - mt )) -ge "$IDLE" ]; then
          echo "KILL idle $(( NOW - mt ))s ${gb}GB $chunk $(date +%H:%M:%S) $cur" >> "$OUT/WATCHDOG.txt"; kill -9 "$pid"
        fi
      fi
    done < "$D/.ps"
    if [ "$TOT" -gt "$TOTALCAP" ]; then
      echo "GUARD: workers at ${TOT} GB at $(date +%H:%M:%S); stopping the run" >> "$OUT/GUARD.txt"
      kill "$XPID" 2>/dev/null
      while read -r pid rss rest; do kill -9 "$pid" 2>/dev/null; done < "$D/.ps"
    fi
    sleep 10
  done
  wait "$XPID" 2>/dev/null
  find "$D" -name 'chunk_*.log' -exec cat {} + | grep '^ok ' | sed 's/^ok //; s/ \[.*//' >> "$OUT/ok.txt"
  find "$D" -name 'chunk_*.log' -exec cat {} + | grep '^FAILED ' | sed 's/^FAILED //; s/:.*//' >> "$OUT/failed.txt"
  for f in $(find "$D" -name 'chunk_*.log'); do
    grep -q '^REPLAY DONE' "$f" && continue
    m=$(grep '^start ' "$f" | tail -1 | sed 's/^start //')
    [ -n "$m" ] && ! grep -q "^ok $m \|^FAILED $m:" "$f" && echo "$m" >> "$OUT/kicked.txt"
  done
  sort -u -o "$OUT/ok.txt" "$OUT/ok.txt"; sort -u -o "$OUT/kicked.txt" "$OUT/kicked.txt"; sort -u -o "$OUT/failed.txt" "$OUT/failed.txt"
  sort -u "$OUT/ok.txt" "$OUT/kicked.txt" "$OUT/failed.txt" > "$OUT/.done"
  comm -23 "$OUT/todo.txt" "$OUT/.done" > "$OUT/.todo2"; mv "$OUT/.todo2" "$OUT/todo.txt"
  echo "pass $pass: ok $(wc -l < "$OUT/ok.txt" | tr -d ' '), kicked $(wc -l < "$OUT/kicked.txt" | tr -d ' '), failed $(wc -l < "$OUT/failed.txt" | tr -d ' '), still to do $(wc -l < "$OUT/todo.txt" | tr -d ' '), $(( $(date +%s) - S0 )) s" | tee -a "$OUT/PASSES.txt"
  pass=$(( pass + 1 ))
done
echo "G9-H11: $(wc -l < "$OUT/ok.txt" | tr -d ' ') ok, $(wc -l < "$OUT/failed.txt" | tr -d ' ') failed, $(wc -l < "$OUT/kicked.txt" | tr -d ' ') kicked by the watchdog, $(wc -l < "$OUT/todo.txt" | tr -d ' ') not attempted, of $(sort -u "$LIST" | wc -l | tr -d ' '); guard tripped: $(test -f "$OUT/GUARD.txt" && echo yes || echo no); $(( $(date +%s) - S0 )) s" | tee "$OUT/SUMMARY.txt"
