#!/bin/sh
# G9-H06 (second version): build every December solution module, the challenge files and the
# archive-ERH check files in the sandbox; compare each challenge with its solution; audit; then
# kernel-replay, with bounded parallelism, every compiled module not already replayed.
B=$BUILD
G=$WORK/scripts/gen9
R=$OPENAI_MATH/lean/ComparatorChallenges
T=$HOME/.elan/toolchains/leanprover--lean4---v4.34.1
cd "$B" || exit 2
MODS=$(tr '\n' ' ' < tools/dec_solution_modules.txt)
CH=$(sed 's/^/ComparatorChallenges./' tools/dec_challenges.txt | tr '\n' ' ')
# shellcheck disable=SC2086
"$G/G9-H03_sandboxed_build.sh" build_december $MODS $CH Check.ErhArchive Check.Archive.ExtendedRiemannHypothesis Check.ArchiveErhProved
echo "== build: errors $(grep -c '^error' build_december.log); warnings outside challenge files and archive copy: $(grep '^warning' build_december.log | grep -v 'ComparatorChallenges/' | grep -vc 'Check/Archive/')"
: > compare_all.log
for c in $(cat tools/dec_challenges.txt); do
  echo "===== $c" >> compare_all.log
  "$G/G9-H05_compare.sh" "$R/$c.json" >> compare_all.log 2>&1
done
echo "== compare: $(grep -c '^RESULT: MATCH' compare_all.log) MATCH of $(wc -l < tools/dec_challenges.txt | tr -d ' '); with problems: $(grep -c '^RESULT: .*PROBLEM' compare_all.log)"
env -i HOME="$B/.home" PATH="$T/bin:/usr/bin:/bin" LANG=en_US.UTF-8 /usr/bin/sandbox-exec -f "$G/G9-H02_build_sandbox.sb" "$T/bin/lake" env "$T/bin/lean" --run tools/Audit.lean OAI > audit_december.log 2>&1
echo "== audit: $(sed -n 1,3p audit_december.log | tr '\n' ' ')"
until grep -q "^G9-H08: replay exit" replay_schanuel.log 2>/dev/null; do sleep 20; done
( cd .lake/build/lib/lean && find OAI Check -name '*.olean' | sed 's/\.olean$//; s/\//./g' | sort -u ) > tools/all_compiled_modules.txt
( cat tools/replayed_ok_erh.txt; grep '^ok ' replay_schanuel.log | sed 's/^ok //' ) | sort -u > tools/replayed_ok_so_far.txt
comm -23 tools/all_compiled_modules.txt tools/replayed_ok_so_far.txt > tools/replay_list_december.txt
echo "== modules compiled: $(wc -l < tools/all_compiled_modules.txt | tr -d ' '); still to replay: $(wc -l < tools/replay_list_december.txt | tr -d ' ')"
"$G/G9-H08_replay.sh" tools/replay_list_december.txt replay_december 12
