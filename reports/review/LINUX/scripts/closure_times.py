"""Estimate per-challenge kernel work from the Mac's per-module replay logs.

usage: python3 -I closure_times.py LEAN_SRC_ROOT TOOLS_DIR ROOT_MODULE [ROOT_MODULE ...]
Prints, for each root, the number of OAI modules in its import closure and the
summed replay ms / constants of those modules (from tools/replay_*/pass*/*.log).
"""
import os
import re
import sys

src, tools = sys.argv[1], sys.argv[2]
roots = sys.argv[3:]

imp_re = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)", re.M)
cache = {}


def imports(mod):
    if mod in cache:
        return cache[mod]
    path = os.path.join(src, *mod.split(".")) + ".lean"
    res = []
    if os.path.isfile(path):
        with open(path, encoding="utf-8", errors="replace") as f:
            head = f.read(200000)
        res = [m for m in imp_re.findall(head) if m.startswith("OAI")]
    cache[mod] = res
    return res


def closure(root):
    seen, stack = set(), [root]
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack.extend(imports(m))
    return seen


ok_re = re.compile(r"^ok (\S+) \[.*?; (\d+) constants; (\d+) ms\]")
times = {}
for d in sorted(os.listdir(tools)):
    p = os.path.join(tools, d)
    if not (d.startswith("replay") and os.path.isdir(p)):
        continue
    for dp, _, fs in os.walk(p):
        for fn in fs:
            if fn.endswith(".log"):
                with open(os.path.join(dp, fn), encoding="utf-8", errors="replace") as f:
                    for line in f:
                        m = ok_re.match(line)
                        if m:
                            mod, c, ms = m.group(1), int(m.group(2)), int(m.group(3))
                            # keep the smallest time seen (least contention)
                            if mod not in times or ms < times[mod][1]:
                                times[mod] = (c, ms)

for r in roots:
    cl = closure(r)
    have = [m for m in cl if m in times]
    ms = sum(times[m][1] for m in have)
    cs = sum(times[m][0] for m in have)
    top = sorted(have, key=lambda m: -times[m][1])[:6]
    print(f"{r}: {len(cl)} OAI modules in closure, {len(have)} with replay times; "
          f"{cs} constants; summed replay {ms/1000:.0f} s")
    for m in top:
        print(f"    {times[m][1]/1000:7.0f} s  {times[m][0]:5d} consts  {m}")

for r in roots:
    cl = [m for m in closure(r) if m in times]
    ts = sorted(times[m][1] / 1000 for m in cl)
    if not ts:
        continue
    med = ts[len(ts) // 2]
    excess = sum(max(0.0, t - med) for t in ts)
    print(f"{r}: median module {med:.1f} s; summed time above the median {excess:.0f} s; "
          f"modules over 60 s: {sum(t > 60 for t in ts)}, summing to {sum(t for t in ts if t > 60):.0f} s")
