"""usage: python3 -I closure_covered.py LEAN_SRC_ROOT ROOT_MODULE OKLIST [OKLIST ...]
Prints how many OAI modules in ROOT_MODULE's import closure appear in the union of the OK lists."""
import os, re, sys
src, root, lists = sys.argv[1], sys.argv[2], sys.argv[3:]
imp_re = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)", re.M)
def imports(mod):
    path = os.path.join(src, *mod.split(".")) + ".lean"
    if not os.path.isfile(path):
        return None
    with open(path, encoding="utf-8", errors="replace") as f:
        return [m for m in imp_re.findall(f.read(200000)) if m.startswith("OAI")]
seen, stack, missing_src = set(), [root], []
while stack:
    m = stack.pop()
    if m in seen:
        continue
    seen.add(m)
    im = imports(m)
    if im is None:
        missing_src.append(m)
        continue
    stack.extend(im)
ok = set()
for l in lists:
    ok |= {x.split()[0] for x in open(l, encoding="utf-8") if x.strip()}
notok = sorted(m for m in seen if m not in ok)
print(f"{root}: {len(seen)} OAI modules in closure; {len(seen) - len(notok)} in the OK lists; {len(notok)} not; "
      f"{len(missing_src)} without a source file")
for m in notok[:10]:
    print("  not in lists:", m)
