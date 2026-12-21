"""Build the Markdown results table from the Framework's SUMMARY.txt (batch) and
FOLLOWUPS.txt (re-runs). Usage: python3 -I make_table.py SUMMARY.txt FOLLOWUPS.txt"""
import re
import sys

GROUP = {}
for g, names in {
    "R3": "TorsionFreeHyperbolic PeriodicGroup ThompsonNonamenability KaplanskyDirectFiniteness "
          "TorsionFreeZeroDivisors HadwigerCounterexample SidorenkoCounterexample ComplexCancellation "
          "Rokhlin CannonGeometricAction UniqueGamesTheorem LogspaceEquality",
    "R4/R5": "CriticalPercolation SmoothPoincare SmoothPoincareClearing CriticalZ3",
    "R6": "BenjaminiSchramm CayleyPercolation YamabeFamily KaplanskyFinitelyPresented OddKaplansky "
          "GroupRingDeterminant ListHadwiger OptimalMaxCut VertexCover MinUncut DirectedFeedback "
          "HoneycombBridgeMassSupport",
    "R7": "ErdosReciprocal SubexponentialSAT LocalSmoothing",
}.items():
    for n in names.split():
        GROUP[n] = g


def parse_batch(path):
    rows = {}
    order = []
    for line in open(path, encoding="utf-8"):
        p = [x.strip() for x in line.split("|")]
        name = p[0].split()[2]
        m = re.search(r"exit (\d+) after (\d+) s", p[1])
        pk = re.search(r"peak ([\d.]+) GB", p[-1])
        if name == "ClassicalABC" and name in rows:
            pass  # keep the later run (the first one's peak line is the bogus systemd one)
        if name not in rows:
            order.append(name)
        rows[name] = dict(rc=int(m.group(1)), secs=int(m.group(2)), ok=(p[2] == "Your solution is okay!"),
                          nanoda=p[3].replace("nanoda:", "").strip(), peak=pk.group(1) if pk else "–")
    return order, rows


def parse_follow(path):
    out = {}
    try:
        lines = open(path, encoding="utf-8").read().splitlines()
    except FileNotFoundError:
        return out
    for line in lines:
        m = re.match(r"\S+ \S+ (\w+) \[([^\]]+)\] \| (.*)", line)
        if not m:
            continue
        name, variant, rest = m.groups()
        p = [x.strip() for x in rest.split("|")]
        e = re.search(r"exit (\d+) after (\d+) s", p[0])
        pk = re.search(r"peak ([\d.]+) GB", p[-1])
        p += [""] * (7 - len(p))  # short lines (e.g. trace runs) have fewer fields
        out.setdefault(name, []).append(dict(variant=variant, rc=int(e.group(1)) if e else None, secs=int(e.group(2)) if e else None,
                         ok=(p[1] == "Your solution is okay!"), nanoda=p[2], lean=p[3], err=p[4], parts=p, peak=pk.group(1) if pk else "–"))
    return out


def render(f):
    """One follow-up run, as text for the Follow-up column."""
    head = f"{f['variant']}: exit {f['rc']}, {f['secs']} s, {f['peak']} GB; "
    if "standalone" in f["variant"]:
        p = f["parts"]
        bits = [p[2], p[5], p[6], p[4] if len(p) > 4 and not p[4].startswith("0 ") else ""]
        return head + ("; ".join(b for b in bits if b) or "no verdict line")
    if "trace" in f["variant"]:
        return head + "; ".join(b for b in f["parts"][1:] if b and not b.startswith("peak"))
    txt = (head + f"{'OK; ' if f['ok'] else ''}{f['nanoda'].rstrip(';') or 'nanoda –'}; {f['lean'] or 'Lean –'}"
           + (f"; {f['err']}" if f['err'] else ""))
    for b in f["parts"]:
        if b.startswith("Finished with result") and b.rstrip(";") not in txt:
            txt += "; " + b.rstrip(";")
    return txt


def verdict(r, fs):
    """Final column: a kernel counts as accepting only if a run actually showed it accepting."""
    full = [f for f in fs if "standalone" not in f["variant"] and "trace" not in f["variant"]]
    both = [f for f in full if f["ok"] and "nanoda kernel accepts" in f["nanoda"] and "accepts" in f["lean"]]
    if both:
        return "**both kernels accept**" + (" (variant)" if "variant" in both[-1]["variant"] else "")
    lean_ok = r["ok"] or any("Lean default kernel accepts" in f["lean"] for f in full)
    lean_rej = any("Lean default kernel rejects" in f["lean"] for f in full)
    nanoda_rej = any("def_eq failed" in f["nanoda"] or "rejects" in f["nanoda"] for f in full) or any(
        "def_eq failed" in " ".join(f["parts"]) for f in fs if "standalone" in f["variant"])
    if lean_rej:
        return "**Lean 4.35 rejects**"
    nanoda_rest_ok = any("standalone, skip" in f["variant"] and "success" in " ".join(f["parts"]) for f in fs)
    if lean_ok and nanoda_rej and nanoda_rest_ok:
        return "**Lean 4.35 accepts**; nanoda rejects 1 theorem (`let` gap), accepts all the rest"
    if lean_ok and nanoda_rej:
        return "**Lean 4.35 accepts**; nanoda rejects (see notes)"
    if lean_ok:
        return "**Lean 4.35 accepts**; nanoda: see notes"
    return "see notes"


def main():
    order, rows = parse_batch(sys.argv[1])
    fol = parse_follow(sys.argv[2]) if len(sys.argv) > 2 else {}
    order.remove("CriticalZ3")
    order.insert(order.index("SmoothPoincareClearing") + 1, "CriticalZ3")
    print("| # | Challenge | Round | Comparator (unmodified) | Time | Peak | Follow-up | Final |")
    print("|---|---|---|---|---|---|---|---|")
    for i, n in enumerate(order, 1):
        r = rows[n]
        if r["ok"]:
            res = "OK; nanoda accepts; Lean 4.35 accepts"
        elif n in ("PeriodicGroup", "LogspaceEquality", "SubexponentialSAT"):
            res = "exit 1: nanoda stack overflow (32 MB default); Lean 4.35 accepts"
        elif n == "SmoothPoincareClearing":
            res = "OOM-kill at 56 GB during nanoda (compare + axioms passed)"
        else:
            res = "exit 1: comparison stops on a helper (proof-only / universe names); kernels not run"
        fs = fol.get(n)
        if fs:
            fu = " → then ".join(render(f) for f in fs)
            final = verdict(r, fs)
        else:
            fu = "–"
            final = "**both kernels accept**" if r["ok"] else "pending"
        print(f"| {i} | {n} | {GROUP.get(n, 'earlier')} | {res} | {r['secs']} s | {r['peak']} GB | {fu} | {final} |")


main()
