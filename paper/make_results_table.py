"""Turn the generated Markdown results table (make_table.py output) into LaTeX rows.

usage: python3 -I make_results_table.py table.md > results_rows.tex
"""
import re
import sys

GROUP = {"earlier": "Dec", "R3": "R3", "R4/R5": "R4/5", "R6": "R6", "R7": "R7"}

# Other public checks found as of 2026-12-21 (see the paper's section on prior checks):
# S = Sutherland's pages (Dec 2026, corrected commit, lake comparator + several kernels),
# R = Rubinstein (ERH), CL = bulk Comparator runs on October 2026 snapshots, T = a separate
# check of the matrix exponent (Nov 2026), "--" = none found.
S = """ClassicalABC EffectiveABC SharpHigherABC MinimalFourTermException ExtendedRiemannHypothesis HeckeArtin
Schanuel SchanuelDiscrepancies AlgebraicIndependenceEPi AlgebraicIndependenceExpPi TranscendentalExpExp
ExponentialPowers FourExponentials ComplexFourExponentials ComplexLogarithms PadicSchanuel PadicLogarithms
HoffmanBasis ZagierMZV RiemannZetaValues CurvePeriodApproximation PiPolynomialApproximation CurvePeriodSubspace
TruncatedVojta EffectiveVojta UnboundedVojta EffectiveZilberPink SmoothPoincare""".split()
CL = """SiegelZeros QuasiRiemannHypothesis DirichletSevenEighths HeckeSevenEighths PiExponent MatrixFields
SidorenkoCounterexample Rokhlin JointDickman HadwigerCounterexample KaplanskyDirectFiniteness PowerFreeValues
UniqueGamesTheorem OptimalMaxCut VertexCover MinUncut DirectedFeedback TorsionFreeHyperbolic PeriodicGroup
ThompsonNonamenability TorsionFreeZeroDivisors ComplexCancellation CannonGeometricAction LogspaceEquality
CriticalPercolation CriticalZ3 HoneycombBridgeMassSupport BenjaminiSchramm CayleyPercolation
KaplanskyFinitelyPresented OddKaplansky GroupRingDeterminant ListHadwiger SubexponentialSAT LocalSmoothing""".split()


def other(name):
    tags = []
    if name in S:
        tags.append("S")
    if name == "ExtendedRiemannHypothesis":
        tags.append("R")
    if name in CL:
        tags.append("CL")
    if name == "MatrixExponent":
        tags.append("T")
    return ", ".join(tags) or "--"


def tex(s):
    return (s.replace("\\", r"\textbackslash{}").replace("&", r"\&").replace("%", r"\%")
             .replace("_", r"\_").replace("#", r"\#").replace("$", r"\$"))


for line in open(sys.argv[1], encoding="utf-8"):
    if not re.match(r"\| \d+ \|", line):
        continue
    c = [x.strip() for x in line.strip().strip("|").split("|")]
    num, name, grp, first, secs, peak, follow, final = c[:8]
    final = final.replace("**", "")
    if final.startswith("both kernels accept"):
        if "(variant)" in final:
            res = "both accept (variant)"
        elif "bigstack" in follow:
            res = "both accept (1 GiB stack)"
        else:
            res = "both accept"
    elif final.startswith("Lean 4.35 accepts"):
        res = "Lean accepts; nanoda: all but 1 theorem"
    else:
        res = "open (out of memory)"
    print(f"{num} & {tex(name)} & {GROUP.get(grp, tex(grp))} & {res} & {other(name)} \\\\")
print("\\bottomrule")  # inside the file: a rule right after \input ends is misplaced
