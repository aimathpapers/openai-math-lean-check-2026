# MatrixExponent (ω = 9/4) and MatrixFields (ω < 2.37105…): check report

Date: 2026-12-14. Written by the checking session; nothing here is from OpenAI's repository.
Challenges: `ComparatorChallenges/MatrixExponent.{json,lean}` (family 107/379: "The matrix multiplication exponent is nine fourths", Nov 24, 2026) and `ComparatorChallenges/MatrixFields.{json,lean}` (family 107: laser-method upper bound over every field).

## What is claimed (statements read by the main session)
**MatrixExponent.** Over every field F:
- `square_exponent : formalOmega F 1 1 1 = 9/4`
- `dual_exponent : formalAlpha F = 1/2`
- `rectangular_exponent`: for weights sorted x ≥ y ≥ z, ω(a,b,c) = x + y + max(0, (x+y)z − xy)² / (4xyz).

The model:
- division-free straight-line programs (`Gate` = constant | input | add | sub | mul; cost 1 for add/sub/mul, 0 for inputs and constants);
- `FormalCorrect` = identity of polynomials in `MvPolynomial`;
- `wireDimension N w = ⌈N^w⌉₊`;
- ω = `sInf` of admissible τ (cost ≤ C·N^{τ+ε} for every ε > 0).

This is the textbook algebraic model. "ω = 9/4" therefore claims **both** a new algorithm (9/4 = 2.25 < 2.3713, the best published bound, RECALLED) **and** a lower bound N^{2.25−o(1)} for general arithmetic circuits computing matrix multiplication. The lower bound is superlinear in the input size 2N²; published lower bounds for general circuits are only linear, about 3N² (RECALLED). The rectangular formula is consistent with known facts: it lies between max(pairwise sums) and a+b+c, is homogeneous of degree 1, is convex in t on (1,1,t), gives α = 1/2 > 0.3213 (the known lower bound on α), and gives ω(1,1,2) = 3.125 < 3.25 (DERIVED by hand, recalled bounds).

**MatrixFields.** `omega_lt_source_constant : omega F < 2.371054886006746` (and that constant < 2.371056), over every field. The correctness notion here is functional (`P.eval A B = A * B` for all matrices), which is weaker than formal correctness over finite fields. For an upper bound that makes the claim weaker, so the difference is harmless here.

## Checks
| Check | Result |
|---|---|
| Import closure + red-flag scan (G9-H01) | 593 + 355 in-tree files (948 together), Mathlib only; red flags only the `sorry`s of the two challenge files |
| Sandboxed build (`mx_build.log`) | exit 0, 1,271 s; only warnings: the challenge `sorry`s and one auxLemma linter note |
| Statement comparison (G9-H05: `compare_MatrixExponent.log`, `compare_MatrixFields.log`) | MATCH 3/3 and 1/1 (39 and 38 challenge-declared constants compared; universe names agree) |
| Audit with challenges (`audit_mx.log`) | 948 modules, 82,273 theorems, 47,190 definitions, 0 axioms declared, 0 unsafe, 0 opaque; `sorryAx` referred to (from the two challenge files) |
| Audit without challenges (`audit_mx_nochallenge.log`) | 946 modules: `sorryAx` not referred to; outside axioms only `propext`, `Classical.choice`; no `ofReduceBool` / `trustCompiler` / `reduceBool` / `reduceNat` |
| Axiom pins (`Check/MxClosed.lean`, G9-H07 exit 0) | all four solution theorems: `[propext, Classical.choice, Quot.sound]` |
| Unpacked meaning (`Check/MxUnpack.lean`, G9-H07 exit 0, pins pass) | `G9Mx.upper`: every τ > 9/4 is admissible. `G9Mx.lower`: for τ < 9/4 there is ε > 0 such that for every C some N ≥ 1 has no formally correct N×N×N program of cost ≤ C·N^{τ+ε}. `naive_one`: the model is satisfiable (1×1 with one gate). Rules out the `sInf ∅ = 0` and unbounded-below conventions as an explanation. |
| Independent encoding (`Check/Review/MX/Bridge.lean`, 693 lines, by an agent, re-run by the main session: G9-H07 exit 0) | see below |
| Kernel replay, as compiled (`tools/replay_mx/`, with the derived files) | **960/960 ok**, 0 failed, 0 kicked, 2,869 s (8 workers × 12 GB, guard 70 GB not tripped) |

## Independent encoding (Bridge.lean)
A Mathlib-only model was written deliberately differently from OpenAI's. `MyComputes s t` holds when there is `v : Fin s → MvPolynomial` such that:
- each `v i` is `a ± b` or `a * b`, where each operand is a variable, a constant, or some `v j` with `j < i`;
- every target is a variable, a constant, or some `v j`.

The target is `∑ j, X(inl(i,j)) * X(inr(j,k))`, shown equal to the entries of Mathlib's `Matrix.of … * Matrix.of …`. From this come `MyAdmissible` and `myOmega := sInf`.

Proved (axioms pinned):
- `bridge_a` (cost preserved) and `bridge_b` (cost ≤ s);
- `myAdmissible_iff`, `myOmega_eq`, `myOmega_eq_nine_fourths : myOmega F = 9/4`;
- `my_lower`, `my_upper`;
- non-vacuity independent of OpenAI's proofs: `myComputes_naive : MyComputes (2n³)`, and `myOmega_mem_Icc : myOmega F ∈ [2, 3]`, where the lower bound 2 comes from n² distinct non-trivial outputs.

Conclusion: the claim does not depend on OpenAI's encoding; the statement means what the paper says. The agent also found:
- no global instances or notation on ℝ, ℕ, `Fin`, `MvPolynomial` or `^` in the 592 imported OAI modules;
- cosmetic `abbrev …match_1` aliases in `Model.lean`/`FormalCircuit.lean` ("Keep the matcher name exported by earlier builds") that do not affect the definitions.

## Kernel replay
G9-H11 "as compiled" replay (`tools/Replay2.lean`) of all 948 matrix modules plus the 12 derived/dependency-check files: 960 ok, 0 failed, 0 kicked by the watchdog, 0 not attempted (one pass, 2,869 s). The `Check/MxUnpack.lean`, `MxClosed.lean` and `Review/MX/Bridge.lean` files were type-checked by `lean` (G9-H07), which kernel-checks their own declarations.

## Assessment
Lean, as run here, accepts OpenAI's proof that ω = 9/4 over every field. That claim includes a superlinear arithmetic-circuit lower bound, which would be a landmark in algebraic complexity. All checks available on macOS pass: statement match, standard axioms, an independent restatement, and the as-compiled kernel replay. What remains, as with abc: an independent kernel (nanoda / lean4lean) and OpenAI's Comparator on Linux, plus mathematical review of the paper.

Per OpenAI's docs (`lean/docs/107.md`, `379.md`), the result comes from the same "Euclidean geometry in the asymptotic spectrum of tensors" paper whose tensor results feed the abc proof. In Lean the two developments share almost no files (G9-IN01).
