# Check of two OpenAI challenges: PowerFreeValues and PiExponent

Date: 2026-12-14. Repository `github.com/openai/math` at `0a7d702`, local clone (data only). Build folder `build_abc/` with my own `lakefile.toml`. Lean v4.34.1, Mathlib `d13f23b`.
Why these two: they are among the remaining number-theory challenges that bear on the abc work. Squarefree values of quartics is a classical consequence of abc (Granville 1998), here claimed unconditionally. The irrationality exponent of π belongs to the Diophantine-approximation family of Roth and Vojta. Neither closure imports the abc, Vojta or tensor modules.

## Results

| Check | PowerFreeValues | PiExponent |
|---|---|---|
| Challenge theorem | `OAI.QuarticPowerFree.allDegrees` | `OAI.PiExponent.main` |
| Solution module | `OAI.NumberTheory.PowerFree.Main` | `OAI.NumberTheory.PiExponent.Main` |
| Import closure (in-tree) | 63 files, 23,332 lines, Mathlib only | 869 files, 95,817 lines, Mathlib only |
| Red-flag text scan (sorry, axiom, native_decide, extern, unsafe, run_cmd, …) | 0 | 0 |
| Sandboxed build | exit 0 (one build for both: 9,857 jobs, 1,774 s); only warnings are the two challenge `sorry`s | (same build) |
| Statement comparison (`G9-H05`) | MATCH (7 challenge definitions compared) | MATCH |
| Own phrasing derived from the theorem, axioms pinned | PASS (`Check/PfClosed.lean`) | PASS (`Check/PiClosed.lean`) |
| Non-vacuity / sanity (Mathlib only) | PASS (`Check/PfStatementOnly.lean`) | PASS (`Check/PiStatementOnly.lean`) |
| Axiom audit of compiled modules (`tools/Audit.lean`, both prefixes) | 932 modules, 11,533 theorems, 2,686 definitions; 0 axioms declared; only `propext` and `Classical.choice` referred to; no `sorryAx`, `reduceBool`, `trustCompiler` | (same audit) |
| Kernel replay, as compiled (`G9-H11`: 16 procs × 16 GB, 200 GB guard) | 938/938 modules ok (both closures + 2 challenges + 4 check files), 14,391 declarations, 1,503 s, guard never tripped | (same replay) |
| Paper statement vs Lean | matches Corollary `cor:all-degrees` (see below) | matches Theorem `thm:main` (main.tex L64–71); second conjunct is the sSup form |

Logs: `pfpi_build.log`, `pfpi_build_guard.log`, `pfpi_check.log`, `audit_pfpi.log`; replay in `tools/replay_pfpi/`; module list `tools/pfpi_modules.txt`.

## Statements
**PowerFreeValues** (`ComparatorChallenges/PowerFreeValues.lean`). For f ∈ ℤ[X] irreducible over ℚ with deg f = d ≥ 4 and k = d − 2: if no prime k-th power divides every value (ρ_f(p^k) < p^k for all p), then the Euler product c = ∏_p (1 − ρ_f(p^k)/p^k) converges (Multipliable), c > 0, and #{1 ≤ n ≤ X : f(n) k-free} = cX + o(X).
- PowerFree k a := ∀ p prime, p^k ∤ a. So 0 is never k-free, and negative values are allowed.
- ρ counts residues a ∈ [0, q) with q | f(a).
- Fidelity reading: faithful. The `Multipliable` conjunct is needed because Mathlib's `tprod` of a non-multipliable family is 1; it is present.
- **Paper comparison.** The paper's Theorem `thm:density` (sections/01-introduction.tex L20–29) covers only 4 ≤ d ≤ 8. The Lean statement covers every d ≥ 4. That matches the paper's Corollary `cor:all-degrees` (L113–129), which handles d ≥ 9 by citing Browning (2011) in Xiao's form ((3d+1)/4 ≤ d − 2). The Lean closure proves the d ≥ 9 case itself (`PowerFree/HighDegree.lean`, inside the 63-file closure). So the d ≥ 9 range, cited in the paper, is formalized and kernel-checked here.

**PiExponent** (`ComparatorChallenges/PiExponent.lean`). (1) For every real ν > 2 there is an integer Q ≥ 2 with q^(−ν) ≤ |π − p/q| for all integers p and all q ≥ Q. (2) sSup{ν > 0 : infinitely many rationals r with den r ≥ 2 and 0 < |π − r| < den(r)^(−ν)} = 2.
- Fidelity reading: faithful. (1) is the paper's theorem verbatim. (2) follows from (1) plus Dirichlet's theorem, since the set is (0, 2].
- The result is ineffective (Q depends on ν non-explicitly), as the paper says.

## My own phrasings (Mathlib-only statements, derived from OpenAI's theorems)
Written by a subagent to my specification. I re-ran all four files with `G9-H07`: each gives lean exit 0 with no output. The copied definitions are identical across the statement-only and closed files, with diffs only in comments. Negative control: a file pinning `OAI.PiExponent.main` to the wrong axiom list `[propext]` fails with `#guard_msgs` mismatch, lean exit 1, so the pins are effective.

- `Check/PfStatementOnly.lean`:
  - `KFree k a := a ≠ 0 ∧ ∀ m ≥ 2, ¬ m^k ∣ a`, with any m, not only primes.
  - `rootsMod f q := Nat.card {x : ZMod q // f(x) = 0}`.
  - The local condition is phrased as ∃ n, p^k ∤ f(n).
  - The conclusion is ∃ c > 0, `HasProd` of the local factors to c, plus `Tendsto` (count/N) → c over ℕ.
  - Non-vacuity theorem: Φ₅ = X⁴+X³+X²+X+1 satisfies all three hypotheses (irreducible over ℚ, degree 4, Φ₅(0) = 1).
- `Check/PfClosed.lean`: `pf_closed : Statement` from `allDegrees`, through these bridges: KFree ↔ PowerFree, ρ = rootsMod, ∃-form ⇒ LocallyAdmissible, and real-variable o(X) ⇒ ℕ-limit. Pinned to `[propext, Classical.choice, Quot.sound]`.
- `Check/PiStatementOnly.lean`:
  - `Statement := (∀ p > 2, ¬ LiouvilleWith p π) ∧ LiouvilleWith 2 π`, using Mathlib's `LiouvilleWith`, independent of OpenAI's sSup phrasing.
  - Sanity: the first conjunct fails for Liouville's constant (it is not a vacuous property), and the second conjunct is proved in Mathlib from Dirichlet's theorem.
- `Check/PiClosed.lean`: `pi_closed : Statement`. The first conjunct comes from part (1) via `LiouvilleWith.frequently_lt_rpow_neg`; the second from Dirichlet. Pinned to the standard axioms.

## Method notes (from the referee reads, `reports/gen9/G9-PI0{1,2,3}`)
- PiExponent:
  - The method is a Laurent interpolation determinant with Roth's multi-approximation trick. Roth's lemma is replaced by a center-uniform weighted jet-interpolation theorem over ℂ, proved via a Seshadri-type curve inequality, Philippon-style derivative chains and a residue argument.
  - π enters only through e^{2πij} = 1.
  - The three readers found no gaps.
  - Two of them independently suggest the method should also give μ(log 2) = 2 (SPECULATIVE).
  - Direct relevance to abc looks weak: one fixed logarithm, ineffective, archimedean only.
