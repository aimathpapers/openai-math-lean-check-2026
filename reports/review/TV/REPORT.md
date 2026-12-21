# TV review: `ComparatorChallenges/TruncatedVojta.lean`, fidelity and non-vacuity

Written by a review subagent on 2026-12-13 (the harness did not let it save files) and saved here by the main session. The main session re-ran both test files: both exit 0, and every result depends only on `[propext, Classical.choice, Quot.sound]`. The `NonVacuity.lean` results rely on OpenAI's proved `geometric_and_arithmetic_setup`, which passed the kernel re-check. The main session has not independently checked the paper comparison.

Labels: PROVED-IN-LEAN, READ-AND-COMPARED, SUSPECTED. Paper references are line numbers in `main.tex` of the Vojta paper:
- Theorem A = `thm:vojta` (253–266), plus the non-effective remark (286–296).
- Theorem B = `thm:open` (404–414), with τ defined at 391–401.
- Theorem C = `thm:lang` (437–452).
- Height convention: 1052–1063.

## 1. Verdicts

**`truncated_height_inequality` (281–291): FAITHFUL WITH DIFFERENCES.** Every hypothesis maps to the paper (READ-AND-COMPARED):
- X smooth, proper and integral over a number field.
- `HasNormalCrossings`: étale-local, a product of distinct regular parameters, possibly empty.
- `IsLine A ∧ Big π A`.
- A proper model over O_{K,S₀} (`CountingModel`).
- `r ≥ 1` and `ε > 0`.

The conclusion matches:
- Z is closed, proper and contains D.
- The count is truncated: each good prime counts once, with weight log N(w), divided by [F:ℚ].
- The discriminant term is log|disc F|/[F:ℚ] with coefficient 1.
- The degree condition is [F:K] ≤ r.

Z depends on X, D, A, the model, r and ε, but not on the heights; C is chosen after the heights. This is the paper's own non-effective consequence (286–296).

Differences from the headline Theorem A:
- Z and C are not shown to be computable here. Effectivity is the subject of `EffectiveVojta.lean`.
- C is a real number, not a positive integer.
- The clause "if dim X > 0 any integer C can be prescribed" is missing; it is in `EffectiveVojta.lean`.
- The contact subscheme is fixed as the closure of j(D), where the paper allows any 𝒟 with generic support D. That changes the count only by O(1).

**`height_bound_on_open` (381–392): FAITHFUL.** Every hypothesis maps (READ-AND-COMPARED):
- X projective, geometrically integral, 0 < dim X.
- D closed and not all of X.
- `Pair`: X over K̄ has a resolution on which K_V+Δ is big.
- H ample.
- Any counting model, r ≥ 1, and 0 < c < `slopeThreshold`.

`slopeThreshold` is (eq:tau). `E π D` matches 383–389. C is chosen after r, c and h_H.

**`strong_bombieri_lang` (405–422): FAITHFUL.** Parts (i) and (ii) match the paper, over finitely generated fields of characteristic zero (READ-AND-COMPARED).

## 2. Issues, most severe first

1. **Effectivity is not in this file (medium, scope).** Theorem A here only says "there exist Z and C" (287–291), whereas the paper (257–265) says they can be computed. Any claim of effectivity depends on `EffectiveVojta.lean:1035–1053`.
2. **No concrete example of the outer hypotheses (low).** Lean never exhibits a real pair satisfying `Pair` or a positive-dimensional smooth proper X with a normal-crossings boundary. If `Pair` could never hold, Theorems B and C would be vacuous. By reading the definitions are standard (SUSPECTED fine, not proved). Every other hypothesis is shown satisfiable once the outer data are given.
3. **Unbounded heights are not checked (low).** `normalizedLogDiscriminant ≥ 0` and `count ≥ 0` are PROVED-IN-LEAN. The `formula` for heights matches the paper's convention (READ-AND-COMPARED).
4. **`count` returns 0, not +∞, when infinitely many primes hit (informational).** This happens exactly for points on D. It is harmless because D ⊆ Z. PROVED-IN-LEAN (`tv_count_zero_of_infinite`).
5. **Choice-based and sSup/sInf default values are ruled out (informational).** PROVED-IN-LEAN via OpenAI's `Setup`:
   - `logCanonicalBundle` is a genuine ω_X(D);
   - `ord` satisfies its defining property;
   - `slopeThreshold`'s sup and inf are genuine bounds, and τ > 0.
6. **Standard notions (informational, READ-AND-COMPARED):** `Projective`, `Ample`, `Big`, the pullback of ideal sheaves, the pseudoeffective closure and `Hermitian`.
7. **Everything lives in universe 0 (cosmetic).**

## 3. Lean tests (all exit 0)

**`Sanity.lean`** imports only the challenge module.
- `tv_nld_rat`: `normalizedLogDiscriminant ℚ = 0`.
- `tv_nld_nonneg`, `tv_logAbsoluteNorm_pos`.
- `tv_count_nonneg`, `tv_count_zero_of_infinite`.
- `Crossing` checks:
  - in a field, the unit ideal is a crossing and the zero ideal is not;
  - in a DVR, the maximal ideal is a crossing and (ϖ²) is not.

**`NonVacuity.lean`** imports `OAI.NumberTheory.Vojta.Main`.
- `tv_thmA_inner_hyps_satisfiable`: the log canonical bundle is genuine, Weil heights exist, counting models exist, and fields of definition exist.
- `tv_nc_is_divisor`, `tv_weil_unique_up_to_bounded`.
- `tv_thmBC_hyps_satisfiable`: E is closed, proper and contains D, and some admissible c exists.
- `tv_threshold_genuine`, `tv_pair_resolution_independent`, `tv_formula_genuine`, `tv_ample_big`.

**Degeneracy attacks: none succeeded.**

OpenAI's assembly (`OAI/NumberTheory/Vojta/Main.lean:56–118`) is about 10 lines per theorem. It works through bridging lemmas (`Comparison/*`) into a core development of about 76.7k lines; there is no bypass visible.

## 4. Not checked

- The internals of the 76.7k-line proof.
- The bridging lemmas beyond their statements.
- A concrete example for the outer hypotheses.
- Unboundedness of heights.
- `EffectiveVojta.lean` and `UnboundedVojta.lean`.
- Whether Mathlib's `Smooth`, `Etale` and `GeometricallyIntegral` are the standard notions.
