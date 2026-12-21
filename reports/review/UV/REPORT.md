# UV review: `UnboundedVojta.lean` and `MinimalFourTermException.lean`

Written by a review subagent on 2026-12-13 (the harness did not let it save files) and saved here by the main session. The main session re-ran `UVRelative.lean`, `UVFourSanity.lean` and `UVFourRadical.lean`: all exit 0, and all 24 printed results depend only on `[propext, Classical.choice, Quot.sound]`.

The main session independently confirmed the provenance finding:
- None of the 12 December-11 preprint sources states either result. The abc paper's main theorems are `thm:abc`, `thm:binary`, `thm:curves` and `thm:scales`, and the stray matches for "four-term" and "unbounded degree" are unrelated.
- OpenAI's proof comments cite a document "Main" by line numbers and labels (e.g. "Main lines 3370–3483", "Main (l.3189ff)", `eq:fo-cert`, `lem:switch`).
- `fo-cert` occurs in none of the repository's 8,331 `.tex` files. `lem:switch` occurs only in an unrelated Hodge-conjecture paper, apparently a label collision.

**Addendum by the main session (2026-12-13):** the published challenge `SharpHigherABC.lean` (`sharp_higher_abc`) has the same provenance.
- OpenAI's proof files call it "Theorem B", for example `OAI/NumberTheory/Vojta/Unbounded/HigherAbc/HeightInequality.lean:16` ("Sharp higher abc (Theorem B)").
- The abc paper's LaTeX does not state it; its only degree wording is "fields of bounded degree".
- So Theorems A (relative Vojta), B (sharp higher abc) and C (four-term exception) all come from the unpublished "Main", although `docs/383.md` lists them under the published papers.
- B with F = E is abc uniform over all number fields: h ≤ (1+ε) rad_E + C_{ε,u} [E:ℚ]^u (1 + d_E), with no exceptional set. Its plausibility is under separate research.

Labels: [LEAN] = PROVED-IN-LEAN, [READ] = READ-AND-COMPARED, [SUSP] = SUSPECTED.

## Provenance (applies to both files)

Neither theorem appears in either December-11 paper. The scope note `lean/docs/383.md` files both results under those papers, which overstates where they come from. Neither statement could be compared with its real source.

## 1. `relative_truncated_height_inequality`

**Verdict: STRONGER THAN PAPER compared with Theorem A (Vojta main.tex 252–266). Fidelity to its actual source is UNCLEAR. No vacuity or degeneracy found.**

**Hypotheses:** as Theorem A [READ].

**Conclusion:** Z (closed, proper, containing D) is chosen before the heights and before u > 0; C comes after. Then for any number fields F ⊆ E, any E-point P and x = σ∘P with [F(P):F] ≤ b:

  h_{K+D}(x) ≤ N_E(D,P) + T(E/F) + η·h_L(x) + C·[F:ℚ]^u·(1 + d_F),

where T(E/F) = (1/[E:ℚ]) Σ_w (e_w − 1) log Nw is the loss term in the paper's Cor. "Three marks" (336–339) [READ].

Taking F = K and E = K(x) gives the non-effective Theorem A, since T ≤ d (Serre) [READ; not formalised].

**Issues:**
1. **High (scope).** With b = 1 and F = E, one exceptional set covers algebraic points of every degree, with cost C·[E:ℚ]^u(1 + d_E). This is `uniform_all_degrees` [LEAN, as an implication from the verbatim statement]. Neither paper states this, and its plausibility was not assessed.
2. **Low.** `charge` sums over all primes of E with the tame exponent e − 1.
3. **Low.** No effectivity here.
4. **Low.** F and K are not tied by instances; harmless.
5. **Info.** `run_cmd auxLemmasExt.setState` at line 258.

**Non-vacuity [READ]:**
- the choice in `logCanonicalBundle` is satisfiable (OpenAI `Comparison/Variety.lean:182–186`);
- Weil functions exist and are unique up to O(1) (`Comparison/WeilHeight.lean`).

Sign checks [LEAN]: cost ≥ 1, cost over ℚ = 1, charge ≥ 0, charge E E = 0.

## 2. `minimal_four_term_exception`

**Verdict: UNCLEAR relative to the papers (no counterpart).** Internally it faithfully encodes "smallest closed exceptional set for h ≤ c·rad + C·B_u(E), c > 1, plus computable curve equations for rational c". No degeneracy found. Computability is genuinely enforced.

**Definitions [READ unless marked]:**
- `radical` is the truncated counting function; radical(1,1,−2) over ℚ = log 2 [LEAN].
- `projectiveHeight` is the absolute height (checked against Mathlib).
- `Place`, `genus` (Riemann deficiency), `marks`, `Box` and `Closed` are standard.
- Junk values are neutralised.

**Minimality is real:** `smallest_iff` and `smallest_unique` [LEAN]; `proper` excludes the whole of U; `Estimate` is non-trivial. The set should be nonempty: the vanishing-subsum diagonals have g = 0 and r = 2 [SUSP; by hand]. Lean confirms that x₀+1 gives a degree-1 `Curve` [LEAN].

**Computability:** Mathlib `Computable` with standard instances [LEAN]. The decoders are faithful: a code pins down a unique real root, and bad codes fail [LEAN on examples].

**Issues:**
1. **High (provenance).** No paper statement.
2. **Medium (interpretation).** "Exception" is relative to an inequality quantified over all number fields, so the smallest set for a fixed field could be smaller.
3. **Low.** `CanCompute` is classical existence, covers only the curve equations (not C), and only codes with decodeRat > 1.
4. **Info.** The `no_expose` field structure on K is harmless.

## 3. Lean tests (all exit 0, standard axioms only)

| File | Results |
|---|---|
| `UVRelative.lean` | `cost_ge_one`, `cost_rat`, `charge_self`, `charge_nonneg`, `finrank_pointField_self`; `uniform_all_degrees` and `rational_base`, both implications from `RelStmt` (the verbatim statement as a hypothesis). An unprinted `example` checks that `RelStmt` is the challenge type. |
| `UVFourSanity.lean` | Decoder checks; `sqrt2_*`; `zero_poly_fails`, `empty_interval_fails`, `two_roots_fails`; `clause_poly_ne_zero`; `canCompute_gives_computable`; `estimate_anti`; `smallest_iff`, `smallest_unique`; `radical_const`, `radical_units`; `diag_*`. |
| `UVFourRadical.lean` | `radical_112`: radical(1,1,−2) over ℚ = log 2. |

No cheap proof of either theorem was found. OpenAI's final proofs are one-line assemblies on top of about 29k lines (272 files; 9.3k for Four), with explicit bridges and no bypass seen.

## 4. Vocabulary versus TruncatedVojta.lean

- UnboundedVojta lines 1–253 are textually identical to TruncatedVojta, comments aside.
- Only TruncatedVojta has `Projective`, `Ample`, `vanishing` and `IsEffectiveCartier`.
- Only UnboundedVojta has `cost`, `charge` and `pointField`.
- `cost` and `normalizedLogDiscriminant` in MinimalFourTermException are identical to UnboundedVojta's.

## 5. Not checked

- The "Main" source document (not in the repository).
- `projectiveHeight` on explicit tuples.
- The genus and marks of an explicit curve, so nonemptiness of `bad c` is not proved in Lean.
- Positive-dimensional satisfiability in Lean.
- T(E/F) ≤ d_E − d_F in Lean.
- The plausibility of the degree-uniform claim.
- A full audit of OpenAI's proof tree.
