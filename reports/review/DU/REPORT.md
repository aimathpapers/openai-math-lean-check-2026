# DU: is the degree-uniform abc / Vojta claim plausible?

Written by a research subagent on 2026-12-13 (the harness does not let subagents save files) and saved here by the main session.

The main session independently checked one item. arXiv:2611.40179 is A. Granville, "Consequences of 'No Siegel zeros'", v1 of 30 Nov 2026. Its abstract says: "We give a more precise and arguably easier version of OpenAI's proof that there are no Siegel zeros." OpenAI's repository contains the preprint "Uniform exclusion of Landau–Siegel zeros" (October 1, 2026) and the challenge `lean/ComparatorChallenges/SiegelZeros.lean`. Neither has been checked by this session.

Everything else below is the subagent's work and has not been re-verified.

Labels: VERIFIED-FROM-SOURCE, DERIVED, RECALLED/UNVERIFIED.

**The claims tested.**
- **(B)** `SharpHigherABC.lean`, n = 2, "Theorem B" of the unpublished "Main". For every ε, u > 0 there is a C such that for all number fields F ⊆ E and all a + b + c = 0 in E* with [F(b/a, c/a):F] ≤ 1:

  h ≤ (1+ε)(rad_E + T(E/F)) + C [F:ℚ]^u (1 + d_F).

  With F = E this is abc uniform over all number fields, with polynomial degree cost.
- **(A)** `UnboundedVojta.lean` with b = 1 and F = E: one exceptional set Z covers algebraic points of every degree.

## 1. Verdicts

**(B), n = 2.** No known result contradicts it.
- It follows from the Granville–Stark "uniform abc conjecture" (absolute normalisation, constant independent of the field), and even from Táfula's weaker "O-weak" form, which gives u = 0.
- It does not follow from Vojta's bounded-degree conjecture.
- Category: FOLLOWS FROM (published, unrefuted, non-standard) CONJECTURES. Plausible and far beyond known theorems.
- Confidence about 80% that no existing result refutes it. Its truth is open.

**(A), degree-uniform consequence.** CONSISTENT, STATUS UNCLEAR.
- Levin's counterexamples force a discriminant coefficient of at least 3/2 when Z is independent of degree, and the geometric analogue forces at least dim X. (A) has coefficient C·n^u, so it escapes both.
- It is not implied by Vojta's bounded-degree conjecture.
- Confidence about 65%.

**The u > 0 versus u = 0 boundary.** For CM points, (B) with u > 0 is equivalent to Siegel's (ineffective) theorem, and u = 0 gives no Siegel zeros (DERIVED, §3b). So the quantifier sits exactly at the classical Siegel boundary.

## 2. Key references

- **Táfula, "On Landau–Siegel zeros and heights of singular moduli", Acta Arith. 201 (2021), arXiv 1911.07215.** Read pp. 1–4 and 17–20. VERIFIED-FROM-SOURCE:
  - Thm 1.1: L′/L(1,χ_D) = (1/6)ht(j(τ_D)) − ½ log|D| + C + o(1), with ht(j(τ_D)) = (1/h(D)) Σ_Q π√|D|/a_Q + O(1).
  - Conj. 5.1: ht[a:b:c] < (1+ε)(N_K + log rd_K) + C(K,ε).
  - Conj. 5.2 gives three uniformity hypotheses: (i) O-weak, C = O_ε(log rd_K); (ii) weak, o(log rd_K); (iii) uniform, O_ε(1).
  - Thm 1.2: (i) implies no Siegel zeros.
  - (B) at u = 0 is the same statement as (i), up to constants.
- **Granville–Stark, Invent. Math. 139 (2000).** Via Táfula and Goldfeld's notes; the paper itself was not read. The uniform conjecture is h ≤ (1+ε)(rad + d_K) + κ_ε with κ independent of K; it implies class-number lower bounds.
- **Masser, "On abc and discriminants", Proc. AMS 130 (2002).** Abstract only. The exponent of D_K cannot be 1, and log-power terms are needed. This constrains only the discriminant coefficient, so it is irrelevant to (B), whose coefficient is C·n^u. Whether it refutes Vojta's Conj. 2.3 (as a 2024 survey says) was not verified. That bears on the published Theorem A and the F = K case of (A).
- **Vojta, "A more general abc conjecture" (math/9806171)** and **CIME notes** (read). Bounded-degree conjectures. Vojta: dropping the degree bound "seems to be a reasonable conjecture" with modifications. McQuillan raised doubts. The function-field "1+ε" analogue is proved (McQuillan; Yamanoi).
- **Levin, arXiv 1011.6561** (read pp. 1–8). Z must depend on r; the conjecture fails at r = ∞ even with a degree-dependent O(1); a degree-uniform version needs a d-coefficient ≥ 3/2.
- **Surroca, math/0408168** (read). abc with an explicit constant is equivalent to effective Siegel for S-integral points.

## 3. Test families (DERIVED unless marked)

- **(a) Reductions.** One may take E = ℚ(x) (or E = F(ratios)) because root discriminants rise in towers. The Granville–Stark conjecture and Táfula's (i) each imply (B) for every F and every u ≥ 0.
- **(b) CM points.** Take j = j(τ_D) and E = H(γ₂, γ₃) with d_E = ½ log D + O(1) (RECALLED). Then rad ≤ (5/6)h(j) + O(1), and the principal form gives h(j) ≥ π√D/h(D) − O(1).
  - (B) gives h(D)^{1+u} ≫_u √D/log D, i.e. h(D) ≫ D^{1/(2+2u) − o(1)}. As u → 0 this is Siegel's theorem, ineffective because C is only existential.
  - Conversely, Siegel implies the CM cases of (B).
  - At u = 0, (B) gives no Siegel zeros.
  - An effective C would give an effective class-number bound. That is consistent with the claimed (OpenAI / Granville) no-Siegel-zeros results, but the Lean statement claims only existence.
- **(c) Masser's examples.** Bounded degree, with excess only of lower order. Covered once C ≥ 2.
- **(d) Exceptional units** (rad = 0). (B) predicts h ≤ C n^u (1 + d). No lower-bound constructions were found in the literature. A heuristic family is consistent.
- **(e) Bounded root-discriminant towers.** (B) predicts h ≤ (1+ε) rad + C′ n^u. Nothing is known either way.
- **(f) Belyi.** For g ≥ 2, (B) gives h_pt(P) ≪ n^u (1 + d(P)) + O(1) for all P ∈ C(ℚ̄), with no exceptional set. Unproved but uncontradicted; the function-field analogue is a theorem.
- **(g) Levin's surfaces versus (A).** The ratio to d is a bounded constant, which C·n^u covers.

## 4. What would settle it, and what was not determined

- **Refuting (B)** needs an unconditional family with h − (1+ε)rad ≫ n^u (1 + d) for some u > 0. Candidates: bounded root-discriminant towers, exceptional units, high-degree S-unit solutions.
- **Most useful cross-check:** whether OpenAI's (unpublished) proof gives a computable C. If it does, it contains an effective class-number bound.
- **Not determined:**
  - Masser's constructions (paywalled), and so the claim that Masser refuted Vojta's Conj. 2.3;
  - Granville–Stark's own remarks and Bombieri–Gubler ch. 12;
  - whether d_{ℚ(j)} ≫ log D in general;
  - any assessment of OpenAI's no-Siegel-zeros proof.

The subagent's downloads are in the session scratchpad (`dl_vojta`, `dl_vojta98`, `scripts`), which may be cleared.
