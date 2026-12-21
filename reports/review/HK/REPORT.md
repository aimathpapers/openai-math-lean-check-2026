# HK — Fidelity of the Hecke 7/8 challenge statement (2026-12-13)

Challenge: `ComparatorChallenges/HeckeSevenEighths.lean` (sha256 cb5e404fa65a502c…, byte copy of the
repository file). Review by a subagent; this file written by the main session (subagents cannot write
report files).

## Main-session verification

- Re-ran `scripts/gen9/G9-H07_check_file.sh` on all three files (in parallel): `HKNonVacuity.lean`
  (45 lines), `HKDirichlet.lean` (686), `HKDirichletCopy.lean` (930) — all `lean exit 0`; only
  deprecation warnings (`if_neg`/`if_pos`); no sorry / axiom / native_decide / admit in the text;
  7 `#print axioms` lines per Dirichlet file, every one exactly [propext, Classical.choice, Quot.sound].
- `HKDirichlet.lean` and `HKNonVacuity.lean` import the COMPILED challenge module
  (`.lake/build/lib/lean/ComparatorChallenges/HeckeSevenEighths.olean`, built 21:37 by my sandboxed
  build from the byte-identical source); `HKDirichletCopy.lean` repeats the proofs on a verbatim copy
  of challenge lines 1–236 under a renamed namespace.
- Read the statements Lean printed / the source:
  - `LFunction_hasSum_O : ∀ χ {s}, 1 < s.re → HasSum (fun α : O => if α = 0 then 0 else
    elementCoeff χ α / ((Algebra.norm ℤ α : ℤ) : ℂ) ^ s / 6) (LFunction χ s)`.
  - `LFunction_differentiableAt (χ) (h0 : s ≠ 0) (h1 : s ≠ 1) : DifferentiableAt ℂ (LFunction χ) s`.
  - `pole_iff χ : (χ.residue ≠ 1 → DifferentiableAt ℂ (LFunction χ) 1) ∧ (χ.residue = 1 →
    π^1 · Γ(1)⁻¹ · g₀ / 6 ≠ 0)`, with `LFunction_residue` giving (s−1)·LFunction χ s → that value.
  - `LFunction_unitCharacter_hasSum`: modulus ⊤ gives (1/6) Σ_{α≠0} N(α)^{−s} (Dedekind zeta of Q(ζ₃)).
  - Non-vacuity: `trivialCharacter` (modulus ⊤, period 1) and `principalMod2` (modulus (2), period 2)
    are constructed; `rfl` checks of the coercions in `coefficients` and `xShift`.
- Only principal-residue characters are constructed explicitly; a non-principal one is not (not needed
  for non-vacuity).

## Verdict: FAITHFUL (PROVED-IN-LEAN for the series identity, holomorphy and pole set)

`HeckeFamily.LFunction χ` is the Hecke L-function of a finite-order ray-class character of Q(√−3)
(any nonzero modulus, so imprimitive characters included; extended by zero off ideals coprime to the
modulus) — the September paper's own definition (build/paper.tex lines 52–63, per the agent). No wrong
factor, shift or normalisation; `hpole` is exactly the pole set in the region; `Character` covers every
finite-order Hecke character (O is a PID, 6 units, imaginary quadratic so no infinite-place
conditions); the statement is not vacuous. One consequence: for χ ≠ 1 the statement includes
L(1, χ) ≠ 0 (classically true, and part of the paper's claim).

## Agent report (verbatim, condensed headings)

Lean files in `Check/Review/HK/`: `HKDirichlet.lean` (imports the compiled challenge; source SHA
matches the repository), `HKDirichletCopy.lean` (same proofs against a verbatim copy, in case the
compiled module was stale), `HKNonVacuity.lean` (two Characters; `rfl` checks of coercions
`Fin N → ℕ → ℤ/ℝ`, `e : Fin 2 ↦ 0/1`).

Theorems (PROVED-IN-LEAN, `HKDirichlet.lean`):
1. `LFunction_hasSum`: Re s > 1 ⇒ LFunction χ s = Σ_{(x,y)≠0} χ(x+yω)/(x²−xy+y²)^s / 6.
2. `LFunction_hasSum_O`: Re s > 1 ⇒ LFunction χ s = (1/6) Σ_{α∈O, α≠0} χ(α mod 𝔪)/N(α)^s; supporting `norm_coordinateElement` (N(x+yω) = x²−xy+y²) and `coordinateElement_bijective` (ℤ² ≅ O via Mathlib's integral power basis).
3. `LFunction_differentiableAt`: holomorphic at every s ≠ 0, 1, so on {Re s > 7/8} ∖ {1} it is the analytic continuation.
4. `LFunction_residue`: (s−1)·LFunction χ s → π·Γ(1)⁻¹·g₀/6 as s → 1.
5. `pole_iff`: residue ≠ 1 ⇒ differentiable at 1; residue = 1 ⇒ that residue is nonzero. Orthogonality `sum_coefficients_eq_zero` / `sum_coefficients_ne_zero` via the additive map (ℤ/N)² → O/𝔪 (onto, equal fibres).
6. `LFunction_unitCharacter_hasSum`: modulus ⊤ ⇒ Dedekind zeta of Q(ζ₃).

Q1 (derivation; each step also in Lean): with N = period, w(a,b) = χ(a+bω): each parityPair theta is Σ_{m,n} exp(−πt[N²(m+α)² + 3N²(n+β)²]), α = (2a−b−Ne)/(2N), β = (b+Ne)/(2N). Put x = (m+n)N + a, y = (2n+e)N + b: N(m+α) = x − y/2, N(n+β) = y/2, exponent (x−y/2)² + 3(y/2)² = x² − xy + y² = N(x+yω). ((a,b),e,(m,n)) ↦ (x,y) is a bijection [0,N)²×{0,1}×ℤ² → ℤ² (Lean equivalence `E` via `Int.divModEquiv`). (The prompt's x² + xy + y² was a slip; the code correctly realises x² − xy + y².) Since N ∈ 𝔪, χ(x+yω) = w(x mod N, y mod N). f₀ = χ(0) (only ((0,0),0) has both shifts ≡ 0), i.e. the z = 0 term. `WeakFEPair.hasMellin` (k = 1 < Re s) gives Λ(s) = Γ(s)π^{−s} Σ_{z≠0} χ(z)N(z)^{−s}; π^sΓ(s)⁻¹ removes it. /6 = number of units (Mathlib Cyclotomic/Three.lean:51; `three_pid`, PID.lean:34). Residue check (DERIVED): g₀ = (2/(√3N²)) Σ χ(a+bω); for χ = 1 residue π φ(𝔪)/(3√3 N𝔪) = ζ_K residue π/(3√3) × Π_{𝔭|𝔪}(1 − N𝔭^{−1}). Matches.

Q2 edge cases: modulus ⊤ (zero ring, only MulChar is 1, weight 1 on 0 too; f₀ = 1 removes z = 0) gives ζ_{Q(√−3)}, `hpole` always excludes s = 1 there. Imprimitive characters allowed; removed Euler factors have no zeros in Re s > 0, so equivalent to the primitive statement (paper.tex:176). `hpole` = pole set: Lean's Λ(1) = Λ₀(1) − f₀ (the (1/0)·g₀ term is 0), equal to the analytic value iff g₀ = 0 iff residue ≠ 1; other junk value at s = 0 (Γ(0)⁻¹ = 0), outside the region.

Q3 coverage/vacuity: Cl_𝔪 ≅ (O/𝔪)^×/image(O^×) (h = 1, no infinite places), so ray-class characters mod 𝔪 ↔ MulChars on O/𝔪 trivial on unit images (= `residue` + `unit_trivial`); a `period` always exists (e.g. N𝔪); LFunction independent of the period for Re s > 1 (item 1) hence everywhere relevant. Characters exist (Lean); `hs`, `hpole` satisfiable (e.g. s = 2).

Representation choices (not mathematical differences): characters on elements rather than ideals (equivalent, PID); any modulus allowed (matches the paper; same zeros in Re s > 0); `period` extra parameter; Lean junk values only at s = 0 and the excluded pole.
