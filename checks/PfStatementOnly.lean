import Mathlib

/-!
# Power-free values of irreducible integer polynomials: an independent phrasing

Statement only (imports nothing but Mathlib).  For an integer polynomial `f` of degree `d ≥ 4`,
irreducible over `ℚ`, and with no "fixed" prime-power divisor `p ^ (d - 2)` of all its values, the
proportion of `1 ≤ n ≤ N` for which `f n` is `(d - 2)`-free tends to a positive limit `c`, which is
the (convergent) Euler product of the local densities
`1 - #{x ∈ ℤ/p^(d-2) | f x = 0} / p^(d-2)`.

The definitions below are deliberately phrased differently from the OpenAI challenge file
(`k`-free via all `m ≥ 2` instead of primes, roots counted in `ZMod q` instead of residues in
`range q`, local condition as "some value escapes `p^k`", and the asymptotic as a limit of
proportions along `ℕ` together with `HasProd`).
-/

open Polynomial Filter Topology
open scoped Polynomial Finset

namespace G9PFStmt

/-- `a` is `k`-free: it is nonzero and no `m ^ k` with `m ≥ 2` divides it. -/
def KFree (k : ℕ) (a : ℤ) : Prop :=
  a ≠ 0 ∧ ∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ k ∣ a)

/-- Number of roots of `f` in `ℤ / q ℤ`. -/
noncomputable def rootsMod (f : ℤ[X]) (q : ℕ) : ℕ :=
  Nat.card {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).eval x = 0}

open scoped Classical in
/-- The power-free-values density theorem, in independent phrasing. -/
def Statement : Prop :=
  -- (the ascription `(n : ℕ)` below makes the counting variable range over `ℕ`, not `ℤ`)
  ∀ f : ℤ[X], Irreducible (f.map (Int.castRingHom ℚ)) → 4 ≤ f.natDegree →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ^ (f.natDegree - 2) ∣ f.eval n)) →
    ∃ c : ℝ, 0 < c ∧
      HasProd (fun p : Nat.Primes =>
        1 - (rootsMod f (p.val ^ (f.natDegree - 2)) : ℝ) / (p.val : ℝ) ^ (f.natDegree - 2)) c ∧
      Tendsto (fun N : ℕ =>
          ((#{n ∈ Finset.Icc 1 N | KFree (f.natDegree - 2) (f.eval ((n : ℕ) : ℤ))} : ℕ) : ℝ) / N)
        atTop (𝓝 c)

/-- Non-vacuity: all three hypotheses of `Statement` hold for `f = Φ₅ = X⁴ + X³ + X² + X + 1`. -/
theorem cyclotomic_five_satisfies_hypotheses :
    Irreducible ((cyclotomic 5 ℤ).map (Int.castRingHom ℚ)) ∧
      4 ≤ (cyclotomic 5 ℤ).natDegree ∧
      ∀ p : ℕ, p.Prime → ∃ n : ℤ,
        ¬ ((p : ℤ) ^ ((cyclotomic 5 ℤ).natDegree - 2) ∣ (cyclotomic 5 ℤ).eval n) := by
  have hdeg : (cyclotomic 5 ℤ).natDegree = 4 := by
    rw [natDegree_cyclotomic, Nat.totient_prime (by norm_num)]
  refine ⟨?_, hdeg.ge, ?_⟩
  · rw [map_cyclotomic]
    exact cyclotomic.irreducible_rat (by norm_num)
  · intro p hp
    refine ⟨0, ?_⟩
    rw [hdeg, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by norm_num : 1 < 5)]
    intro h
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact hpZ.not_dvd_one (dvd_trans (dvd_pow_self _ (by norm_num)) h)

end G9PFStmt
