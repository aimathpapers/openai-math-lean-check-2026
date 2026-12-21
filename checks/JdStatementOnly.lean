import Mathlib

/-!
# The joint Dickman law for consecutive integers: an independent phrasing

Statement only (imports nothing but Mathlib).  `gpf n` is the largest prime factor of `n`
(our own definition, `0` for `n ≤ 1`).  `DickmanLike f` characterizes the Dickman function by its
initial values on `[0, 1]` and its integral (delay) equation.  For `0 < a, b < 1`, the proportion of
`2 ≤ n ≤ N` with `gpf n ≤ n^a` and `gpf (n+1) ≤ n^b` tends to `ρ(1/a) ρ(1/b)`, and the proportions
of `n` with `gpf n < gpf (n+1)`, resp. `gpf (n+1) < gpf n`, both tend to `1/2`.
-/

open Filter Topology
open scoped Finset

namespace G9JDStmt

/-- The largest prime factor of `n` (`0` if `n ≤ 1`). -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- `f` is the Dickman function on `[0, ∞)`: continuous, `1` on `[0, 1]`, and
`f u = 1 - ∫_1^u f(t-1)/t dt` for `u ≥ 1`. -/
def DickmanLike (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, f u = 1) ∧
    ∀ u : ℝ, 1 ≤ u → f u = 1 - ∫ t in (1 : ℝ)..u, f (t - 1) / t

/-- The joint Dickman law and the two order laws, in independent phrasing.  (Since `gpf : ℕ → ℕ`,
the counting variable `n` ranges over `ℕ`.) -/
def Statement : Prop :=
  (∀ f, DickmanLike f → ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
    Tendsto (fun N : ℕ =>
        ((#{n ∈ Finset.Icc 2 N | (gpf n : ℝ) ≤ (n : ℝ) ^ a ∧ (gpf (n + 1) : ℝ) ≤ (n : ℝ) ^ b}
          : ℕ) : ℝ) / N)
      atTop (𝓝 (f (1 / a) * f (1 / b)))) ∧
  Tendsto (fun N : ℕ => ((#{n ∈ Finset.Icc 2 N | gpf n < gpf (n + 1)} : ℕ) : ℝ) / N)
    atTop (𝓝 (1 / 2)) ∧
  Tendsto (fun N : ℕ => ((#{n ∈ Finset.Icc 2 N | gpf (n + 1) < gpf n} : ℕ) : ℝ) / N)
    atTop (𝓝 (1 / 2))

/-! ### Sanity checks -/

/-- Sanity (i): `DickmanLike` pins down the classical formula `ρ(u) = 1 - log u` on `[1, 2]`. -/
theorem DickmanLike.eq_one_sub_log {f : ℝ → ℝ} (hf : DickmanLike f) :
    ∀ u ∈ Set.Icc (1 : ℝ) 2, f u = 1 - Real.log u := by
  rintro u ⟨hu1, hu2⟩
  rw [hf.2.2 u hu1]
  have hInt : (∫ t in (1 : ℝ)..u, f (t - 1) / t) = ∫ t in (1 : ℝ)..u, 1 / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    change f (t - 1) / t = 1 / t
    rw [hf.2.1 (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  rw [hInt, integral_one_div_of_pos (by norm_num) (by linarith), div_one]

/-- Sanity (ii): small values of `gpf`. -/
theorem gpf_one : gpf 1 = 0 := by simp [gpf]

theorem gpf_zero : gpf 0 = 0 := by simp [gpf]

theorem gpf_twelve : gpf 12 = 3 := by
  have h : Nat.primeFactors 12 = {2, 3} := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow _ (by norm_num), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]
    rfl
  rw [gpf, h]
  rfl

theorem gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  simp [gpf, hp.primeFactors]

end G9JDStmt
