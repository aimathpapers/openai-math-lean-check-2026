import ComparatorChallenges.TruncatedVojta

/-!
# XC: normalization checks for `count` and `normalizedLogDiscriminant`

* `normalizedLogDiscriminant_eq_zero_of_finrank_one`: `d(F) = 0` when `[F:ℚ] = 1`.
* `count_le_log_rad`: if every prime `w` counted by `Hit` has prime absolute norm dividing `n`,
  and the absolute norm is injective on the counted primes, and `[F:ℚ] = 1`, then
  `count ≤ log rad(n)`. (This is the normalization step "truncated count = log rad(abc)" for
  rational points; no model geometry is involved.)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

namespace XC

open OAI.NumberTheory.Vojta

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- Radical, as in the ClassicalABC challenge. -/
def rad (n : ℕ) : ℕ := n.primeFactors.prod id

lemma one_le_rad (n : ℕ) : 1 ≤ rad n :=
  Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma log_rad_nonneg (n : ℕ) : 0 ≤ Real.log (rad n) :=
  Real.log_nonneg (by exact_mod_cast one_le_rad n)

lemma log_rad_eq (n : ℕ) : Real.log (rad n) = ∑ p ∈ n.primeFactors, Real.log p := by
  unfold rad
  rw [Nat.cast_prod, Real.log_prod]
  · rfl
  · intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- `d(F) = 0` for a number field of degree one. -/
theorem normalizedLogDiscriminant_eq_zero_of_finrank_one (F : Type) [Field F] [NumberField F]
    (h : Module.finrank ℚ F = 1) : normalizedLogDiscriminant F = 0 := by
  have hinj : Function.Injective (Algebra.ofId ℚ F).toLinearMap :=
    (algebraMap ℚ F).injective
  have hsurj : Function.Surjective (Algebra.ofId ℚ F).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [h, Module.finrank_self])).mp hinj
  let e : ℚ ≃ₐ[ℚ] F := AlgEquiv.ofBijective (Algebra.ofId ℚ F) ⟨hinj, hsurj⟩
  have hd : NumberField.discr F = 1 := by
    rw [← NumberField.discr_eq_discr_of_algEquiv ℚ e, NumberField.discr_rat]
  unfold normalizedLogDiscriminant
  rw [hd]
  simp

variable {X : Scheme.{0}} {k : Type} [Field k] [NumberField k] {π : X ⟶ sp k}

/-- Truncated count of a degree-one point is at most `log rad n` when every counted prime has
prime norm dividing `n` and distinct counted primes have distinct norms. -/
theorem count_le_log_rad (M : CountingModel π) (D : Set X)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) (n : ℕ)
    (hF : Module.finrank ℚ F = 1)
    (hprime : ∀ w, Hit M D x w →
      Nat.Prime (Ideal.absNorm w.asIdeal) ∧ Ideal.absNorm w.asIdeal ∣ n)
    (hn : n ≠ 0)
    (hinj : Set.InjOn (fun w : Primes F => Ideal.absNorm w.asIdeal) {w | Hit M D x w}) :
    count M D x ≤ Real.log (rad n) := by
  unfold count
  rw [hF, Nat.cast_one, div_one]
  set f : Primes F → ℝ := fun w => if Hit M D x w then logAbsoluteNorm w else 0 with hf
  have hnonneg : ∀ w, 0 ≤ f w := by
    intro w
    simp only [hf, logAbsoluteNorm]
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  by_cases hfin : (Function.support f).Finite
  · rw [finsum_eq_sum_of_support_subset f (s := hfin.toFinset) (by simp)]
    have hsub : ∀ w ∈ hfin.toFinset, Hit M D x w := by
      intro w hw
      rw [Set.Finite.mem_toFinset, Function.mem_support] at hw
      by_contra hc
      exact hw (by simp [hf, hc])
    calc ∑ w ∈ hfin.toFinset, f w
        = ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.asIdeal : ℕ) := by
          apply Finset.sum_congr rfl
          intro w hw
          simp [hf, hsub w hw, logAbsoluteNorm]
      _ = ∑ p ∈ hfin.toFinset.image (fun w : Primes F => Ideal.absNorm w.asIdeal),
            Real.log (p : ℕ) := by
          rw [Finset.sum_image]
          intro w hw w' hw' he
          exact hinj (hsub w hw) (hsub w' hw') he
      _ ≤ ∑ p ∈ n.primeFactors, Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
            obtain ⟨hpr, hdvd⟩ := hprime w (hsub w hw)
            exact Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn⟩
          · intro p _ _
            exact Real.log_natCast_nonneg _
      _ = Real.log (rad n) := (log_rad_eq n).symm
  · rw [finsum_of_infinite_support hfin]
    exact log_rad_nonneg n

/-- On an intermediate field of `ℚ̄/ℚ` the two `ℚ`-module structures give the same `finrank`. -/
lemma finrank_intermediateField_eq (E : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    @Module.finrank ℚ E _ _ (Algebra.toModule (A := E) (R := ℚ)) = Module.finrank ℚ E := rfl

end XC

#print axioms XC.normalizedLogDiscriminant_eq_zero_of_finrank_one
#print axioms XC.count_le_log_rad
