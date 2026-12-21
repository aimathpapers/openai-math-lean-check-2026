import ComparatorChallenges.TruncatedVojta

/-! TV sanity checks on the normalisations and local definitions of
`ComparatorChallenges/TruncatedVojta.lean`. No `sorry`; no challenge theorem is used. -/

open AlgebraicGeometry NumberField IsLocalRing
open scoped nonZeroDivisors

namespace TVReview
open OAI.NumberTheory.Vojta

/-- (c1) The normalised log discriminant of `ℚ` is `0`. -/
theorem tv_nld_rat : normalizedLogDiscriminant ℚ = 0 := by
  simp [normalizedLogDiscriminant, Rat.numberField_discr]

/-- (c2) Every finite prime contributes a strictly positive weight `log N(w)`. -/
theorem tv_logAbsoluteNorm_pos {F : Type} [Field F] [NumberField F] (w : Primes F) :
    0 < logAbsoluteNorm w := by
  unfold logAbsoluteNorm
  apply Real.log_pos
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
  have : 1 < Ideal.absNorm w.asIdeal := by omega
  exact_mod_cast this

/-- (c3) `normalizedLogDiscriminant F ≥ 0` for every number field (|disc| ≥ 1). -/
theorem tv_nld_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ normalizedLogDiscriminant F := by
  unfold normalizedLogDiscriminant
  apply div_nonneg _ (by positivity)
  apply Real.log_nonneg
  have h : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs h
  exact_mod_cast this

/-- (c4) In a field (the stalk at a generic point / a 0-dimensional point), the unit
ideal (empty divisor) is a crossing. -/
theorem tv_crossing_top_field (K : Type) [Field K] : Crossing (⊤ : Ideal K) := by
  refine ⟨Empty, inferInstance, Empty.elim, fun a => a.elim, ?_, ?_, 0, Fin.elim0, ?_, ?_⟩
  · rw [Set.range_eq_empty, Ideal.span_empty]
    exact (IsLocalRing.maximalIdeal_eq_bot (R := K)).trans rfl |>.trans rfl
  · rw [ringKrullDim_eq_zero_of_field]; simp
  · intro a; exact a.elim0
  · simp

/-- (c5) In a field, the zero ideal is NOT a crossing (so "D = whole space" is rejected). -/
theorem tv_not_crossing_bot_field (K : Type) [Field K] : ¬ Crossing (⊥ : Ideal K) := by
  rintro ⟨ι, _, z, _, _, hdim, n, i, hi, hI⟩
  rw [ringKrullDim_eq_zero_of_field] at hdim
  have hc : Nat.card ι = 0 := by exact_mod_cast hdim.symm
  have hempty : IsEmpty ι := by
    rw [Nat.card_eq_zero] at hc
    rcases hc with h | h
    · exact h
    · exact absurd h (not_infinite_iff_finite.mpr inferInstance)
  have hn : n = 0 := by
    rcases n with _ | n
    · rfl
    · exact (hempty.false (i 0)).elim
  subst hn
  simp at hI

/-- (c6) In a DVR, the maximal ideal (a smooth divisor through the closed point) is a crossing. -/
theorem tv_crossing_dvr_max (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    Crossing (maximalIdeal R) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  refine ⟨Unit, inferInstance, fun _ => ϖ, fun a b _ => rfl, ?_, ?_, 1, fun _ => (), ?_, ?_⟩
  · rw [hm]; congr 1; ext x; simp
  · rw [IsDiscreteValuationRing.ringKrullDim_eq_one]; simp
  · intro a b _; exact Subsingleton.elim a b
  · rw [hm]; simp

/-- (c7) In a DVR, a doubled divisor `(ϖ²)` is NOT a crossing: `Crossing` enforces reducedness. -/
theorem tv_not_crossing_dvr_sq (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (ϖ : R) (hϖ : Irreducible ϖ) :
    ¬ Crossing (Ideal.span {ϖ ^ 2}) := by
  rintro ⟨ι, _, z, hz, hmax, hdim, n, i, hi, hI⟩
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at hdim
  have hc : Nat.card ι = 1 := by exact_mod_cast hdim.symm
  have hsub : Subsingleton ι := by
    rw [Nat.card_eq_one_iff_unique] at hc; exact hc.1
  have hn : n ≤ 1 := by
    have := Nat.card_le_card_of_injective i hi
    simpa [hc] using this
  have hmϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  -- `ϖ^2 ∉ span {ϖ}`-type contradiction in both cases
  interval_cases n
  · -- I = span {1} = ⊤, but ϖ^2 is not a unit
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Ideal.span_singleton_one] at hI
    have : IsUnit (ϖ ^ 2) := by
      rw [← Ideal.span_singleton_eq_top]; exact hI
    exact hϖ.not_isUnit ((isUnit_pow_iff two_ne_zero).mp this)
  · -- I = span {z (i 0)} = maximal ideal = span {ϖ}
    simp only [Fin.prod_univ_one] at hI
    have hrange : Set.range z = {z (i 0)} := by
      ext a; constructor
      · rintro ⟨j, rfl⟩; simp [Subsingleton.elim j (i 0)]
      · rintro rfl; exact ⟨_, rfl⟩
    rw [hrange] at hmax
    rw [← hI] at hmax
    rw [hmϖ] at hmax
    -- span {ϖ} = span {ϖ^2} forces ϖ ∣ unit-multiple contradiction
    have hdvd : ϖ ∈ Ideal.span {ϖ ^ 2} := hmax ▸ Ideal.mem_span_singleton_self ϖ
    rw [Ideal.mem_span_singleton] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hne : ϖ ≠ 0 := hϖ.ne_zero
    have : ϖ * 1 = ϖ * (ϖ * c) := by
      calc ϖ * 1 = ϖ := mul_one _
        _ = ϖ ^ 2 * c := hc
        _ = ϖ * (ϖ * c) := by ring
    have h1 : (1 : R) = ϖ * c := mul_left_cancel₀ hne this
    exact hϖ.not_isUnit ⟨⟨ϖ, c, h1.symm, by rw [mul_comm]; exact h1.symm⟩, rfl⟩

/-- (c8) `count` is nonnegative. -/
theorem tv_count_nonneg {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    {π : X ⟶ sp k} (M : CountingModel π) (D : Set X)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) :
    0 ≤ count M D x := by
  unfold count
  apply div_nonneg _ (by positivity)
  apply finsum_nonneg
  intro w
  split_ifs
  · exact (tv_logAbsoluteNorm_pos w).le
  · exact le_rfl

/-- (c9) Junk value: if infinitely many primes are "hit" (which happens exactly for points
on the boundary), `count` is `0` rather than `+∞`. Harmless in the theorems because the
boundary is always excluded (`D ⊆ Z`, `D ⊆ E π D`), but worth recording. -/
theorem tv_count_zero_of_infinite {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    {π : X ⟶ sp k} (M : CountingModel π) (D : Set X)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F)
    (h : {w : Primes F | Hit M D x w}.Infinite) :
    count M D x = 0 := by
  unfold count
  rw [finsum_of_infinite_support, zero_div]
  convert h using 1
  ext w
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw, _⟩; exact hw
  · intro hw; exact ⟨hw, (tv_logAbsoluteNorm_pos w).ne'⟩

end TVReview

#print axioms TVReview.tv_nld_rat
#print axioms TVReview.tv_logAbsoluteNorm_pos
#print axioms TVReview.tv_nld_nonneg
#print axioms TVReview.tv_crossing_top_field
#print axioms TVReview.tv_not_crossing_bot_field
#print axioms TVReview.tv_crossing_dvr_max
#print axioms TVReview.tv_not_crossing_dvr_sq
#print axioms TVReview.tv_count_nonneg
#print axioms TVReview.tv_count_zero_of_infinite
