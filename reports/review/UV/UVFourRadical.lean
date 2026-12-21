import ComparatorChallenges.MinimalFourTermException

/-!
# UV review: `radical (1, 1, -2) = log 2` over `ℚ`

Sanity check of the challenge's `radical`: for the triple `1 + 1 - 2 = 0` only the prime `2`
has unequal coordinate valuations, and it is weighted by `log N(2) / [ℚ:ℚ] = log 2`.
-/

open NumberField IsDedekindDomain
open OAI.NumberTheory.Vojta.Unbounded

namespace UVFourRad

theorem two_ne_zero' : (2 : 𝓞 ℚ) ≠ 0 := by
  intro h
  have := congrArg Rat.ringOfIntegersEquiv h
  simp at this

theorem prime_two' : Prime (2 : 𝓞 ℚ) := by
  have h : Rat.ringOfIntegersEquiv (2 : 𝓞 ℚ) = 2 := map_ofNat _ 2
  rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv.toMulEquiv]
  change Prime (Rat.ringOfIntegersEquiv (2 : 𝓞 ℚ))
  rw [h]
  exact Int.prime_two

theorem span_two_prime : (Ideal.span {(2 : 𝓞 ℚ)}).IsPrime :=
  (Ideal.span_singleton_prime two_ne_zero').mpr prime_two'

/-- The prime of `𝓞 ℚ` above `2`. -/
noncomputable def v2 : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span {(2 : 𝓞 ℚ)}
  isPrime := span_two_prime
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact two_ne_zero'

theorem mem_iff (v : HeightOneSpectrum (𝓞 ℚ)) : (2 : 𝓞 ℚ) ∈ v.asIdeal ↔ v = v2 := by
  constructor
  · intro h
    have hle : Ideal.span {(2 : 𝓞 ℚ)} ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr h
    have hmax : (Ideal.span {(2 : 𝓞 ℚ)}).IsMaximal :=
      span_two_prime.isMaximal (by rw [Ne, Ideal.span_singleton_eq_bot]; exact two_ne_zero')
    have := hmax.eq_of_le v.isPrime.ne_top hle
    exact HeightOneSpectrum.ext this.symm
  · rintro rfl
    exact Ideal.mem_span_singleton_self _

theorem val_two (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ (2 : ℚ) = 1 ↔ v ≠ v2 := by
  have e : (2 : ℚ) = algebraMap (𝓞 ℚ) ℚ 2 := (map_ofNat _ 2).symm
  rw [e, ne_eq, ← mem_iff, ← v.valuation_lt_one_iff_mem (K := ℚ)]
  have hle := v.valuation_le_one (K := ℚ) (2 : 𝓞 ℚ)
  constructor
  · intro h1 h2; rw [h1] at h2; exact lt_irrefl _ h2
  · intro h; exact le_antisymm hle (not_lt.mp h)

theorem absNorm_v2 : Ideal.absNorm v2.asIdeal = 2 := by
  change Ideal.absNorm (Ideal.span {(2 : 𝓞 ℚ)}) = 2
  rw [Ideal.absNorm_span_singleton]
  have e : (2 : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) 2 := by simp
  rw [e, Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self]
  rfl

theorem radical_112 : radical (![(1 : ℚ), 1, -2]) = Real.log 2 := by
  unfold radical
  rw [finsum_eq_single _ v2]
  · rw [if_neg, absNorm_v2, Module.finrank_self]
    · simp
    · intro h
      have := h 0 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, map_one, Valuation.map_neg] at this
      exact (val_two v2).mp this.symm rfl
  · intro v hv
    rw [if_pos]
    intro i j
    have h2 : v.valuation ℚ (2 : ℚ) = 1 := (val_two v).mpr hv
    fin_cases i <;> fin_cases j <;> simp [Valuation.map_neg, h2]

end UVFourRad

#print axioms UVFourRad.radical_112
