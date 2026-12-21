import Mathlib

/-! Statement-fidelity probe for ComparatorChallenges/ErdosReciprocal.lean.
Definitions below are copied verbatim from that file (lines 7-25), placed in a
probe namespace instead of `OAI.Erdos3`. Mathlib only. -/

namespace ErdosProbe

def HasAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

open scoped BigOperators

noncomputable def reciprocalTerm (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then (n : ℝ)⁻¹ else 0

def ReciprocalProgressionTheorem : Prop :=
  ∀ A : Set ℕ, ¬ Summable (reciprocalTerm A) → ∀ k : ℕ, HasAP A k

/-! ## The hypothesis -/

theorem reciprocalTerm_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ reciprocalTerm A n := by
  unfold reciprocalTerm
  split_ifs <;> positivity

/-- `reciprocalTerm A` is the indicator of `A` applied to `n ↦ n⁻¹`. -/
theorem reciprocalTerm_eq_indicator (A : Set ℕ) :
    reciprocalTerm A = A.indicator (fun n : ℕ => (n : ℝ)⁻¹) := by
  funext n
  by_cases h : n ∈ A <;> simp [reciprocalTerm, h]

/-- The hypothesis is exactly "the partial sums of the reciprocal series of `A` tend to `+∞`". -/
theorem hyp_iff_partial_sums_tendsto (A : Set ℕ) :
    ¬ Summable (reciprocalTerm A) ↔
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, reciprocalTerm A n)
        Filter.atTop Filter.atTop :=
  not_summable_iff_tendsto_nat_atTop_of_nonneg (reciprocalTerm_nonneg A)

/-- The hypothesis is exactly non-summability of `a ↦ 1/a` over the subtype `A`. -/
theorem hyp_iff_subtype (A : Set ℕ) :
    ¬ Summable (reciprocalTerm A) ↔ ¬ Summable (fun a : A => (1 : ℝ) / (a : ℕ)) := by
  rw [reciprocalTerm_eq_indicator, ← summable_subtype_iff_indicator]
  simp only [one_div]
  rfl

/-- Deleting `0` from `A` does not change the hypothesis (real `0⁻¹ = 0`). -/
theorem reciprocalTerm_diff_zero (A : Set ℕ) :
    reciprocalTerm (A \ {0}) = reciprocalTerm A := by
  funext n
  by_cases h : n ∈ A <;> by_cases h0 : n = 0 <;> simp [reciprocalTerm, h, h0]

/-- A finite set never satisfies the hypothesis (sanity: it is not trivially true). -/
theorem finite_not_hyp (A : Set ℕ) (hA : A.Finite) : Summable (reciprocalTerm A) := by
  apply summable_of_ne_finset_zero (s := hA.toFinset)
  intro n hn
  have : n ∉ A := by simpa using hn
  simp [reciprocalTerm, this]

/-! ## Non-vacuity of the hypothesis -/

theorem univ_hyp : ¬ Summable (reciprocalTerm Set.univ) := by
  have : reciprocalTerm Set.univ = fun n : ℕ => (n : ℝ)⁻¹ := by
    funext n; simp [reciprocalTerm]
  rw [this]
  exact Real.not_summable_natCast_inv

theorem primes_hyp : ¬ Summable (reciprocalTerm {p | p.Prime}) := by
  rw [reciprocalTerm_eq_indicator]
  simpa only [one_div] using not_summable_one_div_on_primes

/-! ## The conclusion -/

/-- A constant (`d = 0`) progression does not count: a singleton has no 2-term AP. -/
theorem singleton_not_HasAP2 (m : ℕ) : ¬ HasAP {m} 2 := by
  rintro ⟨a, d, hd, h⟩
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  simp only [Set.mem_singleton_iff] at h0 h1
  omega

/-- A witness of `HasAP A k` gives `k` distinct elements of `A`. -/
theorem HasAP.exists_finset {A : Set ℕ} {k : ℕ} (h : HasAP A k) :
    ∃ s : Finset ℕ, s.card = k ∧ (↑s : Set ℕ) ⊆ A := by
  obtain ⟨a, d, hd, h⟩ := h
  refine ⟨(Finset.range k).image (fun i => a + i * d), ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
  · intro x hx
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i hi

/-! ## Equivalence with the textbook formulation over positive integers -/

/-- Erdős's conjecture as usually stated: `A` a set of positive integers with
`∑_{a ∈ A} 1/a = ∞` contains a nonconstant `k`-term AP for every `k`. -/
def ErdosPositive : Prop :=
  ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → ¬ Summable (fun a : A => (1 : ℝ) / (a : ℕ)) →
    ∀ k : ℕ, ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ ∀ i < k, a + i * d ∈ A

theorem RPT_iff_ErdosPositive : ReciprocalProgressionTheorem ↔ ErdosPositive := by
  constructor
  · intro h A hpos hdiv k
    obtain ⟨a, d, hd, hA⟩ := h A ((hyp_iff_subtype A).mpr hdiv) k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact ⟨1, 1, one_pos, one_pos, fun i hi => absurd hi (by omega)⟩
    · have ha : a ∈ A := by simpa using hA 0 hk
      exact ⟨a, d, hpos a ha, hd, hA⟩
  · intro h A hdiv k
    have hdiv' : ¬ Summable (reciprocalTerm (A \ {0})) := by
      rwa [reciprocalTerm_diff_zero]
    have hpos : ∀ a ∈ A \ {0}, 0 < a := by
      intro a ha
      have : a ≠ 0 := ha.2
      omega
    obtain ⟨a, d, _, hd, hA⟩ := h (A \ {0}) hpos ((hyp_iff_subtype _).mp hdiv') k
    exact ⟨a, d, hd, fun i hi => (hA i hi).1⟩

/-- The challenge statement implies that the primes contain arbitrarily long
nonconstant APs (Green–Tao). -/
theorem primes_HasAP_of_RPT (h : ReciprocalProgressionTheorem) (k : ℕ) :
    HasAP {p | p.Prime} k :=
  h _ primes_hyp k

/-- Contrast: the trap the challenge avoids. With an `ENNReal`-valued inverse,
`0 ∈ A` alone would make the reciprocal sum `⊤`. -/
theorem ennreal_trap : ∑' a : ({0} : Set ℕ), ((a : ℕ) : ENNReal)⁻¹ = ⊤ := by
  rw [tsum_singleton (0 : ℕ) (fun n : ℕ => ((n : ℕ) : ENNReal)⁻¹)]
  simp

/-- ... whereas in the challenge's real-valued encoding `{0}` is summable. -/
theorem zero_singleton_summable : Summable (reciprocalTerm {0}) :=
  finite_not_hyp _ (Set.finite_singleton 0)

end ErdosProbe

#print axioms ErdosProbe.hyp_iff_partial_sums_tendsto
#print axioms ErdosProbe.hyp_iff_subtype
#print axioms ErdosProbe.finite_not_hyp
#print axioms ErdosProbe.univ_hyp
#print axioms ErdosProbe.primes_hyp
#print axioms ErdosProbe.singleton_not_HasAP2
#print axioms ErdosProbe.HasAP.exists_finset
#print axioms ErdosProbe.RPT_iff_ErdosPositive
#print axioms ErdosProbe.primes_HasAP_of_RPT
#print axioms ErdosProbe.ennreal_trap
#print axioms ErdosProbe.zero_singleton_summable
