/-
Written by the checking session (not part of the repository under test).

What OpenAI's `square_exponent : formalOmega F 1 1 1 = 9/4` says, unpacked.

`formalOmega` is an `sInf` over reals. In Mathlib `sInf ∅ = 0` and `sInf S = 0` when `S` is not
bounded below, so a value of `9/4` already rules out both degenerate cases. The theorems below make
the content explicit:

* `upper`: for every `τ > 9/4`, every field `F` and every `ε > 0` there is `C` such that `N × N`
  matrix multiplication has a formally correct straight-line program with at most `C · N^(τ+ε)`
  gates (`+`, `-`, `*`; inputs and constants free).
* `lower`: for every `τ < 9/4` there is `ε > 0` such that for every `C > 0` some `N ≥ 1` has NO
  formally correct program with at most `C · N^(τ+ε)` gates. This is a superlinear lower bound
  for general arithmetic circuits (input size `2N²`), far beyond anything published (RECALLED).
* `naive_one`: the model is not vacuous: `1 × 1` multiplication by one `mul` gate is formally
  correct.
-/
import OAI.LinearAlgebra.SpectralBooks.ExactExponent

namespace G9Mx

open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication.Arithmetic

/-- Admissible exponents are upward closed (`N ≥ 1`). -/
lemma admissible_mono {F : Type*} [Field F] {w12 w23 w31 τ τ' : ℝ} (h : τ ≤ τ')
    (hτ : FormalAdmissibleExponent F w12 w23 w31 τ) :
    FormalAdmissibleExponent F w12 w23 w31 τ' := by
  intro ε hε
  obtain ⟨C, hC, hN⟩ := hτ ε hε
  refine ⟨C, hC, fun N hN1 => ?_⟩
  obtain ⟨P, hP, hcost⟩ := hN N hN1
  refine ⟨P, hP, hcost.trans ?_⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hC.le

theorem upper (F : Type*) [Field F] {τ : ℝ} (hτ : 9 / 4 < τ) :
    FormalAdmissibleExponent F 1 1 1 τ := by
  have hω := square_exponent F
  unfold formalOmega at hω
  have hne : {τ : ℝ | FormalAdmissibleExponent F 1 1 1 τ}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Real.sInf_empty] at hω
    norm_num at hω
  obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hne (hω ▸ hτ)
  exact admissible_mono hlt.le hs

theorem not_admissible (F : Type*) [Field F] {τ : ℝ} (hτ : τ < 9 / 4) :
    ¬ FormalAdmissibleExponent F 1 1 1 τ := by
  intro h
  have hω := square_exponent F
  unfold formalOmega at hω
  by_cases hb : BddBelow {τ : ℝ | FormalAdmissibleExponent F 1 1 1 τ}
  · have := csInf_le hb h
    linarith
  · rw [Real.sInf_of_not_bddBelow hb] at hω
    norm_num at hω

lemma wireDimension_one (N : ℕ) : wireDimension N 1 = N := by
  simp [wireDimension]

/-- The lower bound, with the `sInf` removed and the formats written as `N × N × N`. -/
theorem lower (F : Type*) [Field F] {τ : ℝ} (hτ : τ < 9 / 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, 0 < C → ∃ N : ℕ, 1 ≤ N ∧
      ∀ P : MatrixAlgorithm F N N N, FormalCorrect P → C * (N : ℝ) ^ (τ + ε) < P.cost := by
  have h := not_admissible F hτ
  unfold FormalAdmissibleExponent at h
  push Not at h
  obtain ⟨ε, hε, hC⟩ := h
  refine ⟨ε, hε, fun C hCpos => ?_⟩
  obtain ⟨N, hN, hP⟩ := hC C hCpos
  refine ⟨N, hN, fun P hPc => ?_⟩
  rw [wireDimension_one] at hP
  exact hP P hPc

/-- Non-vacuity of the model: `1 × 1` multiplication with a single `mul` gate. -/
def naiveOne (F : Type*) [Field F] : MatrixAlgorithm F 1 1 1 where
  registers := 3
  program :=
    .step (.step (.step .nil (.input (Sum.inl (0, 0)))) (.input (Sum.inr (0, 0)))) (.mul 0 1)
  output := fun _ _ => 0

theorem naive_one (F : Type*) [Field F] :
    FormalCorrect (naiveOne F) ∧ (naiveOne F).cost = 1 := by
  refine ⟨fun i k => ?_, rfl⟩
  fin_cases i; fin_cases k
  simp [naiveOne, registerPolynomial, gatePolynomial]
  exact mul_comm _ _

end G9Mx

/--
info: 'G9Mx.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms G9Mx.lower

/--
info: 'G9Mx.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms G9Mx.upper
