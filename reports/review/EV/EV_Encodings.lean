import ComparatorChallenges.EffectiveVojta

/-!
# EV review: codes, local normal-crossings predicate, degrees

* coefficient codes decode consistently (`aeval` of the decoded ℚ-polynomial = `Coeff.eval`);
* `Coeff.Represents` is satisfiable (K = ℚ, α = 1);
* sanity values of `RatCode.val`, `Poly.eval`, `EqPatch.Holds`, `Recipe.eval`;
* `Crossing` (the stalk-level normal-crossings predicate used in `Problem.nc`):
  satisfiable by `⊤` over a field and by `⊤` and the maximal ideal of a DVR (e.g. ℤ_[2]);
  NOT satisfiable by `⊥` over a field (so a boundary cannot contain a generic point);
* `jointDegree` on ℚ-valued families is 1, and on `![Complex.I]` it is 2.
-/

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodeRat decodeCoeff)
open Polynomial

namespace EVReview

/-- Decoded coefficient polynomial evaluated at α agrees with `Coeff.eval`. -/
theorem coeff_aeval_eq_eval {K : Type} [Field K] [CharZero K] (q : Coeff) (α : K) :
    aeval α q.val = q.eval α := by
  induction q with
  | nil => simp [Coeff.val, Coeff.eval, decodeCoeff]
  | cons r q ih =>
    simp only [Coeff.val, Coeff.eval, decodeCoeff, List.foldr_cons] at ih ⊢
    rw [map_add, map_mul, aeval_C, aeval_X, ih]
    simp [decodeRat]

theorem represents_rat_one : Coeff.Represents ([(-1, 1), (1, 1)] : Coeff) (1 : ℚ) := by
  refine ⟨?_, ?_⟩
  · rw [minpoly.eq_X_sub_C']
    simp [Coeff.val, decodeCoeff, decodeRat]
    try ring
  · rw [eq_top_iff]
    intro x _
    simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {(1 : ℚ)}) x

example : RatCode.val ((1 : ℤ), (2 : ℕ)) = 1 / 2 := by
  norm_num [RatCode.val, decodeRat]

example : RatCode.val ((5 : ℤ), (0 : ℕ)) = 0 := by
  simp [RatCode.val, decodeRat]

/-- x0^2 - x1 evaluated at (3, 9). -/
example : Poly.eval ([([0, 0], [(1, 1)]), ([1], [(-1, 1)])] : Poly) (0 : ℚ) [3, 9] = 0 := by
  norm_num [Poly.eval, Coeff.eval]

example : Poly.eval ([([0, 0], [(1, 1)]), ([1], [(-1, 1)])] : Poly) (0 : ℚ) [3, 8] = 1 := by
  norm_num [Poly.eval, Coeff.eval]

example : EqPatch.Holds ((2, [[([0, 0], [(1, 1)]), ([1], [(-1, 1)])]]) : EqPatch) (0 : ℚ) [3, 9] := by
  refine ⟨rfl, ?_⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  norm_num [Poly.eval, Coeff.eval]

/-- A recipe with one auxiliary variable y, equation x0*y - 1 = 0, output y:
it computes 1/x0 (a rational function) on fields. -/
def invRecipe : Recipe :=
  [(1, [[([0, 1], [(1, 1)]), ([], [(-1, 1)])]], [], [[([1], [(1, 1)])]])]

example : invRecipe.eval (0 : ℚ) [2] = {[1 / 2]} := by
  ext zs
  simp only [invRecipe, Recipe.eval, Clause.eval, List.mem_singleton, exists_eq_left,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ys, hlen, heq, -, rfl⟩
    match ys, hlen with
    | [y], _ =>
      have h := heq _ rfl
      norm_num [Poly.eval, Coeff.eval] at h ⊢
      linarith
  · rintro rfl
    refine ⟨[1 / 2], ?_⟩
    norm_num [Poly.eval, Coeff.eval]

section Crossing
open OAI.NumberTheory.Vojta

theorem crossing_top_field (R : Type) [Field R] : Crossing (⊤ : Ideal R) := by
  refine ⟨Empty, inferInstance, Empty.elim, fun a => a.elim, ?_, ?_, 0, Fin.elim0,
    fun a => a.elim0, ?_⟩
  · rw [IsLocalRing.maximalIdeal_eq_bot, Set.range_eq_empty, Ideal.span_empty]
  · rw [ringKrullDim_eq_zero_of_field]; simp
  · simp

theorem not_crossing_bot_field (R : Type) [Field R] : ¬ Crossing (⊥ : Ideal R) := by
  rintro ⟨ι, hι, z, -, -, hdim, n, i, -, hI⟩
  rw [ringKrullDim_eq_zero_of_field] at hdim
  have hc : Nat.card ι = 0 := by exact_mod_cast hdim.symm
  have he : IsEmpty ι := by
    rcases Nat.card_eq_zero.mp hc with h | h
    · exact h
    · exact absurd h (not_infinite_iff_finite.mpr hι)
  have hn : n = 0 := by
    by_contra hn
    exact he.elim (i ⟨0, Nat.pos_of_ne_zero hn⟩)
  subst hn
  simp at hI

theorem crossing_dvr (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    Crossing (IsLocalRing.maximalIdeal R) ∧ Crossing (⊤ : Ideal R) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hdim : ringKrullDim R = 1 :=
    IsPrincipalIdealRing.ringKrullDim_eq_one R (IsDiscreteValuationRing.not_isField R)
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span (Set.range (fun _ : Unit => ϖ)) := by
    rw [hϖ.maximalIdeal_eq]; simp
  have hcard : ringKrullDim R = ((Nat.card Unit : ℕ) : WithBot ℕ∞) := by
    rw [hdim]; simp
  refine ⟨⟨Unit, inferInstance, fun _ => ϖ, Function.injective_of_subsingleton _, hmax, hcard,
      1, fun _ => (), Function.injective_of_subsingleton _, ?_⟩,
    ⟨Unit, inferInstance, fun _ => ϖ, Function.injective_of_subsingleton _, hmax, hcard,
      0, Fin.elim0, Function.injective_of_subsingleton _, ?_⟩⟩
  · rw [hϖ.maximalIdeal_eq]; simp
  · simp

example : Crossing (IsLocalRing.maximalIdeal ℤ_[2]) := (crossing_dvr ℤ_[2]).1

end Crossing

section Degree
open OAI.NumberTheory.Transcendence.Arith

theorem jointDegree_rat {ι : Type} (x : ι → ℚ) : jointDegree x = 1 := by
  unfold jointDegree
  rw [IntermediateField.finrank_eq_one_iff, eq_bot_iff]
  intro y _
  exact IntermediateField.mem_bot.mpr ⟨y, rfl⟩

theorem jointDegree_I : jointDegree (![Complex.I] : Fin 1 → ℂ) = 2 := by
  unfold jointDegree
  have hr : Set.range (![Complex.I] : Fin 1 → ℂ) = {Complex.I} := by simp
  have hmon : (X ^ 2 + 1 : ℚ[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : ℚ) two_ne_zero
  have hroot : aeval Complex.I (X ^ 2 + 1 : ℚ[X]) = 0 := by simp
  have hp : (X ^ 2 + 1 : ℚ[X]) = minpoly ℚ Complex.I := by
    apply minpoly.eq_of_irreducible_of_monic _ hroot hmon
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      simp [this]
    · intro x hx
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
      nlinarith [sq_nonneg x]
  have hint : IsIntegral ℚ Complex.I := ⟨X ^ 2 + 1, hmon, by simpa [aeval_def] using hroot⟩
  rw [hr, IntermediateField.adjoin.finrank hint, ← hp]
  compute_degree!

end Degree

end EVReview

#print axioms EVReview.coeff_aeval_eq_eval
#print axioms EVReview.represents_rat_one
#print axioms EVReview.crossing_top_field
#print axioms EVReview.not_crossing_bot_field
#print axioms EVReview.crossing_dvr
#print axioms EVReview.jointDegree_rat
#print axioms EVReview.jointDegree_I
