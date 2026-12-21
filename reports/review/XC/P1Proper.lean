import ComparatorChallenges.TruncatedVojta

/-!
# XC: `ℙ¹_ℚ = Proj ℚ[X₀,X₁]` as an object of Theorem A, with `[IsProper π]` discharged

This is the only hypothesis of `truncated_height_inequality` that Mathlib discharges
essentially for free on the genuine example (`IsProper (Proj.toSpecZero 𝒜)` is a Mathlib
instance). `Smooth π`, `IsIntegral X`, `HasNormalCrossings D`, `IsLine A`, `Big π A` are not
done here (see REPORT.md for estimates).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace XC

open OAI.NumberTheory.Vojta

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `ℚ[X₀, X₁]`. -/
abbrev Q2 := MvPolynomial (Fin 2) ℚ

/-- Its grading by total degree. -/
abbrev gr : ℕ → Submodule ℚ Q2 := MvPolynomial.homogeneousSubmodule (Fin 2) ℚ

/-- `ℙ¹_ℚ`. -/
abbrev P1 : Scheme.{0} := Proj gr

lemma algebraMap_gr_zero_bijective : Function.Bijective (algebraMap ℚ (gr 0)) := by
  refine ⟨fun q₁ q₂ h => ?_, ?_⟩
  · have h' := congrArg (fun z : gr 0 => (z : Q2)) h
    simp only [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq] at h'
    exact MvPolynomial.C_injective _ _ h'
  · rintro ⟨p, hp⟩
    have hp' : p ∈ (1 : Submodule ℚ Q2) := by
      rwa [show gr 0 = 1 from MvPolynomial.homogeneousSubmodule_zero (Fin 2)] at hp
    rw [Submodule.mem_one] at hp'
    obtain ⟨q, rfl⟩ := hp'
    exact ⟨q, Subtype.ext (by simp)⟩

/-- The structure morphism `ℙ¹_ℚ ⟶ Spec ℚ`. -/
def πP1 : P1 ⟶ sp ℚ :=
  Proj.toSpecZero gr ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (gr 0)))

instance : IsScalarTower ℚ (gr 0) Q2 :=
  IsScalarTower.of_algebraMap_eq (R := ℚ) (S := gr 0) (A := Q2) (fun _ => rfl)

instance : Algebra.FiniteType (gr 0) Q2 :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℚ (gr 0) Q2

instance : IsIso (CommRingCat.ofHom (algebraMap ℚ (gr 0))) := by
  have : CommRingCat.ofHom (algebraMap ℚ (gr 0)) =
      (RingEquiv.ofBijective _ algebraMap_gr_zero_bijective).toCommRingCatIso.hom := rfl
  rw [this]
  infer_instance

instance isProper_πP1 : IsProper πP1 := by
  unfold πP1
  infer_instance

end XC

#print axioms XC.isProper_πP1
