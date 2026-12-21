import ComparatorChallenges.EffectiveVojta

/-!
# EV review: small geometric sanity checks on shared vocabulary

* `IsLine` is satisfied by the structure sheaf of any scheme;
* `topologicalKrullDim` (used in `prescribed_correct`) is 0 for Spec ℚ and 1 for Spec ℚ[X];
* `idealAt` of the unit ideal sheaf is `⊤` and of the zero ideal sheaf is `⊥` at every point.
-/

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open AlgebraicGeometry CategoryTheory

namespace EVReview

theorem isLine_unit (X : Scheme.{0}) :
    OAI.NumberTheory.Vojta.IsLine (SheafOfModules.unit X.ringCatSheaf) :=
  fun _ => ⟨⊤, trivial, ⟨Iso.refl _⟩⟩

theorem dim_spec_rat : topologicalKrullDim (Spec (.of ℚ)) = 0 := by
  show topologicalKrullDim (PrimeSpectrum ℚ) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

theorem dim_spec_poly : topologicalKrullDim (Spec (.of (Polynomial ℚ))) = 1 := by
  show topologicalKrullDim (PrimeSpectrum (Polynomial ℚ)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  rfl

theorem idealAt_top (X : Scheme.{0}) (x : X) :
    OAI.NumberTheory.Vojta.idealAt (⊤ : X.IdealSheafData) x = ⊤ := by
  obtain ⟨U, hU, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  obtain ⟨V, hV, rfl⟩ := hU
  let W : X.affineOpens := ⟨V, hV⟩
  apply eq_top_iff.mpr
  have h : (Ideal.map (X.presheaf.germ W.1 x hxU).hom
      ((⊤ : X.IdealSheafData).ideal W)) = ⊤ := by
    rw [Scheme.IdealSheafData.ideal_top]
    exact Ideal.map_top _
  rw [← h]
  unfold OAI.NumberTheory.Vojta.idealAt
  exact le_iSup₂_of_le (f := fun (V : X.affineOpens) (hx : x ∈ V.1) =>
    ((⊤ : X.IdealSheafData).ideal V).map (X.presheaf.germ V x hx).hom) W hxU le_rfl

theorem idealAt_bot (X : Scheme.{0}) (x : X) :
    OAI.NumberTheory.Vojta.idealAt (⊥ : X.IdealSheafData) x = ⊥ := by
  unfold OAI.NumberTheory.Vojta.idealAt
  apply eq_bot_iff.mpr
  refine iSup₂_le fun V hx => ?_
  simp

end EVReview

#print axioms EVReview.isLine_unit
#print axioms EVReview.dim_spec_rat
#print axioms EVReview.dim_spec_poly
#print axioms EVReview.idealAt_top
#print axioms EVReview.idealAt_bot
