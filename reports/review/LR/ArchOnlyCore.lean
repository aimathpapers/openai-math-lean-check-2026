import OAI.NumberTheory.ABC.HeightPrice.Close

open OAI.NumberTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis

-- On fields K ⊂ ℂ containing i, ArchOnly plus the TP upper bound already give
-- the per-test product formula used by abc (finite places come from
-- archOnly_height, the samples from thermalize).
example
    (h : ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
      ∃ H : ColdPrice K, Price.Height.ArchOnly H ∧ H.tpUpper) :
    ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
      ∃ H : ColdPrice K, Price.Height.ArchOnly H ∧ H.ProductFormulaAt (RingHom.id K) := by
  intro K _ hI
  obtain ⟨H, ha, htp⟩ := h K hI
  exact ⟨H, ha, Envelope.thermalize H (Price.Height.archOnly_height ha) htp⟩

#check @Price.Height.exists_of_heightObstruction
#check @Price.Height.heightObstruction
#print axioms Price.Height.heightObstruction
#print axioms Envelope.thermalize
#print axioms Price.Height.archOnly_height
