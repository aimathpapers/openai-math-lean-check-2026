import ComparatorChallenges.KaplanskyDirectFiniteness

/-! Statement-fidelity probes for `OAI.KaplanskyCounterexample.main_theorem`. No `sorry`. -/

namespace R3Probe.KaplanskyDirectFiniteness

open OAI.KaplanskyCounterexample

/-- (P1) For a finite field `K` and a finite group `G`, `K[G]` (Mathlib `MonoidAlgebra`) is
directly finite. Hence any witness of `MainClaim` must use an infinite group: no finite
(e.g. trivial) group can satisfy the existential. -/
theorem directlyFinite_of_finite (K : Type) [Field K] [Finite K] (G : Type) [Group G] [Finite G]
    (a b : MonoidAlgebra K G) (h : a * b = 1) : b * a = 1 := by
  haveI : Finite (G →₀ K) := Finite.of_equiv (G → K) Finsupp.equivFunOnFinite.symm
  haveI : Finite (MonoidAlgebra K G) := Finite.of_equiv (G →₀ K) MonoidAlgebra.coeffEquiv.symm
  exact mul_eq_one_symm h

/-- (P2) The field side of `MainClaim` is satisfiable by `𝔽₂` (so the constraints on `K`
are consistent and pin `K` to a finite field of characteristic 2). -/
example : ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2), True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, trivial⟩

/-- (P3) `MonoidAlgebra K G` is Mathlib's group algebra: `of g * of h = of (g * h)`. -/
example (K : Type) [Field K] (G : Type) [Group G] (g h : G) :
    MonoidAlgebra.of K G g * MonoidAlgebra.of K G h = MonoidAlgebra.of K G (g * h) :=
  (map_mul (MonoidAlgebra.of K G) g h).symm

end R3Probe.KaplanskyDirectFiniteness
