import ComparatorChallenges.ComplexCancellation

/-! Statement-fidelity probes for `OAI.ComplexCancellation.main`. No `sorry`. -/

namespace R3Probe.ComplexCancellation

open OAI.ComplexCancellation

/-- (P1) `A` carries the quotient `ℂ`-algebra structure. -/
noncomputable example : Algebra ℂ A := inferInstance

/-- (P2) With the same instance path as in `MainStatement`, the polynomial ring
`ℂ[x₁..x₄]` itself satisfies the `A[t] ≃ₐ[ℂ] ℂ[x₁..x₅]` clause, the finite-type clause,
the domain clause and the Krull-dimension clause. So every clause except the last is
satisfied by `𝔸⁴`, and the content of `MainStatement` is exactly a non-trivial cancellation
failure: the last clause `¬ (A ≃ₐ[ℂ] ℂ[x₁..x₄])` is what excludes `𝔸⁴`. -/
example : Nonempty (Polynomial (MvPolynomial (Fin 4) ℂ) ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) :=
  ⟨(MvPolynomial.finSuccEquiv ℂ 4).symm⟩

example : Algebra.FiniteType ℂ (MvPolynomial (Fin 4) ℂ) := inferInstance

example : IsDomain (MvPolynomial (Fin 4) ℂ) := inferInstance

example : ringKrullDim (MvPolynomial (Fin 4) ℂ) = 4 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

/-- (P3) The full conjunction of `MainStatement` minus its last clause is satisfiable
(by `𝔸⁴`), and the last clause fails for `𝔸⁴`; i.e. `MainStatement` with `A := ℂ[x₁..x₄]`
would be false. -/
theorem A4_fails_last_clause :
    ¬ ¬ Nonempty (MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :=
  fun h => h ⟨AlgEquiv.refl⟩

end R3Probe.ComplexCancellation
