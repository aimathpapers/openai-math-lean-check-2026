import ComparatorChallenges.TorsionFreeZeroDivisors

/-! Statement-fidelity probes for `OAI.TorsionFreeZeroDivisors.main`. No `sorry`. -/

namespace R3Probe.TorsionFreeZeroDivisors

open OAI.TorsionFreeZeroDivisors

/-- (P1) `ℤ` is torsion-free in the challenge's sense. -/
theorem torsionFree_int : TorsionFree (Multiplicative ℤ) := by
  intro g n hn h
  have h' : n • Multiplicative.toAdd g = 0 := by
    have := congrArg Multiplicative.toAdd h
    simpa [toAdd_pow] using this
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have : Multiplicative.toAdd g = 0 := by
    rw [nsmul_eq_mul] at h'
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hn'
    · exact h0
  simpa using congrArg Multiplicative.ofAdd this

/-- (P2) `C₂ = ℤ/2` is not torsion-free. -/
theorem not_torsionFree_C2 : ¬ TorsionFree (Multiplicative (ZMod 2)) := by
  intro h
  have := h (Multiplicative.ofAdd 1) 2 (by norm_num) (by decide)
  exact absurd this (by decide)

/-- (P3) With torsion, `𝔽₂[G]` does have zero divisors: in `𝔽₂[C₂]`, `(1 + g)^2 = 0` with
`1 + g ≠ 0`. So the zero-divisor clause of `MainTheorem` is satisfiable and it is the
`TorsionFree` conjunct that makes the statement a Kaplansky counterexample. -/
theorem zero_divisor_C2 :
    ∃ α β : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)), α ≠ 0 ∧ β ≠ 0 ∧ α * β = 0 := by
  set g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1 with hgdef
  have hg : g * g = 1 := by decide
  have hg1 : g ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  set α : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) :=
    1 + MonoidAlgebra.single g 1 with hα
  have hne : α ≠ 0 := by
    intro h
    have := congrArg (fun x => x.coeff 1) h
    simp [hα, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_one_one,
      Finsupp.single_apply, hg1.symm] at this
  have hs : MonoidAlgebra.single g (1 : ZMod 2) * MonoidAlgebra.single g 1 = 1 := by
    rw [MonoidAlgebra.single_mul_single, hg, mul_one, MonoidAlgebra.one_def]
  refine ⟨α, α, hne, hne, ?_⟩
  calc α * α = (1 + 1) + (MonoidAlgebra.single g (1 : ZMod 2) + MonoidAlgebra.single g 1) := by
        simp only [hα, add_mul, mul_add, one_mul, mul_one, hs]; abel
    _ = 0 := by
        rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add, h11,
          MonoidAlgebra.single_zero, MonoidAlgebra.single_zero, add_zero]

end R3Probe.TorsionFreeZeroDivisors
