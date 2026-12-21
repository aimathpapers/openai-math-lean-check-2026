/-
Written by the checking session (not part of the repository under test).
The abc inequality with no auxiliary definitions: only Mathlib's `Nat.primeFactors`, `Finset.prod`,
`Nat.Coprime` and real powers appear in the statement.
-/
import Check.AbcIndependent

namespace G9Check

/-- A version with no auxiliary definitions at all: plain products over prime factors. -/
theorem abc_plain (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ,
    ∀ (a b c : ℕ), 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) := by
  obtain ⟨K, hK⟩ := abc_lt_constant_mul ε hε
  refine ⟨K, fun a b c ha hb hab hc => ?_⟩
  have hcpos : 0 < c := by omega
  have hac : Nat.Coprime a c := by rw [← hc]; simpa using hab
  have hbc : Nat.Coprime b c := by rw [← hc]; simpa using hab.symm
  have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | assumption | exact Nat.Coprime.symm ‹_›
  exact hK a b c ha hb hcpos hpair hc

end G9Check

#print axioms G9Check.abc_plain
