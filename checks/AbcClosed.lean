/-
Written by the checking session (not part of the repository under test).
Proves the propositions fixed in `Check/AbcStatementOnly.lean` (elaborated with only Mathlib in
scope) from the theorems of the library under test.
-/
import Check.AbcStatementOnly
import OAI.NumberTheory.ABC.Main

namespace G9Check

theorem abc_closed : G9Stmt.Abc := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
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

theorem abc_finite_closed : G9Stmt.AbcFinite := by
  intro ε hε
  have hfin := OAI.NumberTheory.ABC.abc ε hε
  refine (hfin.image (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1))).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hb, hab, hlt⟩
  refine ⟨(a, b, a + b), ⟨ha, hb, by omega, ?_, rfl, hlt⟩, rfl⟩
  have hac : Nat.Coprime a (a + b) := by simpa using hab
  have hbc : Nat.Coprime b (a + b) := by simpa using hab.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | assumption | exact Nat.Coprime.symm ‹_›

end G9Check

#print axioms G9Check.abc_closed
#print axioms G9Check.abc_finite_closed
