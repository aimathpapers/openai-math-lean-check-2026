/-
Written by the checking session (not part of the repository under test).
This file imports ONLY Mathlib.  `Check/SchanuelClosed.lean` proves the proposition below.
-/
import Mathlib

namespace G9Stmt

/-- Schanuel's conjecture: if complex numbers `z 0, ..., z (n-1)` are linearly independent over
`ℚ`, then the field `ℚ(z 0, ..., z (n-1), exp (z 0), ..., exp (z (n-1)))` has transcendence
degree at least `n` over `ℚ`. -/
def Schanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

end G9Stmt

#print G9Stmt.Schanuel
