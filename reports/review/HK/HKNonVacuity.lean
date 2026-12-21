import ComparatorChallenges.HeckeSevenEighths

/-! Non-vacuity of `OAI.SevenEighths.HeckeFamily.Character`, against the compiled challenge. -/

namespace OAI.SevenEighths.HeckeFamily

noncomputable section

/-- Modulus `⊤` (the unit ideal): `O ⧸ ⊤` is the zero ring, residue `1`, period `1`.
This is the Dedekind zeta function of `ℚ(ζ₃)`. -/
def trivialCharacter : Character where
  modulus := ⊤
  modulus_ne_bot := top_ne_bot
  residue := 1
  unit_trivial u := MulChar.one_apply ((u.isUnit).map _)
  period := 1
  period_pos := one_pos
  period_mem := Submodule.mem_top

/-- Modulus `(2)`, principal residue character, period `2`. -/
def principalMod2 : Character where
  modulus := Ideal.span {(2 : O)}
  modulus_ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact two_ne_zero
  residue := 1
  unit_trivial u := MulChar.one_apply ((u.isUnit).map _)
  period := 2
  period_pos := two_pos
  period_mem := by
    rw [Nat.cast_ofNat]
    exact Ideal.mem_span_singleton_self _

/-- The challenge's coercions are the expected ones (checked by `rfl`). -/
example (χ : Character) (a : Fin χ.period × Fin χ.period) :
    coefficients χ a = elementCoeff χ (coordinateElement ((a.1 : ℕ) : ℤ) ((a.2 : ℕ) : ℤ)) := rfl

example (a b L : ℝ) (e : Fin 2) :
    EisensteinTheta.xShift a b L e = (2 * a - b - L * ((e : ℕ) : ℝ)) / (2 * L) := rfl

example : (trivialCharacter.residue) = 1 := rfl

end

end OAI.SevenEighths.HeckeFamily
