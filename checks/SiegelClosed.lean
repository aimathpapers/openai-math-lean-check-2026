/-
Written by the checking session (not part of the repository under test).
Proves the proposition fixed in `Check/SiegelStatementOnly.lean` (elaborated with only Mathlib in
scope) from the theorem of the library under test.
-/
import Check.SiegelStatementOnly
import OAI.NumberTheory.SiegelZeros.Main

namespace G9Check

open DirichletCharacter

/-- A quadratic Dirichlet character takes real values (each value is `0`, `1` or `-1`). -/
theorem im_eq_zero_of_sq_eq_one {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ ^ 2 = 1)
    (a : ZMod q) : (χ a).im = 0 := by
  by_cases ha : IsUnit a
  · have h2 : χ a * χ a = 1 := by
      have := congrArg (fun ψ : DirichletCharacter ℂ q => ψ a) h
      simp only [MulChar.pow_apply' χ two_ne_zero, MulChar.one_apply ha] at this
      rw [← sq]; exact this
    rcases mul_self_eq_one_iff.mp h2 with h1 | h1 <;> simp [h1]
  · simp [MulChar.map_nonunit χ ha]

theorem siegel_closed : G9Stmt.NoSiegelZeros := by
  obtain ⟨c, hc, h⟩ := OAI.SiegelZeros.WeightedTorusJets.exists_absolute_real_zero_gap
  refine ⟨c, hc, fun q _ hq χ hprim hne hsq β hβ hz => ?_⟩
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have key := h q hq χ hprim hne (im_eq_zero_of_sq_eq_one hsq) β hβ.1 hβ.2 hz
  have : c / Real.log q ≤ 1 - β := (div_le_iff₀ hlog).mpr key
  linarith

/-- The second challenge theorem gives the same statement. -/
theorem siegel_closed' : G9Stmt.NoSiegelZeros := by
  obtain ⟨c, hc, h⟩ := OAI.SiegelZeros.WeightedTorusJets.dirichletRealZeroBound_proof
  refine ⟨c, hc, fun q _ hq χ hprim hne hsq β hβ hz => ?_⟩
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have key := h q hq χ hprim hne (im_eq_zero_of_sq_eq_one hsq) β ⟨hβ.1, hβ.2, hz⟩
  have : c / Real.log q ≤ 1 - β := (div_le_iff₀ hlog).mpr key
  linarith

end G9Check

/-- info: 'G9Check.siegel_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Check.siegel_closed

/-- info: 'G9Check.siegel_closed'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Check.siegel_closed'
