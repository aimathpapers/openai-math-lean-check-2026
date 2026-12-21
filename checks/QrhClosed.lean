/-
Written by the checking session (not part of the repository under test).
Proves the propositions fixed in `Check/QrhStatementOnly.lean` (elaborated with only Mathlib in
scope) from the theorems of the library under test.
-/
import Check.QrhStatementOnly
import OAI.NumberTheory.DirichletL.Nonvanishing

namespace G9Check

theorem zeta_closed : G9Stmt.ZetaZerosLeSevenEighths := by
  intro ρ hρ
  by_contra h
  exact OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re (lt_of_not_ge h) hρ

theorem dirichlet_closed : G9Stmt.DirichletZerosLeSevenEighths := by
  intro q _ χ ρ hρ hpole
  by_contra h
  exact OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re χ (lt_of_not_ge h) hpole hρ

end G9Check

/-- info: 'G9Check.zeta_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Check.zeta_closed

/-- info: 'G9Check.dirichlet_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Check.dirichlet_closed
