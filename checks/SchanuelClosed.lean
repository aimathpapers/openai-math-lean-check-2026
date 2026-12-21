/-
Written by the checking session (not part of the repository under test).
-/
import Check.SchanuelStatementOnly
import OAI.NumberTheory.Transcendence.Schanuel

namespace G9Check

theorem schanuel_closed : G9Stmt.Schanuel := fun n z hz =>
  OAI.NumberTheory.Transcendence.schanuel n z hz

end G9Check

#print axioms G9Check.schanuel_closed
