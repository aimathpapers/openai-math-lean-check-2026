/-
Written by the checking session (not part of the repository under test).
Axiom pins for the four solution theorems of the challenges MatrixExponent and MatrixFields.
-/
import OAI.LinearAlgebra.SpectralBooks.ExactExponent
import OAI.LinearAlgebra.MatrixFields.Main

/--
info: 'OAI.LinearAlgebra.SpectralBooks.square_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms OAI.LinearAlgebra.SpectralBooks.square_exponent

/--
info: 'OAI.LinearAlgebra.SpectralBooks.dual_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms OAI.LinearAlgebra.SpectralBooks.dual_exponent

/--
info: 'OAI.LinearAlgebra.SpectralBooks.rectangular_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms OAI.LinearAlgebra.SpectralBooks.rectangular_exponent

/--
info: 'OAI.MatrixAllFields.MatrixMultiplication.AllFieldMain.omega_lt_source_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms OAI.MatrixAllFields.MatrixMultiplication.AllFieldMain.omega_lt_source_constant
