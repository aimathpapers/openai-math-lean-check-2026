/-
Written by the checking session (not part of the repository under test).
Dependency check of the derived theorems (Schanuel consequences). Expected: each conditional theorem draws only on
Mathlib (and its own `Check.Derived` file); the unconditional control additionally on `OAI.*`.
OpenAI's abc and Schanuel libraries cannot be imported together (both declare
`OAI.NumberTheory.Transcendence.Hermite.jets`, in two different modules), hence two files.
-/
import Check.Derived.DepsTool
import Check.Derived.SchanuelConstants

#g9_deps G9Derived.SchanuelConstants.eight_of_schanuel
#g9_deps G9Derived.SchanuelConstants.five_of_schanuel
#g9_deps G9Derived.SchanuelConstants.pi_log2_two_pow_pi_of_schanuel
#g9_deps G9Derived.SchanuelConstants.eight
