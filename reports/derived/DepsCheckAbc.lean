/-
Written by the checking session (not part of the repository under test).
Dependency check of the derived theorems (abc consequences). Expected: each conditional theorem draws only on
Mathlib (and its own `Check.Derived` file); the unconditional control additionally on `OAI.*`.
OpenAI's abc and Schanuel libraries cannot be imported together (both declare
`OAI.NumberTheory.Transcendence.Hermite.jets`, in two different modules), hence two files.
-/
import Check.Derived.DepsTool
import Check.Derived.Brocard
import Check.Derived.PowerfulTriples
import Check.Derived.FermatCatalan
import Check.Derived.Pillai
import Check.Derived.NonWieferich
import Check.Derived.ErdosWoods
import Check.Derived.NagellLjunggren
import Check.Derived.WeakHall

#g9_deps G9Derived.Brocard.brocard_finite_of_abc
#g9_deps G9Derived.PowerfulTriples.powerful_triples_finite_of_abc
#g9_deps G9Derived.FermatCatalan.fermatCatalan_finite_of_abc
#g9_deps G9Derived.PillaiEq.pillai_finite_of_abc
#g9_deps G9Derived.PillaiEq.perfPow_gaps_finite_of_abc
#g9_deps G9Derived.NonWieferichPrimes.nonWieferich_infinite_of_abc
#g9_deps G9Derived.ErdosWoodsThree.erdosWoods_three_finite_of_abc
#g9_deps G9Derived.NagellLjunggrenEq.nagellLjunggren_finite_of_abc
#g9_deps G9Derived.HallWeak.weakHall_of_abc
#g9_deps G9Derived.Brocard.brocard_finite
