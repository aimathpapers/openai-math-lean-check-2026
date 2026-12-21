/-
Written by the checking session (not part of the repository under test).
Round-3 dependency check (2026-12-14): each conditional theorem should draw only on Mathlib, its own
Check.Derived file(s) and, where stated in the report, general OAI lemmas; the unconditional control on OAI.*.
-/
import Check.Derived.DepsTool
import Check.Derived.CubefullPairs
import Check.Derived.ExplicitBounds

#g9_deps G9Derived.CubefullPairs.cubefull_pairs_finite_of_abc
#g9_deps G9Derived.ExplicitBounds.brocard_bound_of_explicit
#g9_deps G9Derived.ExplicitBounds.powerful_bound_of_explicit
#g9_deps G9Derived.ExplicitBounds.erdosWoods_bound_of_explicit
#g9_deps G9Derived.ExplicitBounds.fermatCatalan_bound_of_explicit
#g9_deps G9Derived.ExplicitBounds.pillai_bound_of_explicit
#g9_deps G9Derived.ExplicitBounds.weakHall_of_explicit
#g9_deps G9Derived.CubefullPairs.cubefull_pairs_finite
#g9_deps G9Derived.ExplicitBounds.brocard_explicit
