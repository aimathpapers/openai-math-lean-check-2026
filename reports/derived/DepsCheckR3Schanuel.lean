/-
Written by the checking session (not part of the repository under test).
Round-3 dependency check (2026-12-14): each conditional theorem should draw only on Mathlib, its own
Check.Derived file(s) and, where stated in the report, general OAI lemmas; the unconditional control on OAI.*.
-/
import Check.Derived.DepsTool
import Check.Derived.SchanuelTower

#g9_deps G9Derived.SchanuelTower.e_tower3_of_schanuel
#g9_deps G9Derived.SchanuelTower.tower_algebraicIndependent_of_schanuel
#g9_deps G9Derived.SchanuelTower.piTower_algebraicIndependent_of_schanuel
#g9_deps G9Derived.SchanuelTower.e_tower3
