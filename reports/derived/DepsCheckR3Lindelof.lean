/-
Written by the checking session (not part of the repository under test).
Round-3 dependency check (2026-12-14): each conditional theorem should draw only on Mathlib, its own
Check.Derived file(s) and, where stated in the report, general OAI lemmas; the unconditional control on OAI.*.
-/
import Check.Derived.DepsTool
import Check.Derived.Lindelof

#g9_deps G9Derived.Lindelof.lindelof_of_RH
#g9_deps G9Derived.Lindelof.lindelof_uniform_of_RH
#g9_deps G9Derived.Lindelof.lindelof
