/-
Written by the checking session (not part of the repository under test).
Round-3 dependency check (2026-12-14): each conditional theorem should draw only on Mathlib, its own
Check.Derived file(s) and, where stated in the report, general OAI lemmas; the unconditional control on OAI.*.
-/
import Check.Derived.DepsTool
import Check.Derived.CooksonHills
import Check.Derived.SinSeries

#g9_deps G9Derived.CooksonHills.cooksonHills_of_flintHills
#g9_deps G9Derived.CooksonHills.cooksonHills_of_irrationalityExponent_two
#g9_deps G9Derived.SinSeries.lt_of_summable
#g9_deps G9Derived.SinSeries.summable_iff_of_irrationalityExponent_two
#g9_deps G9Derived.CooksonHills.cooksonHills
