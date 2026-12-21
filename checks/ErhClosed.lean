/-
Written by the checking session (not part of the repository under test).
Proves the propositions fixed in `Check/ErhStatementOnly.lean` from the library under test.
-/
import Check.ErhStatementOnly
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import OAI.NumberTheory.ABC.Effective.Main

namespace G9Check

theorem mathlib_rh_closed : G9Stmt.MathlibRH :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

theorem rh_closed : G9Stmt.RH := by
  intro s hs h0 h1
  refine mathlib_rh_closed s hs ?_ ?_
  · rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [hre] at h0
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rintro rfl
    simp at h1

theorem dedekind_closed : G9Stmt.DedekindCriticalLine := fun K _ _ =>
  OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine K

theorem archive_erh_of_nonvanishing (hnv : G9Stmt.DedekindNonvanishing) : G9Stmt.ArchiveErh := by
  intro F _ _
  obtain ⟨g, hg, hg1, hser, hline⟩ := dedekind_closed F
  refine ⟨g, hg, hser, fun s h0 hs => ?_⟩
  by_cases h1 : s.re < 1
  · exact hline s h0 h1 hs
  · exfalso
    by_cases hs1 : s = 1
    · exact hg1 (hs1 ▸ hs)
    · exact hnv F g hg hser s (not_lt.mp h1) hs1 hs

theorem explicit_abc_closed : G9Stmt.ExplicitAbc := fun δ hδ a b c ha hb hadd hcop =>
  OAI.NumberTheory.ABC.Effective.explicit_abc_bound δ hδ a b c ha hb hadd hcop

end G9Check

#print axioms G9Check.mathlib_rh_closed
#print axioms G9Check.rh_closed
#print axioms G9Check.dedekind_closed
#print axioms G9Check.archive_erh_of_nonvanishing
#print axioms G9Check.explicit_abc_closed
