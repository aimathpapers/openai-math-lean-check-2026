/-
Written by the checking session (not part of the repository under test).

This file imports ONLY Mathlib.  The propositions below are elaborated with no code from the library
under test in scope.  `Check/QrhClosed.lean` proves them from the library's theorems.

They are phrased independently of `ComparatorChallenges/{QuasiRiemannHypothesis,
DirichletSevenEighths}.lean`: as "every zero lies in the closed half-plane Re s ≤ 7/8".
-/
import Mathlib

namespace G9Stmt

/-- Quasi-Riemann hypothesis for ζ: every zero of the Riemann zeta function has real part at most
7/8.  (Mathlib's `riemannZeta` is defined at `s = 1` too, with a nonzero value, so no exclusion is
needed.) -/
def ZetaZerosLeSevenEighths : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re ≤ 7 / 8

/-- The same for every Dirichlet `L`-function, of every modulus, primitive or not; the only
exclusion is the point `s = 1` for the principal character, where `L` has a pole (Mathlib assigns
an arbitrary value there). -/
def DirichletZerosLeSevenEighths : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
    DirichletCharacter.LFunction χ ρ = 0 → ¬ (χ = 1 ∧ ρ = 1) → ρ.re ≤ 7 / 8

/-! Sanity checks: Mathlib's `riemannZeta` is the Dirichlet series on `Re s > 1`, it has zeros
(the trivial zeros `-2(n+1)`), so the zero set is not empty, and its value at 1 is nonzero. -/

example {s : ℂ} (hs : 1 < s.re) : riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ) ^ s :=
  zeta_eq_tsum_one_div_nat_cpow hs

example (n : ℕ) : riemannZeta (-2 * (n + 1)) = 0 := riemannZeta_neg_two_mul_nat_add_one n

example : riemannZeta 1 ≠ 0 := riemannZeta_one_ne_zero

/-- The principal character mod 1 has `L`-function `ζ`, so the Dirichlet statement contains the
zeta statement except at `s = 1`. -/
example (s : ℂ) : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = riemannZeta s :=
  congrFun DirichletCharacter.LFunction_modOne_eq s

end G9Stmt
