/-
Written by the checking session (not part of the repository under test).

This file imports ONLY Mathlib.  The proposition below is therefore elaborated with no code from the
library under test in scope.  `Check/SiegelClosed.lean` then proves this fixed proposition from the
theorem in `OAI.NumberTheory.SiegelZeros`.

It is phrased independently of the challenge file `ComparatorChallenges/SiegelZeros.lean`:
"real character" is written as `χ ^ 2 = 1` (a quadratic character) instead of "every value has
imaginary part 0", and the conclusion as `β ≤ 1 - c / log q` instead of `c ≤ (1 - β) log q`.
-/
import Mathlib

namespace G9Stmt

open DirichletCharacter

/-- No Landau–Siegel zeros: one absolute constant `c > 0` such that for every modulus `q ≥ 3`, every
primitive non-principal quadratic Dirichlet character `χ` mod `q`, and every real zero `β ∈ (0, 1)`
of `L(s, χ)`, we have `β ≤ 1 - c / log q`.  Nothing is said about whether `c` is computable. -/
def NoSiegelZeros : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
    ∀ β : ℝ, β ∈ Set.Ioo (0 : ℝ) 1 → LFunction χ (β : ℂ) = 0 → β ≤ 1 - c / Real.log q

/-! Sanity checks that `LFunction χ` is the genuine Dirichlet `L`-function: it equals the Dirichlet
series `∑ χ(n) n^{-s}` on `Re s > 1` and, for `χ ≠ 1`, it is entire.  An entire function is fixed by
its values on an open set, so `LFunction χ β` at `0 < β < 1` is the analytic continuation. -/

example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s = LSeries (fun n => χ n) s :=
  LFunction_eq_LSeries χ hs

example {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Differentiable ℂ (LFunction χ) :=
  differentiable_LFunction hχ

/-! Sanity check that the hypotheses on `χ` can be met (so the statement is not vacuous for a
formal reason): the quadratic character mod 3 is primitive, non-principal and quadratic. -/

/-- The Legendre symbol mod 3, with complex values. -/
noncomputable def chi3 : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

theorem chi3_two : chi3 2 = -1 := by
  have h : quadraticChar (ZMod 3) 2 = -1 := by decide
  simp [chi3, MulChar.ringHomComp_apply, h]

theorem chi3_ne_one : chi3 ≠ 1 := by
  intro h
  have h2 := chi3_two
  rw [h, MulChar.one_apply (show IsUnit (2 : ZMod 3) by decide)] at h2
  norm_num at h2

theorem chi3_sq : chi3 ^ 2 = 1 := by
  ext a
  rw [MulChar.pow_apply' chi3 two_ne_zero, MulChar.one_apply_coe]
  have h : quadraticChar (ZMod 3) (a : ZMod 3) ^ 2 = 1 := quadraticChar_sq_one a.ne_zero
  simp only [chi3, MulChar.ringHomComp_apply, eq_intCast]
  exact_mod_cast h

theorem chi3_primitive : chi3.IsPrimitive := by
  have hd : chi3.conductor ∣ 3 := conductor_dvd_level chi3
  have hne : chi3.conductor ≠ 1 := fun h => chi3_ne_one (eq_one_iff_conductor_eq_one.mpr h)
  have h3 : chi3.conductor = 1 ∨ chi3.conductor = 3 := (Nat.dvd_prime Nat.prime_three).mp hd
  exact h3.resolve_left hne

end G9Stmt
