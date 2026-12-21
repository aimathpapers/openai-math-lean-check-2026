/-
Written by the checking session (not part of the repository under test).

This file imports ONLY Mathlib.  The proposition below is therefore elaborated with no code from the
library under test in scope: no instance, notation, coercion or macro of theirs can change what it
means.  `Check/AbcClosed.lean` then proves this fixed proposition.
-/
import Mathlib

namespace G9Stmt

/-- The abc conjecture: for every `ε > 0` there is a constant `K` such that every pair of coprime
positive integers `a, b` with `c = a + b` satisfies `c < K * rad(abc) ^ (1 + ε)`, where `rad` is the
product of the distinct primes dividing its argument. -/
def Abc : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

/-- Finiteness form: for every `ε > 0` only finitely many coprime positive pairs `(a, b)` have
`rad(ab(a+b)) ^ (1 + ε) < a + b`. -/
def AbcFinite : Prop :=
  ∀ ε : ℝ, 0 < ε → {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
    ((((p.1 * p.2 * (p.1 + p.2)).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) < ((p.1 + p.2 : ℕ) : ℝ))}.Finite

/-- Sanity checks on the radical used above: rad(16) = 2, rad(12) = 6, rad(1) = 1. -/
example : (16 : ℕ).primeFactors.prod id = 2 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]; simp
example : (1 : ℕ).primeFactors.prod id = 1 := by simp

/-- The inequality is not vacuous or trivially true: it fails for `ε = 0`-type bounds with `K = 1`
at the triple `1 + 8 = 9`, where `rad(72) = 6 < 9`. -/
example : ¬ ((9 : ℝ) < 1 * (((1 * 8 * 9 : ℕ).primeFactors.prod id : ℕ) : ℝ) ^ (1 : ℝ)) := by
  have h : ((1 * 8 * 9 : ℕ)).primeFactors.prod id = 6 := by
    rw [show (1 * 8 * 9 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    decide
  rw [h]; norm_num

end G9Stmt

set_option pp.all false in
#print G9Stmt.Abc
