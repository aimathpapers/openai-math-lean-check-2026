/-
Written by the checking session (not part of the repository under test).
This file imports ONLY Mathlib, so the propositions below are elaborated with none of the code
under test in scope.  `Check/ErhClosed.lean` proves them.
-/
import Mathlib

namespace G9Stmt

/-- Mathlib's own formulation of the Riemann hypothesis. -/
def MathlibRH : Prop := RiemannHypothesis

/-- Plain form: every zero of Mathlib's `riemannZeta` in the open strip `0 < Re s < 1` has
real part `1/2`. -/
def RH : Prop := ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- For every number field `K`: `(s - 1) ζ_K(s)` extends to an entire function `g`, nonzero at
`s = 1`, all of whose zeros in the open strip `0 < Re s < 1` have real part `1/2`. -/
def DedekindCriticalLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

/-- The statement of the 7 December archive's `ExtendedRiemannHypothesis` file, copied verbatim. -/
def ArchiveErh : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

/-- The classical theorem (Hecke, Landau) that Dedekind zeta functions have no zero on the closed
half-plane `Re s ≥ 1`, phrased for an entire continuation of `(s - 1) ζ_F(s)`.  NOT proved here. -/
def DedekindNonvanishing : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℂ → ℂ), Differentiable ℂ g →
    (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta F s) →
    ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → g s ≠ 0

/-- The multiplier of the explicit abc bound, written out: with `η = δ / (1 + 2δ)` it is
`3 ^ (2 ^ ((2 ^ ((2 ^ ⌈64000 / η⌉₊) ^ 50)) ^ 3))`. -/
noncomputable def explicitMultiplier (δ : ℝ) : ℕ :=
  3 ^ (2 ^ ((2 ^ ((2 ^ ⌈64000 / (δ / (1 + 2 * δ))⌉₊) ^ 50)) ^ 3))

/-- Explicit abc: `c ≤ explicitMultiplier δ * rad(abc) ^ (1 + δ)` for all coprime positive `a, b`
with `a + b = c` and every real `δ > 0`. -/
def ExplicitAbc : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ (explicitMultiplier δ : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ)

end G9Stmt
