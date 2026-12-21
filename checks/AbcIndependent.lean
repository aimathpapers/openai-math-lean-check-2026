/-
Written by the checking session (not part of the repository under test).

An independent restatement of the three abc statements of DeepMind's `formal-conjectures`
(`FormalConjectures/Wikipedia/ABC.lean`, copy in this workspace dated 2026-12-07), with its own
`radical` and `quality`, proved by citing the theorems of the library under test.
If this file compiles, the library's theorems have exactly these types up to unfolding, and the
`#print axioms` lines list every axiom the proofs depend on.
-/
import OAI.NumberTheory.ABC.Main
import Mathlib

namespace G9Check

def radical (n : ℕ) : ℕ := n.primeFactors.prod id

noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

theorem abc (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite :=
  OAI.NumberTheory.ABC.abc ε hε

theorem abc_lt_constant_mul (ε : ℝ) (hε : 0 < ε) : ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε) :=
  OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε

theorem abc_quality (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite :=
  OAI.NumberTheory.ABC.abc.variants.quality ε hε

end G9Check

#print axioms G9Check.abc
#print axioms G9Check.abc_lt_constant_mul
#print axioms G9Check.abc_quality
