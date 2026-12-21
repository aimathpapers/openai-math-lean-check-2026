/-
Written by the checking session (not part of the repository under test).

The Erdős–Woods problem for three consecutive integers under abc: there are only finitely many pairs
`1 ≤ x < y` with `rad (x + i) = rad (y + i)` for `i = 0, 1, 2`.  (Erdős–Woods conjecture: some fixed
length `k` of agreeing radicals forces `x = y`; for `k = 3` this is open unconditionally (RECALLED).
Two agreeing terms do not suffice: `(2, 8)` and `(6, 48)` below, and `(2 ^ n - 2, 2 ^ n (2 ^ n - 2))`
in general.  That abc gives finiteness for `k = 3` was observed by Langevin (RECALLED).)

Structure (self-contained; `AbcHyp` is re-declared here, identical to `Check/Derived/Brocard.lean`):
* `AbcHyp` is the abc statement with Mathlib notions only (radical = `primeFactors.prod id`), so
  `erdosWoods_three_finite_of_abc` depends on nothing from the library under test.
* `abcHyp` derives `AbcHyp` from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.
* `erdosWoods_three_finite := erdosWoods_three_finite_of_abc abcHyp`.

Proof: let `x < y` be such a pair.  Every prime `p ∣ y + i` (`i ≤ 2`) divides
`rad (y + i) = rad (x + i) ∣ x + i`, hence divides `y - x`.  So
`R := rad (y (y + 1) (y + 2))`, a product of distinct primes each dividing `y - x`, divides
`y - x`, and `R ≤ y`.  abc for the pairwise coprime triple `1 + y (y + 2) = (y + 1) ^ 2` with
`ε = 1/2`, squared, gives `(y + 1) ^ 4 < K ^ 2 * R ^ 3 ≤ K ^ 2 * (y + 1) ^ 3`, so `y < K ^ 2`.
-/
import Mathlib
import OAI.NumberTheory.ABC.Main

namespace G9Derived.ErdosWoodsThree

open Nat

/-- The abc conjecture (form `abc.variants.lt_constant_mul`), stated with Mathlib notions only:
for every `ε > 0` there is `K` such that every pairwise coprime triple of positive integers with
`a + b = c` satisfies `c < K * rad(abc) ^ (1 + ε)`, where `rad(n) = n.primeFactors.prod id`. -/
def AbcHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

/-- The radical `rad n = ∏_{p ∣ n, p prime} p` (the same spelling as in `AbcHyp`). -/
def rad (n : ℕ) : ℕ := n.primeFactors.prod id

/-! ### Radical lemmas (Mathlib only) -/

/-- A prime factor of `n` divides `rad n`. -/
lemma dvd_rad_of_mem {n p : ℕ} (hp : p ∈ n.primeFactors) : p ∣ rad n :=
  Finset.dvd_prod_of_mem id hp

/-- `rad n ∣ n`. -/
lemma rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

/-- If every prime factor of `n` divides `m`, then `rad n ∣ m` (a product of distinct primes). -/
lemma rad_dvd_of_forall {n m : ℕ} (h : ∀ p ∈ n.primeFactors, p ∣ m) :
    n.primeFactors.prod id ∣ m :=
  Finset.prod_primes_dvd m (fun _ hp => (Nat.prime_of_mem_primeFactors hp).prime) h

lemma pairwise_coprime_one {b c : ℕ} (hbc : Nat.Coprime b c) :
    ({1, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact Nat.coprime_one_left _
    | exact Nat.coprime_one_right _
    | assumption
    | exact hbc.symm

/-! ### Erdős–Woods for three consecutive integers from abc (Mathlib only) -/

/-- If `y > 0` and `rad (x + i) = rad (y + i)` for `i ≤ 2`, then
`rad (y (y + 2) (y + 1) ^ 2) ∣ y - x` (each of its prime factors divides some `y + i`, hence
`rad (x + i) ∣ x + i`, hence `(y + i) - (x + i) = y - x`). -/
lemma rad_dvd_sub {x y : ℕ} (hy : 0 < y) (hrad : ∀ i ≤ 2, rad (x + i) = rad (y + i)) :
    (1 * (y * (y + 2)) * (y + 1) ^ 2).primeFactors.prod id ∣ y - x := by
  -- every prime factor of `y + i` divides `y - x`
  have hdiv : ∀ i ≤ 2, ∀ p ∈ (y + i).primeFactors, p ∣ y - x := by
    intro i hi p hp
    have h1 : p ∣ y + i := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ∣ x + i := (hrad i hi ▸ dvd_rad_of_mem hp).trans (rad_dvd (x + i))
    have h3 := Nat.dvd_sub h1 h2
    rwa [Nat.add_sub_add_right] at h3
  refine rad_dvd_of_forall fun p hp => ?_
  obtain ⟨hpp, hpdvd, -⟩ := Nat.mem_primeFactors.1 hp
  have mem : ∀ i, p ∣ y + i → p ∈ (y + i).primeFactors := fun i hi =>
    Nat.mem_primeFactors.2 ⟨hpp, hi, by omega⟩
  rw [one_mul] at hpdvd
  rcases (Nat.Prime.dvd_mul hpp).1 hpdvd with h | h
  · rcases (Nat.Prime.dvd_mul hpp).1 h with h | h
    · exact hdiv 0 (by norm_num) p (mem 0 h)
    · exact hdiv 2 le_rfl p (mem 2 h)
  · exact hdiv 1 (by norm_num) p (mem 1 (hpp.dvd_of_dvd_pow h))

/-- Under abc, only finitely many pairs `1 ≤ x < y` have `rad (x + i) = rad (y + i)` for
`i = 0, 1, 2`. -/
theorem erdosWoods_three_finite_of_abc (h : AbcHyp) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 < p.2 ∧ ∀ i ≤ 2, rad (p.1 + i) = rad (p.2 + i)}.Finite := by
  obtain ⟨K, hK⟩ := h (1 / 2) (by norm_num)
  refine ((Set.finite_Iio ⌈K ^ 2⌉₊).prod (Set.finite_Iio ⌈K ^ 2⌉₊)).subset ?_
  rintro ⟨x, y⟩ ⟨-, hxy, hrad⟩
  simp only at hxy hrad
  -- the abc triple `1 + y (y + 2) = (y + 1) ^ 2`
  have hcop : Nat.Coprime (y * (y + 2)) ((y + 1) ^ 2) := by
    refine Nat.Coprime.pow_right 2 (Nat.Coprime.mul_left ?_ ?_)
    · simp
    · have : y + 2 = (y + 1) + 1 := by ring
      rw [this]; simp
  have hy0 : 0 < y := by omega
  have habc := hK 1 (y * (y + 2)) ((y + 1) ^ 2) one_pos (by positivity) (by positivity)
    (pairwise_coprime_one hcop) (by ring)
  -- the radical bound `R ≤ y - x ≤ y`
  set R := (1 * (y * (y + 2)) * (y + 1) ^ 2).primeFactors.prod id with hR
  have hRle : R ≤ y := (Nat.le_of_dvd (by omega) (rad_dvd_sub hy0 hrad)).trans (Nat.sub_le y x)
  have hRle' : (R : ℝ) ≤ (y : ℝ) + 1 := by
    have : (R : ℝ) ≤ y := by exact_mod_cast hRle
    linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  -- square the abc inequality to clear the real exponent `3/2`
  have hc : (((y + 1) ^ 2 : ℕ) : ℝ) = ((y : ℝ) + 1) ^ 2 := by push_cast; ring
  rw [hc] at habc
  have hsq : (((y : ℝ) + 1) ^ 2) ^ 2 < (K * (R : ℝ) ^ ((1 : ℝ) + 1 / 2)) ^ 2 :=
    pow_lt_pow_left₀ habc (by positivity) two_ne_zero
  have hpow : ((R : ℝ) ^ ((1 : ℝ) + 1 / 2)) ^ 2 = (R : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast hR0, show ((1 : ℝ) + 1 / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
  rw [mul_pow, hpow] at hsq
  have hpos : (0 : ℝ) < ((y : ℝ) + 1) ^ 3 := by positivity
  have h4 : ((y : ℝ) + 1) * ((y : ℝ) + 1) ^ 3 < K ^ 2 * ((y : ℝ) + 1) ^ 3 := by
    calc ((y : ℝ) + 1) * ((y : ℝ) + 1) ^ 3 = (((y : ℝ) + 1) ^ 2) ^ 2 := by ring
      _ < K ^ 2 * (R : ℝ) ^ 3 := hsq
      _ ≤ K ^ 2 * ((y : ℝ) + 1) ^ 3 := by gcongr
  have h5 : (y : ℝ) + 1 < K ^ 2 := lt_of_mul_lt_mul_right h4 hpos.le
  have hyK : (y : ℝ) < K ^ 2 := by linarith
  have hxK : (x : ℝ) < K ^ 2 := lt_trans (by exact_mod_cast hxy) hyK
  exact ⟨Nat.lt_ceil.2 hxK, Nat.lt_ceil.2 hyK⟩

/-! ### Discharging the hypothesis with the library under test -/

/-- The radical of the library under test is literally the one used in `AbcHyp` and `rad`. -/
example (n : ℕ) : OAI.NumberTheory.ABC.radical n = rad n := rfl

/-- `AbcHyp` holds, by OpenAI's machine-checked abc theorem. -/
theorem abcHyp : AbcHyp := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  exact ⟨K, fun a b c ha hb hc hpair habc => hK a b c ha hb hc hpair habc⟩

/-- Only finitely many pairs `1 ≤ x < y` have `rad (x + i) = rad (y + i)` for `i = 0, 1, 2`
(via OpenAI's abc). -/
theorem erdosWoods_three_finite :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 < p.2 ∧ ∀ i ≤ 2, rad (p.1 + i) = rad (p.2 + i)}.Finite :=
  erdosWoods_three_finite_of_abc abcHyp

/-! ### Sanity checks: two agreeing radicals do occur, so three terms are needed -/

/-- `(2, 8)`: `rad 2 = rad 8 = 2`, `rad 3 = rad 9 = 3`, but `rad 4 = 2 ≠ 10 = rad 10`. -/
example : (∀ i ≤ 1, rad (2 + i) = rad (8 + i)) ∧ rad (2 + 2) ≠ rad (8 + 2) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · interval_cases i <;> norm_num [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
  · norm_num [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]

/-- `(6, 48)`: `rad 6 = rad 48 = 6`, `rad 7 = rad 49 = 7`, but `rad 8 = 2 ≠ 10 = rad 50`. -/
example : (∀ i ≤ 1, rad (6 + i) = rad (48 + i)) ∧ rad (6 + 2) ≠ rad (48 + 2) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · interval_cases i <;> norm_num [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
  · norm_num [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]

end G9Derived.ErdosWoodsThree

/-! ### Axiom pins -/

/-- info: 'G9Derived.ErdosWoodsThree.erdosWoods_three_finite_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.ErdosWoodsThree.erdosWoods_three_finite_of_abc

/-- info: 'G9Derived.ErdosWoodsThree.abcHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.ErdosWoodsThree.abcHyp

/-- info: 'G9Derived.ErdosWoodsThree.erdosWoods_three_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.ErdosWoodsThree.erdosWoods_three_finite
