/-
Written by the checking session (not part of the repository under test).

Brocard's problem under abc: the equation `n ! + 1 = m ^ 2` has only finitely many solutions.
(Known solutions: n = 4, 5, 7.  Finiteness is open without abc; it follows from abc, as observed by
Overholt, 1993.)

Structure:
* `AbcHyp` is the abc statement written with Mathlib notions only (the radical is spelled
  `(a * b * c).primeFactors.prod id`), so `brocard_finite_of_abc` depends on nothing from the
  library under test.
* `abcHyp` derives `AbcHyp` from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.
* `brocard_finite := brocard_finite_of_abc abcHyp` is the unconditional result.

Proof: for a solution take `a = 1, b = n !, c = n ! + 1 = m ^ 2` (pairwise coprime). Then
`rad(abc) ≤ rad(n !) * rad(m) ≤ primorial n * m ≤ 4 ^ n * m`. abc with `ε = 1/2`, squared, gives
`m ^ 4 < K ^ 2 * (4 ^ n * m) ^ 3`, so `m < K ^ 2 * 64 ^ n` and `n ! < m ^ 2 < K ^ 4 * 4096 ^ n`,
which fails for large `n` because `4096 ^ n / n ! → 0`.
-/
import Mathlib
import OAI.NumberTheory.ABC.Main

namespace G9Derived.Brocard

open Nat Filter Topology

/-- The abc conjecture (form `abc.variants.lt_constant_mul`), stated with Mathlib notions only:
for every `ε > 0` there is `K` such that every pairwise coprime triple of positive integers with
`a + b = c` satisfies `c < K * rad(abc) ^ (1 + ε)`, where `rad(n) = n.primeFactors.prod id`. -/
def AbcHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

/-! ### Radical bounds (Mathlib only) -/

lemma rad_le {n : ℕ} (hn : n ≠ 0) : n.primeFactors.prod id ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

lemma rad_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).primeFactors.prod id ≤ x.primeFactors.prod id * y.primeFactors.prod id := by
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

lemma rad_pow (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (n ^ k).primeFactors.prod id = n.primeFactors.prod id := by
  rw [Nat.primeFactors_pow n hk]

/-- `rad(n !)` divides the primorial of `n`, hence is at most `4 ^ n`. -/
lemma rad_factorial_le (n : ℕ) : (n !).primeFactors.prod id ≤ 4 ^ n := by
  refine le_trans (Nat.le_of_dvd (primorial_pos n) ?_) (primorial_le_four_pow n)
  rw [primorial_eq_prod_primesLE]
  refine Finset.prod_dvd_prod_of_subset _ _ id ?_
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primesLE.2 ⟨(hpp.dvd_factorial).1 (Nat.dvd_of_mem_primeFactors hp), hpp⟩

/-- For every real `C`, eventually `C * 4096 ^ n < n !`. -/
lemma eventually_lt_factorial (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * 4096 ^ n < (n ! : ℝ) := by
  have hC : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  filter_upwards [(FloorSemiring.tendsto_pow_div_factorial_atTop (4096 : ℝ)).eventually
    (gt_mem_nhds hC)] with n hn
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_lt_div_iff₀ hf (by positivity), one_mul] at hn
  calc C * 4096 ^ n ≤ |C| * 4096 ^ n := by gcongr; exact le_abs_self C
    _ ≤ 4096 ^ n * (|C| + 1) := by nlinarith [pow_pos (by norm_num : (0:ℝ) < 4096) n]
    _ < n ! := hn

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

/-! ### Brocard's problem from abc (Mathlib only) -/

/-- Under abc, Brocard's equation `n ! + 1 = m ^ 2` has only finitely many solutions `n`. -/
theorem brocard_finite_of_abc (h : AbcHyp) :
    {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2}.Finite := by
  obtain ⟨K, hK⟩ := h (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_factorial (K ^ 4))
  refine (Set.finite_Iio N).subset fun n hn => ?_
  obtain ⟨m, hm⟩ := hn
  by_contra hnN
  have hNn : N ≤ n := not_lt.1 hnN
  have hfpos : 0 < n ! := Nat.factorial_pos n
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  -- the abc triple `1 + n ! = n ! + 1 (= m ^ 2)`
  have hcop : Nat.Coprime (n !) (n ! + 1) := by simp
  have habc := hK 1 (n !) (n ! + 1) one_pos hfpos (Nat.succ_pos _) (pairwise_coprime_one hcop)
    (by omega)
  -- the radical bound `rad(1 * n ! * m ^ 2) ≤ 4 ^ n * m`
  set R := (1 * n ! * (n ! + 1)).primeFactors.prod id with hR
  have hRle : R ≤ 4 ^ n * m := by
    rw [hR, one_mul, hm]
    calc (n ! * m ^ 2).primeFactors.prod id
        ≤ (n !).primeFactors.prod id * (m ^ 2).primeFactors.prod id :=
          rad_mul_le hfpos.ne' (pow_ne_zero 2 hm0)
      _ ≤ 4 ^ n * m := by
          rw [rad_pow m two_ne_zero]
          exact Nat.mul_le_mul (rad_factorial_le n) (rad_le hm0)
  have hRleR : (R : ℝ) ≤ 4 ^ n * m := by exact_mod_cast hRle
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  -- square the abc inequality to clear the real exponent `3/2`
  have hc : ((n ! + 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by rw [hm]; push_cast; ring
  rw [hc] at habc
  have hsq : ((m : ℝ) ^ 2) ^ 2 < (K * (R : ℝ) ^ ((1 : ℝ) + 1 / 2)) ^ 2 :=
    pow_lt_pow_left₀ habc (by positivity) two_ne_zero
  have hpow : ((R : ℝ) ^ ((1 : ℝ) + 1 / 2)) ^ 2 = (R : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast hR0, show ((1 : ℝ) + 1 / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
  rw [mul_pow, hpow] at hsq
  have hm0' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have h4 : (m : ℝ) * (m : ℝ) ^ 3 < (K ^ 2 * 64 ^ n) * (m : ℝ) ^ 3 := by
    calc (m : ℝ) * (m : ℝ) ^ 3 = ((m : ℝ) ^ 2) ^ 2 := by ring
      _ < K ^ 2 * (R : ℝ) ^ 3 := hsq
      _ ≤ K ^ 2 * (4 ^ n * m) ^ 3 := by gcongr
      _ = (K ^ 2 * 64 ^ n) * (m : ℝ) ^ 3 := by
          rw [mul_pow, ← pow_mul, show (64 : ℝ) = 4 ^ 3 by norm_num, ← pow_mul, mul_comm n 3]
          ring
  have h5 : (m : ℝ) < K ^ 2 * 64 ^ n := lt_of_mul_lt_mul_right h4 (by positivity)
  have h6 : (m : ℝ) ^ 2 < K ^ 4 * 4096 ^ n := by
    calc (m : ℝ) ^ 2 < (K ^ 2 * 64 ^ n) ^ 2 := pow_lt_pow_left₀ h5 hm0'.le two_ne_zero
      _ = K ^ 4 * 4096 ^ n := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show (4096 : ℝ) = 64 ^ 2 by norm_num, ← pow_mul,
            mul_comm n 2]
  have h7 : (n ! : ℝ) < K ^ 4 * 4096 ^ n := by
    have : (n ! : ℝ) + 1 = (m : ℝ) ^ 2 := by exact_mod_cast hm
    linarith
  exact absurd (hN n hNn) (not_lt.2 h7.le)

/-! ### Discharging the hypothesis with the library under test -/

/-- The radical of the library under test is literally the one used in `AbcHyp`. -/
example (n : ℕ) : OAI.NumberTheory.ABC.radical n = n.primeFactors.prod id := rfl

/-- `AbcHyp` holds, by OpenAI's machine-checked abc theorem. -/
theorem abcHyp : AbcHyp := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  exact ⟨K, fun a b c ha hb hc hpair habc => hK a b c ha hb hc hpair habc⟩

/-- Brocard's equation `n ! + 1 = m ^ 2` has only finitely many solutions (via OpenAI's abc). -/
theorem brocard_finite : {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2}.Finite :=
  brocard_finite_of_abc abcHyp

/-! ### Sanity checks: the set is not empty (4! + 1 = 5², 5! + 1 = 11², 7! + 1 = 71²) -/

example : 4 ∈ {n : ℕ | ∃ m : ℕ, n ! + 1 = m ^ 2} := ⟨5, by decide⟩
example : 5 ∈ {n : ℕ | ∃ m : ℕ, n ! + 1 = m ^ 2} := ⟨11, by decide⟩
example : 7 ∈ {n : ℕ | ∃ m : ℕ, n ! + 1 = m ^ 2} := ⟨71, by decide⟩
example : 6 ∉ {n : ℕ | ∃ m : ℕ, n ! + 1 = m ^ 2} := by
  rintro ⟨m, hm⟩
  -- 6 ! + 1 = 721 lies strictly between 26 ^ 2 = 676 and 27 ^ 2 = 729
  have hm' : m ^ 2 = 721 := by rw [← hm]; decide
  have : m < 27 := by nlinarith
  interval_cases m <;> norm_num at hm'

end G9Derived.Brocard

/-! ### Axiom pins -/

/-- info: 'G9Derived.Brocard.brocard_finite_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.Brocard.brocard_finite_of_abc

/-- info: 'G9Derived.Brocard.abcHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.Brocard.abcHyp

/-- info: 'G9Derived.Brocard.brocard_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.Brocard.brocard_finite
