/-
Written by the checking session (not part of the repository under test).

Three consecutive powerful numbers under abc: only finitely many `n` have `n`, `n + 1`, `n + 2` all
powerful (Erdős's conjecture that there are none is open; finiteness is open without abc and follows
from abc).  Consecutive powerful PAIRS exist (8, 9) and there are infinitely many of them.

Structure (self-contained; `AbcHyp` is re-declared here, identical to `Check/Derived/Brocard.lean`):
* `AbcHyp` is the abc statement with Mathlib notions only (radical = `primeFactors.prod id`), so
  `powerful_triples_finite_of_abc` depends on nothing from the library under test.
* `abcHyp` derives `AbcHyp` from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.
* `powerful_triples_finite := powerful_triples_finite_of_abc abcHyp`.

Proof: if `x` is powerful then `rad(x) ^ 2 ∣ x`.  For a triple take `a = 1, b = n (n + 2),
c = (n + 1) ^ 2` (pairwise coprime).  Then `rad(abc) ^ 2 ≤ (rad n * rad (n+1) * rad (n+2)) ^ 2
≤ n (n + 1) (n + 2) ≤ (n + 1) ^ 3`.  abc with `ε = 1/5`, raised to the 10th power, gives
`(n + 1) ^ 20 < K ^ 10 * rad(abc) ^ 12 ≤ K ^ 10 * (n + 1) ^ 18`, so `(n + 1) ^ 2 < K ^ 10`.
-/
import Mathlib
import OAI.NumberTheory.ABC.Main

namespace G9Derived.PowerfulTriples

open Nat

/-- The abc conjecture (form `abc.variants.lt_constant_mul`), stated with Mathlib notions only:
for every `ε > 0` there is `K` such that every pairwise coprime triple of positive integers with
`a + b = c` satisfies `c < K * rad(abc) ^ (1 + ε)`, where `rad(n) = n.primeFactors.prod id`. -/
def AbcHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

/-- `n` is powerful (squarefull): positive, and `p ∣ n → p ^ 2 ∣ n` for every prime `p`. -/
def Powerful (n : ℕ) : Prop := 0 < n ∧ ∀ p, p.Prime → p ∣ n → p ^ 2 ∣ n

/-! ### Radical bounds (Mathlib only) -/

lemma rad_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).primeFactors.prod id ≤ x.primeFactors.prod id * y.primeFactors.prod id := by
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

lemma rad_pow (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (n ^ k).primeFactors.prod id = n.primeFactors.prod id := by
  rw [Nat.primeFactors_pow n hk]

/-- For a powerful number, the square of the radical divides it. -/
lemma rad_sq_dvd_of_powerful {x : ℕ} (hx : Powerful x) : (x.primeFactors.prod id) ^ 2 ∣ x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  rw [← Finset.prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hx0]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hx0).1
    (hx.2 p hpp (Nat.dvd_of_mem_primeFactors hp)))

lemma rad_sq_le_of_powerful {x : ℕ} (hx : Powerful x) : (x.primeFactors.prod id) ^ 2 ≤ x :=
  Nat.le_of_dvd hx.1 (rad_sq_dvd_of_powerful hx)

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

/-! ### Powerful triples from abc (Mathlib only) -/

/-- Under abc, only finitely many `n` have `n`, `n + 1`, `n + 2` all powerful. -/
theorem powerful_triples_finite_of_abc (h : AbcHyp) :
    {n : ℕ | Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)}.Finite := by
  obtain ⟨K, hK⟩ := h (1 / 5) (by norm_num)
  refine (Set.finite_Iio ⌈K ^ 10⌉₊).subset fun n hn => ?_
  obtain ⟨h0, h1, h2⟩ := hn
  have hn0 : 0 < n := h0.1
  -- the abc triple `1 + n (n + 2) = (n + 1) ^ 2`
  have hcop : Nat.Coprime (n * (n + 2)) ((n + 1) ^ 2) := by
    refine Nat.Coprime.pow_right 2 (Nat.Coprime.mul_left ?_ ?_)
    · simp
    · have : n + 2 = (n + 1) + 1 := by ring
      rw [this]; simp
  have habc := hK 1 (n * (n + 2)) ((n + 1) ^ 2) one_pos (by positivity) (by positivity)
    (pairwise_coprime_one hcop) (by ring)
  -- the radical bound `rad(abc) ^ 2 ≤ n (n + 1) (n + 2) ≤ (n + 1) ^ 3`
  set R := (1 * (n * (n + 2)) * (n + 1) ^ 2).primeFactors.prod id with hR
  set r0 := n.primeFactors.prod id
  set r1 := (n + 1).primeFactors.prod id
  set r2 := (n + 2).primeFactors.prod id
  have hRle : R ≤ r0 * r2 * r1 := by
    rw [hR, one_mul]
    calc (n * (n + 2) * (n + 1) ^ 2).primeFactors.prod id
        ≤ (n * (n + 2)).primeFactors.prod id * ((n + 1) ^ 2).primeFactors.prod id :=
          rad_mul_le (by positivity) (by positivity)
      _ ≤ r0 * r2 * r1 := by
          rw [rad_pow (n + 1) two_ne_zero]
          exact Nat.mul_le_mul_right _ (rad_mul_le (by positivity) (by positivity))
  have hR2 : R ^ 2 ≤ (n + 1) ^ 3 := by
    calc R ^ 2 ≤ (r0 * r2 * r1) ^ 2 := Nat.pow_le_pow_left hRle 2
      _ = r0 ^ 2 * r2 ^ 2 * r1 ^ 2 := by ring
      _ ≤ n * (n + 2) * (n + 1) := by
          gcongr
          · exact rad_sq_le_of_powerful h0
          · exact rad_sq_le_of_powerful h2
          · exact rad_sq_le_of_powerful h1
      _ ≤ (n + 1) ^ 3 := by nlinarith
  have hR2' : ((R : ℝ) ^ 2) ≤ ((n : ℝ) + 1) ^ 3 := by exact_mod_cast hR2
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  -- raise the abc inequality to the 10th power to clear the real exponent `6/5`
  have hc : (((n + 1) ^ 2 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
  rw [hc] at habc
  have h10 : (((n : ℝ) + 1) ^ 2) ^ 10 < (K * (R : ℝ) ^ ((1 : ℝ) + 1 / 5)) ^ 10 :=
    pow_lt_pow_left₀ habc (by positivity) (by norm_num)
  have hpow : ((R : ℝ) ^ ((1 : ℝ) + 1 / 5)) ^ 10 = ((R : ℝ) ^ 2) ^ 6 := by
    rw [← Real.rpow_mul_natCast hR0, show ((1 : ℝ) + 1 / 5) * ((10 : ℕ) : ℝ) = ((12 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast, ← pow_mul]
  rw [mul_pow, hpow] at h10
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 18 := by positivity
  have h11 : ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 18 < K ^ 10 * ((n : ℝ) + 1) ^ 18 := by
    calc ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 18 = (((n : ℝ) + 1) ^ 2) ^ 10 := by ring
      _ < K ^ 10 * ((R : ℝ) ^ 2) ^ 6 := h10
      _ ≤ K ^ 10 * (((n : ℝ) + 1) ^ 3) ^ 6 := by gcongr
      _ = K ^ 10 * ((n : ℝ) + 1) ^ 18 := by ring
  have h12 : ((n : ℝ) + 1) ^ 2 < K ^ 10 := lt_of_mul_lt_mul_right h11 hpos.le
  have h13 : (n : ℝ) < K ^ 10 := by nlinarith
  exact Nat.lt_ceil.2 h13

/-! ### Discharging the hypothesis with the library under test -/

/-- The radical of the library under test is literally the one used in `AbcHyp`. -/
example (n : ℕ) : OAI.NumberTheory.ABC.radical n = n.primeFactors.prod id := rfl

/-- `AbcHyp` holds, by OpenAI's machine-checked abc theorem. -/
theorem abcHyp : AbcHyp := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  exact ⟨K, fun a b c ha hb hc hpair habc => hK a b c ha hb hc hpair habc⟩

/-- Only finitely many `n` have `n`, `n + 1`, `n + 2` all powerful (via OpenAI's abc). -/
theorem powerful_triples_finite :
    {n : ℕ | Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)}.Finite :=
  powerful_triples_finite_of_abc abcHyp

/-! ### Sanity checks on `Powerful` -/

/-- `8 = 2 ^ 3` and `9 = 3 ^ 2` are consecutive powerful numbers (a powerful pair exists). -/
example : Powerful 8 ∧ Powerful 9 := by
  refine ⟨⟨by norm_num, fun p hp hdvd => ?_⟩, ⟨by norm_num, fun p hp hdvd => ?_⟩⟩
  · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by simpa using hdvd))
    subst this; norm_num
  · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
      (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 by simpa using hdvd))
    subst this; norm_num

/-- `1` is powerful under this definition (it has no prime divisors). -/
example : Powerful 1 :=
  ⟨one_pos, fun _ hp hdvd => absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one⟩

/-- `0` is not powerful, and neither is `12 = 2 ^ 2 * 3` (so the predicate is not trivial). -/
example : ¬ Powerful 0 := fun h => lt_irrefl 0 h.1
example : ¬ Powerful 12 := fun h => by
  have := h.2 3 Nat.prime_three (by norm_num)
  norm_num at this

end G9Derived.PowerfulTriples

/-! ### Axiom pins -/

/-- info: 'G9Derived.PowerfulTriples.powerful_triples_finite_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.PowerfulTriples.powerful_triples_finite_of_abc

/-- info: 'G9Derived.PowerfulTriples.abcHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.PowerfulTriples.abcHyp

/-- info: 'G9Derived.PowerfulTriples.powerful_triples_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.PowerfulTriples.powerful_triples_finite
