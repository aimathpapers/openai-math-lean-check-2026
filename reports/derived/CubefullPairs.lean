/-
Written by the checking session (not part of the repository under test).

Two consecutive cubefull numbers under abc: only finitely many `n` have `n` and `n + 1` both
cubefull.  (RECALLED from the literature, not checked in this session: it is conjectured that no two
consecutive cubefull numbers exist; finiteness is open without abc and is a standard consequence of
abc.  Consecutive POWERFUL pairs exist, e.g. (8, 9), and there are infinitely many.)

Definition: `Cubefull n := 0 < n ∧ ∀ p prime, p ∣ n → p ^ 3 ∣ n`.  Edge cases: `0` is not cubefull
(positivity is part of the definition), `1` is cubefull vacuously, `2` is not; so neither `0` nor
`1` is in the set (sanity examples at the end).  Without the positivity clause `0` would be
cubefull and `(0, 1)` a cubefull pair; that would add one element and not change finiteness.

Structure (as `Check/Derived/PowerfulTriples.lean`, whose `AbcHyp`, `rad_mul_le`,
`pairwise_coprime_one` and `abcHyp` are imported and reused, not copied):
* `cubefull_pairs_finite_of_abc` takes the Mathlib-only `AbcHyp` as a hypothesis and uses Mathlib
  only (plus the Mathlib-only lemmas of `PowerfulTriples`).
* `cubefull_pairs_finite := cubefull_pairs_finite_of_abc abcHyp`, where `abcHyp` is derived in
  `PowerfulTriples` from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.

Proof: if `x` is cubefull then `rad(x) ^ 3 ∣ x`.  Take the abc triple `1 + n = n + 1` (pairwise
coprime).  Then `rad(1 · n · (n + 1)) ^ 3 ≤ (rad n * rad (n + 1)) ^ 3 ≤ n (n + 1) ≤ (n + 1) ^ 2`.
abc with `ε = 1/4`, raised to the 12th power, gives
`(n + 1) ^ 12 < K ^ 12 * rad ^ 15 = K ^ 12 * (rad ^ 3) ^ 5 ≤ K ^ 12 * (n + 1) ^ 10`,
so `(n + 1) ^ 2 < K ^ 12`.  (Any `ε < 1/2` works: `(1 + ε) · 2/3 < 1`.)
-/
import Mathlib
import Check.Derived.PowerfulTriples

namespace G9Derived.CubefullPairs

open G9Derived.PowerfulTriples

/-- `n` is cubefull: positive, and `p ∣ n → p ^ 3 ∣ n` for every prime `p`. -/
def Cubefull (n : ℕ) : Prop := 0 < n ∧ ∀ p, p.Prime → p ∣ n → p ^ 3 ∣ n

/-- Cubefull numbers are powerful. -/
lemma Cubefull.powerful {n : ℕ} (h : Cubefull n) : Powerful n :=
  ⟨h.1, fun p hp hdvd => (pow_dvd_pow p (by norm_num)).trans (h.2 p hp hdvd)⟩

/-! ### Radical bound (Mathlib only) -/

/-- For a cubefull number, the cube of the radical divides it. -/
lemma rad_cube_dvd_of_cubefull {x : ℕ} (hx : Cubefull x) : (x.primeFactors.prod id) ^ 3 ∣ x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  rw [← Finset.prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hx0]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hx0).1
    (hx.2 p hpp (Nat.dvd_of_mem_primeFactors hp)))

lemma rad_cube_le_of_cubefull {x : ℕ} (hx : Cubefull x) : (x.primeFactors.prod id) ^ 3 ≤ x :=
  Nat.le_of_dvd hx.1 (rad_cube_dvd_of_cubefull hx)

/-! ### Cubefull pairs from abc (Mathlib only) -/

/-- Under abc, only finitely many `n` have `n` and `n + 1` both cubefull. -/
theorem cubefull_pairs_finite_of_abc (h : AbcHyp) :
    {n : ℕ | Cubefull n ∧ Cubefull (n + 1)}.Finite := by
  obtain ⟨K, hK⟩ := h (1 / 4) (by norm_num)
  refine (Set.finite_Iio ⌈K ^ 12⌉₊).subset fun n hn => ?_
  obtain ⟨h0, h1⟩ := hn
  have hn0 : 0 < n := h0.1
  -- the abc triple `1 + n = n + 1`
  have hcop : Nat.Coprime n (n + 1) := by simp
  have habc := hK 1 n (n + 1) one_pos hn0 (by positivity) (pairwise_coprime_one hcop) (by ring)
  -- the radical bound `rad(abc) ^ 3 ≤ n (n + 1) ≤ (n + 1) ^ 2`
  set R := (1 * n * (n + 1)).primeFactors.prod id with hR
  set r0 := n.primeFactors.prod id
  set r1 := (n + 1).primeFactors.prod id
  have hRle : R ≤ r0 * r1 := by
    rw [hR, one_mul]
    exact rad_mul_le (by positivity) (by positivity)
  have hR3 : R ^ 3 ≤ (n + 1) ^ 2 := by
    calc R ^ 3 ≤ (r0 * r1) ^ 3 := Nat.pow_le_pow_left hRle 3
      _ = r0 ^ 3 * r1 ^ 3 := by ring
      _ ≤ n * (n + 1) := Nat.mul_le_mul (rad_cube_le_of_cubefull h0) (rad_cube_le_of_cubefull h1)
      _ ≤ (n + 1) ^ 2 := by nlinarith
  have hR3' : ((R : ℝ) ^ 3) ≤ ((n : ℝ) + 1) ^ 2 := by exact_mod_cast hR3
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hc] at habc
  -- raise the abc inequality to the 12th power to clear the real exponent `5/4`
  have h12 : ((n : ℝ) + 1) ^ 12 < (K * (R : ℝ) ^ ((1 : ℝ) + 1 / 4)) ^ 12 :=
    pow_lt_pow_left₀ habc (by positivity) (by norm_num)
  have hpow : ((R : ℝ) ^ ((1 : ℝ) + 1 / 4)) ^ 12 = ((R : ℝ) ^ 3) ^ 5 := by
    rw [← Real.rpow_mul_natCast hR0, show ((1 : ℝ) + 1 / 4) * ((12 : ℕ) : ℝ) = ((15 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast, ← pow_mul]
  rw [mul_pow, hpow] at h12
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 10 := by positivity
  have h13 : ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 10 < K ^ 12 * ((n : ℝ) + 1) ^ 10 := by
    calc ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 10 = ((n : ℝ) + 1) ^ 12 := by ring
      _ < K ^ 12 * ((R : ℝ) ^ 3) ^ 5 := h12
      _ ≤ K ^ 12 * (((n : ℝ) + 1) ^ 2) ^ 5 := by gcongr
      _ = K ^ 12 * ((n : ℝ) + 1) ^ 10 := by ring
  have h14 : ((n : ℝ) + 1) ^ 2 < K ^ 12 := lt_of_mul_lt_mul_right h13 hpos.le
  have h15 : (n : ℝ) < K ^ 12 := by nlinarith
  exact Nat.lt_ceil.2 h15

/-! ### Discharging the hypothesis with the library under test -/

/-- Only finitely many `n` have `n` and `n + 1` both cubefull (via OpenAI's abc, through
`G9Derived.PowerfulTriples.abcHyp`). -/
theorem cubefull_pairs_finite : {n : ℕ | Cubefull n ∧ Cubefull (n + 1)}.Finite :=
  cubefull_pairs_finite_of_abc abcHyp

/-! ### Sanity checks on `Cubefull` -/

/-- `8 = 2 ^ 3` is cubefull. -/
example : Cubefull 8 := by
  refine ⟨by norm_num, fun p hp hdvd => ?_⟩
  have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by simpa using hdvd))
  subst this; norm_num

/-- `1` is cubefull under this definition (it has no prime divisors); `0` is not. -/
example : Cubefull 1 :=
  ⟨one_pos, fun _ hp hdvd => absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one⟩
example : ¬ Cubefull 0 := fun h => lt_irrefl 0 h.1

/-- `2`, `9 = 3 ^ 2` (powerful but not cubefull) and `12 = 2 ^ 2 * 3` are not cubefull. -/
example : ¬ Cubefull 2 := fun h => by
  have := h.2 2 Nat.prime_two dvd_rfl
  norm_num at this
example : ¬ Cubefull 9 := fun h => by
  have := h.2 3 Nat.prime_three (by norm_num)
  norm_num at this
example : ¬ Cubefull 12 := fun h => by
  have := h.2 2 Nat.prime_two (by norm_num)
  norm_num at this

/-- Hence `0`, `1` and `8` are not in the set of cubefull pairs (`0` is not cubefull, `2` and `9`
are not). -/
example : 0 ∉ {n : ℕ | Cubefull n ∧ Cubefull (n + 1)} := fun h => lt_irrefl 0 h.1.1
example : 1 ∉ {n : ℕ | Cubefull n ∧ Cubefull (n + 1)} := fun h => by
  have := h.2.2 2 Nat.prime_two dvd_rfl
  norm_num at this
example : 8 ∉ {n : ℕ | Cubefull n ∧ Cubefull (n + 1)} := fun h => by
  have := h.2.2 3 Nat.prime_three (by norm_num)
  norm_num at this

end G9Derived.CubefullPairs

/-! ### Axiom pins -/

/-- info: 'G9Derived.CubefullPairs.cubefull_pairs_finite_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.CubefullPairs.cubefull_pairs_finite_of_abc

/-- info: 'G9Derived.CubefullPairs.cubefull_pairs_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.CubefullPairs.cubefull_pairs_finite
