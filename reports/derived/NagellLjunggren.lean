/-
Written by the checking session (not part of the repository under test).

The Nagell–Ljunggren equation under abc: `(x ^ n - 1) / (x - 1) = y ^ q` with `x ≥ 2`, `y ≥ 2`,
`n ≥ 3`, `q ≥ 2` has only finitely many solutions `(x, y, n, q)`.  It is written without division as
`(x - 1) * y ^ q + 1 = x ^ n`.  The known solutions are `(3, 11, 5, 2)`, `(7, 20, 4, 2)` and
`(18, 7, 3, 3)` (checked below); finiteness is open unconditionally (RECALLED).  That abc implies
finiteness is folklore from the Shorey–Tijdeman era (RECALLED).

Structure (self-contained; `AbcHyp` is re-declared here, identical to `Check/Derived/Brocard.lean`):
* `AbcHyp` is the abc statement with Mathlib notions only (radical = `primeFactors.prod id`), so
  `nagellLjunggren_finite_of_abc` depends on nothing from the library under test.
* `abcHyp` derives `AbcHyp` from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.
* `nagellLjunggren_finite := nagellLjunggren_finite_of_abc abcHyp`.

Proof: for a solution put `A = x ^ n`.  The triple `1 + (x - 1) y ^ q = x ^ n` is pairwise coprime
and `rad ≤ (x - 1) y x ≤ x ^ 2 y`; abc with `ε = 1/20`, raised to the 20th power, gives
`A ^ 20 < K ^ 20 (x ^ 2 y) ^ 21`.  From the equation, `x y ^ q < 2 A`.
* `n ≥ 4`: `x y ^ 2 < 2 A`; squaring and multiplying by `x ^ 21` gives `A ^ 19 < K ^ 40 2 ^ 21 x ^ 63`,
  and `x ^ 63 ≤ x ^ 64 ≤ A ^ 16`, so `A < K ^ 40 2 ^ 21`.
* `n = 3, q ≥ 3`: `y ^ 3 < 2 x ^ 2`; cubing gives `x ^ 180 < K ^ 60 2 ^ 21 x ^ 168`, so
  `A = x ^ 3 ≤ x ^ 12 < K ^ 60 2 ^ 21`.
* `n = 3, q = 2`: no solution, since `y ^ 2 = x ^ 2 + x + 1` lies strictly between `x ^ 2` and
  `(x + 1) ^ 2`.
So `A = x ^ n` is bounded, and then so are `x ≤ A`, `n < 2 ^ n ≤ A`, `y ≤ y ^ q ≤ A`, `q < 2 ^ q ≤ A`.
-/
import Mathlib
import OAI.NumberTheory.ABC.Main

namespace G9Derived.NagellLjunggrenEq

open Nat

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

/-! ### Elementary steps (Mathlib only) -/

/-- `n = 3, q = 2` has no solution: `y ^ 2 = x ^ 2 + x + 1` is not a square. -/
lemma no_solution_three_two {x y : ℕ} (hx : 2 ≤ x) (h : (x - 1) * y ^ 2 + 1 = x ^ 3) : False := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have hz : 0 < z := by omega
  have h2 : y ^ 2 = z ^ 2 + 3 * z + 3 := by
    have : z * y ^ 2 = z * (z ^ 2 + 3 * z + 3) := by
      have h' : z * y ^ 2 + 1 = z * (z ^ 2 + 3 * z + 3) + 1 := by rw [h]; ring
      omega
    exact Nat.eq_of_mul_eq_mul_left hz this
  have h3 : (z + 1) ^ 2 < y ^ 2 := by rw [h2]; nlinarith
  have h4 : y ^ 2 < (z + 2) ^ 2 := by rw [h2]; nlinarith
  have h5 : z + 1 < y := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h3
  have h6 : y < z + 2 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h4
  omega

/-- Real-arithmetic core of the case `n ≥ 4` (here `A = x ^ n ≥ x ^ 4`). -/
lemma real_bound_ge_four {K X Y A : ℝ} (hX1 : 1 ≤ X) (hY1 : 1 ≤ Y) (hA : X ^ 4 ≤ A)
    (hXY : X * Y ^ 2 < 2 * A) (H : A ^ 20 < K ^ 20 * (X ^ 2 * Y) ^ 21) :
    A < K ^ 40 * 2 ^ 21 := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hX1) hA
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hsq : (A ^ 20) ^ 2 < (K ^ 20 * (X ^ 2 * Y) ^ 21) ^ 2 :=
    pow_lt_pow_left₀ H (pow_pos hA0 20).le two_ne_zero
  have hX63 : X ^ 63 ≤ A ^ 16 :=
    calc X ^ 63 ≤ X ^ 64 := pow_le_pow_right₀ hX1 (by norm_num)
      _ = (X ^ 4) ^ 16 := by ring
      _ ≤ A ^ 16 := pow_le_pow_left₀ (pow_pos hX0 4).le hA 16
  have hK : (0 : ℝ) ≤ K ^ 40 * 2 ^ 21 := by positivity
  have hmain : A ^ 3 * (A ^ 37 * X ^ 21) < (K ^ 40 * 2 ^ 21) * (A ^ 37 * X ^ 21) :=
    calc A ^ 3 * (A ^ 37 * X ^ 21) = (A ^ 20) ^ 2 * X ^ 21 := by ring
      _ < (K ^ 20 * (X ^ 2 * Y) ^ 21) ^ 2 * X ^ 21 := mul_lt_mul_of_pos_right hsq (pow_pos hX0 21)
      _ = K ^ 40 * X ^ 84 * (X * Y ^ 2) ^ 21 := by ring
      _ ≤ K ^ 40 * X ^ 84 * (2 * A) ^ 21 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hXY.le 21) (by positivity)
      _ = (K ^ 40 * 2 ^ 21) * (X ^ 63 * (X ^ 21 * A ^ 21)) := by ring
      _ ≤ (K ^ 40 * 2 ^ 21) * (A ^ 16 * (X ^ 21 * A ^ 21)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX63 (by positivity)) hK
      _ = (K ^ 40 * 2 ^ 21) * (A ^ 37 * X ^ 21) := by ring
  have h3 : A ^ 3 < K ^ 40 * 2 ^ 21 := lt_of_mul_lt_mul_right hmain (by positivity)
  exact lt_of_le_of_lt (le_self_pow₀ hA1 (by norm_num)) h3

/-- Real-arithmetic core of the case `n = 3`, `q ≥ 3`. -/
lemma real_bound_three {K X Y : ℝ} (hX1 : 1 ≤ X) (hY1 : 1 ≤ Y) (hXY : X * Y ^ 3 < 2 * X ^ 3)
    (H : (X ^ 3) ^ 20 < K ^ 20 * (X ^ 2 * Y) ^ 21) :
    X ^ 3 < K ^ 60 * 2 ^ 21 := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hY3 : Y ^ 3 < 2 * X ^ 2 := by
    have : X * Y ^ 3 < X * (2 * X ^ 2) := by linarith [show X * (2 * X ^ 2) = 2 * X ^ 3 by ring]
    exact lt_of_mul_lt_mul_left this hX0.le
  have hcube : ((X ^ 3) ^ 20) ^ 3 < (K ^ 20 * (X ^ 2 * Y) ^ 21) ^ 3 :=
    pow_lt_pow_left₀ H (by positivity) (by norm_num)
  have hmain : X ^ 12 * X ^ 168 < (K ^ 60 * 2 ^ 21) * X ^ 168 :=
    calc X ^ 12 * X ^ 168 = ((X ^ 3) ^ 20) ^ 3 := by ring
      _ < (K ^ 20 * (X ^ 2 * Y) ^ 21) ^ 3 := hcube
      _ = K ^ 60 * X ^ 126 * (Y ^ 3) ^ 21 := by ring
      _ ≤ K ^ 60 * X ^ 126 * (2 * X ^ 2) ^ 21 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hY3.le 21) (by positivity)
      _ = (K ^ 60 * 2 ^ 21) * X ^ 168 := by ring
  have h12 : X ^ 12 < K ^ 60 * 2 ^ 21 := lt_of_mul_lt_mul_right hmain (by positivity)
  exact lt_of_le_of_lt (pow_le_pow_right₀ hX1 (by norm_num)) h12

/-! ### Nagell–Ljunggren from abc (Mathlib only) -/

/-- Under abc, `x ^ n` is bounded on the Nagell–Ljunggren solutions. -/
theorem pow_bound_of_abc (h : AbcHyp) : ∃ B : ℕ, ∀ x y n q : ℕ, 2 ≤ x → 2 ≤ y → 3 ≤ n → 2 ≤ q →
    (x - 1) * y ^ q + 1 = x ^ n → x ^ n ≤ B := by
  obtain ⟨K, hK⟩ := h (1 / 20) (by norm_num)
  refine ⟨⌈K ^ 40 * 2 ^ 21 + K ^ 60 * 2 ^ 21⌉₊, ?_⟩
  intro x y n q hx hy hn hq he
  -- the abc triple `1 + (x - 1) y ^ q = x ^ n`
  have hx1 : x - 1 ≠ 0 := by omega
  have hb0 : 0 < (x - 1) * y ^ q := Nat.mul_pos (by omega) (pow_pos (by omega) q)
  have hc0 : x ^ n ≠ 0 := pow_ne_zero n (by omega)
  have hcop : Nat.Coprime ((x - 1) * y ^ q) (x ^ n) := by
    rw [← he]; simp
  have habc := hK 1 ((x - 1) * y ^ q) (x ^ n) one_pos hb0 (Nat.pos_of_ne_zero hc0)
    (pairwise_coprime_one hcop) (by rw [← he]; ring)
  -- the radical bound `rad(abc) ≤ (x - 1) y x ≤ x ^ 2 y`
  set R := (1 * ((x - 1) * y ^ q) * x ^ n).primeFactors.prod id with hR
  have hRle : R ≤ x ^ 2 * y := by
    rw [hR, one_mul]
    calc ((x - 1) * y ^ q * x ^ n).primeFactors.prod id
        ≤ ((x - 1) * y ^ q).primeFactors.prod id * (x ^ n).primeFactors.prod id :=
          rad_mul_le hb0.ne' hc0
      _ ≤ ((x - 1).primeFactors.prod id * (y ^ q).primeFactors.prod id) *
            (x ^ n).primeFactors.prod id :=
          Nat.mul_le_mul_right _ (rad_mul_le hx1 (pow_ne_zero q (by omega)))
      _ ≤ ((x - 1) * y) * x := by
          rw [rad_pow y (by omega : q ≠ 0), rad_pow x (by omega : n ≠ 0)]
          exact Nat.mul_le_mul (Nat.mul_le_mul (rad_le hx1) (rad_le (by omega))) (rad_le (by omega))
      _ ≤ x * y * x := by gcongr; exact Nat.sub_le x 1
      _ = x ^ 2 * y := by ring
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hRle' : (R : ℝ) ≤ (x : ℝ) ^ 2 * y := by exact_mod_cast hRle
  -- raise the abc inequality to the 20th power to clear the real exponent `21/20`
  have hc : ((x ^ n : ℕ) : ℝ) = (x : ℝ) ^ n := Nat.cast_pow x n
  rw [hc] at habc
  have h20 : ((x : ℝ) ^ n) ^ 20 < (K * (R : ℝ) ^ ((1 : ℝ) + 1 / 20)) ^ 20 :=
    pow_lt_pow_left₀ habc (by positivity) (by norm_num)
  have hpow : ((R : ℝ) ^ ((1 : ℝ) + 1 / 20)) ^ 20 = (R : ℝ) ^ 21 := by
    rw [← Real.rpow_mul_natCast hR0, show ((1 : ℝ) + 1 / 20) * ((20 : ℕ) : ℝ) = ((21 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
  rw [mul_pow, hpow] at h20
  have H : ((x : ℝ) ^ n) ^ 20 < K ^ 20 * ((x : ℝ) ^ 2 * y) ^ 21 :=
    calc ((x : ℝ) ^ n) ^ 20 < K ^ 20 * (R : ℝ) ^ 21 := h20
      _ ≤ K ^ 20 * ((x : ℝ) ^ 2 * y) ^ 21 := by gcongr
  -- the equation gives `x y ^ q < 2 x ^ n`
  have hkeyN : x * y ^ q < 2 * x ^ n := by
    have h1 : x ≤ 2 * (x - 1) := by omega
    have h2 : (x - 1) * y ^ q < x ^ n := by omega
    calc x * y ^ q ≤ 2 * (x - 1) * y ^ q := Nat.mul_le_mul_right _ h1
      _ = 2 * ((x - 1) * y ^ q) := by ring
      _ < 2 * x ^ n := by omega
  have hkey : (x : ℝ) * (y : ℝ) ^ q < 2 * (x : ℝ) ^ n := by exact_mod_cast hkeyN
  have hX1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hY1 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
  have hX0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hK40 : (0 : ℝ) ≤ K ^ 40 * 2 ^ 21 := by positivity
  have hK60 : (0 : ℝ) ≤ K ^ 60 * 2 ^ 21 := by positivity
  have hbound : (x : ℝ) ^ n < K ^ 40 * 2 ^ 21 + K ^ 60 * 2 ^ 21 := by
    rcases Nat.lt_or_ge 3 n with hn4 | hn3
    · -- `n ≥ 4`
      have hXY : (x : ℝ) * (y : ℝ) ^ 2 < 2 * (x : ℝ) ^ n :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY1 hq) hX0) hkey
      have := real_bound_ge_four hX1 hY1 (pow_le_pow_right₀ hX1 hn4) hXY H
      linarith
    · -- `n = 3`
      obtain rfl : n = 3 := le_antisymm hn3 hn
      rcases Nat.lt_or_ge 2 q with hq3 | hq2
      · have hXY : (x : ℝ) * (y : ℝ) ^ 3 < 2 * (x : ℝ) ^ 3 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY1 hq3) hX0) hkey
        have := real_bound_three hX1 hY1 hXY H
        linarith
      · obtain rfl : q = 2 := le_antisymm hq2 hq
        exact (no_solution_three_two hx he).elim
  have hfin : ((x ^ n : ℕ) : ℝ) ≤ (⌈K ^ 40 * 2 ^ 21 + K ^ 60 * 2 ^ 21⌉₊ : ℝ) := by
    rw [hc]; exact hbound.le.trans (Nat.le_ceil _)
  exact_mod_cast hfin

/-- Under abc, the Nagell–Ljunggren equation `(x ^ n - 1) / (x - 1) = y ^ q`
(`x, y ≥ 2`, `n ≥ 3`, `q ≥ 2`) has only finitely many solutions `(x, y, n, q)`. -/
theorem nagellLjunggren_finite_of_abc (h : AbcHyp) :
    {t : ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 3 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧
      (t.1 - 1) * t.2.1 ^ t.2.2.2 + 1 = t.1 ^ t.2.2.1}.Finite := by
  obtain ⟨B, hB⟩ := pow_bound_of_abc h
  refine ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod
    (Set.finite_Iic B)))).subset ?_
  rintro ⟨x, y, n, q⟩ ⟨hx, hy, hn, hq, he⟩
  simp only at hx hy hn hq he
  have hA := hB x y n q hx hy hn hq he
  -- `x ≤ x ^ n`, `n < 2 ^ n ≤ x ^ n`, `y ≤ y ^ q ≤ x ^ n`, `q < 2 ^ q ≤ y ^ q`
  have h1 : x ≤ x ^ n := Nat.le_self_pow (by omega) x
  have h2 : n < x ^ n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hx n)
  have h3 : y ^ q ≤ x ^ n := by
    have : y ^ q ≤ (x - 1) * y ^ q := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h4 : y ≤ y ^ q := Nat.le_self_pow (by omega) y
  have h5 : q < y ^ q := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hy q)
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

/-! ### Discharging the hypothesis with the library under test -/

/-- The radical of the library under test is literally the one used in `AbcHyp`. -/
example (n : ℕ) : OAI.NumberTheory.ABC.radical n = n.primeFactors.prod id := rfl

/-- `AbcHyp` holds, by OpenAI's machine-checked abc theorem. -/
theorem abcHyp : AbcHyp := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  exact ⟨K, fun a b c ha hb hc hpair habc => hK a b c ha hb hc hpair habc⟩

/-- The Nagell–Ljunggren equation has only finitely many solutions (via OpenAI's abc). -/
theorem nagellLjunggren_finite :
    {t : ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 3 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧
      (t.1 - 1) * t.2.1 ^ t.2.2.2 + 1 = t.1 ^ t.2.2.1}.Finite :=
  nagellLjunggren_finite_of_abc abcHyp

/-! ### Sanity checks: the three known solutions lie in the set -/

/-- `(3 ^ 5 - 1) / 2 = 121 = 11 ^ 2`. -/
example : ((3, 11, 5, 2) : ℕ × ℕ × ℕ × ℕ) ∈ {t : ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧
    3 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧ (t.1 - 1) * t.2.1 ^ t.2.2.2 + 1 = t.1 ^ t.2.2.1} := by
  norm_num

/-- `(7 ^ 4 - 1) / 6 = 400 = 20 ^ 2`. -/
example : ((7, 20, 4, 2) : ℕ × ℕ × ℕ × ℕ) ∈ {t : ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧
    3 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧ (t.1 - 1) * t.2.1 ^ t.2.2.2 + 1 = t.1 ^ t.2.2.1} := by
  norm_num

/-- `(18 ^ 3 - 1) / 17 = 343 = 7 ^ 3`. -/
example : ((18, 7, 3, 3) : ℕ × ℕ × ℕ × ℕ) ∈ {t : ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧
    3 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧ (t.1 - 1) * t.2.1 ^ t.2.2.2 + 1 = t.1 ^ t.2.2.1} := by
  norm_num

end G9Derived.NagellLjunggrenEq

/-! ### Axiom pins -/

/-- info: 'G9Derived.NagellLjunggrenEq.nagellLjunggren_finite_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.NagellLjunggrenEq.nagellLjunggren_finite_of_abc

/-- info: 'G9Derived.NagellLjunggrenEq.abcHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.NagellLjunggrenEq.abcHyp

/-- info: 'G9Derived.NagellLjunggrenEq.nagellLjunggren_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.NagellLjunggrenEq.nagellLjunggren_finite
