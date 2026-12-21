/-
Written by the checking session (not part of the repository under test).

The weak (coprime) Hall conjecture under abc: for every `ε > 0` there is `c > 0` such that
`|x ^ 3 - y ^ 2| ≥ c * x ^ (1/2 - ε)` for all coprime positive integers `x, y` with `x ^ 3 ≠ y ^ 2`.
Open unconditionally (RECALLED; the best unconditional lower bounds are logarithmic, via Baker's
method).  That abc implies this form of Hall's conjecture is standard (RECALLED).  The exponent
`1/2` cannot be improved: Danilov found infinitely many coprime `x, y` with
`0 < |x ^ 3 - y ^ 2| < 0.97 * √x` (RECALLED).

Structure (self-contained; `AbcHyp` is re-declared here, identical to `Check/Derived/Brocard.lean`):
* `AbcHyp` is the abc statement with Mathlib notions only (radical = `primeFactors.prod id`), so
  `weakHall_of_abc` depends on nothing from the library under test.
* `abcHyp` derives `AbcHyp` from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.
* `weakHall := weakHall_of_abc abcHyp`.

Proof: let `k = |x ^ 3 - y ^ 2| ≥ 1`.  If `ε ≥ 1/2` take `c = 1` (`x ^ (1/2 - ε) ≤ 1 ≤ k`).
Otherwise apply abc with `ε' = ε/3`, `e = 1 + ε'`, and `L = max K 1`:
* `y ^ 2 + k = x ^ 3` (pairwise coprime because `x, y` are): `x ^ 3 < L (x y k) ^ e`, `y ^ 2 ≤ 2 x ^ 3`;
* `x ^ 3 + k = y ^ 2`: if `k ≥ x ^ 3` then `x ^ (1/2 - ε) ≤ x ≤ k`; otherwise
  `x ^ 3 < y ^ 2 < L (x y k) ^ e` and `y ^ 2 < 2 x ^ 3`.
In both main cases `y ^ e ≤ 2 x ^ (3e/2)`, so `x ^ (3 - 5e/2) < 2 L k ^ e`; since
`(1/2 - ε) e = 1/2 - 5ε/6 - ε²/3 ≤ 3 - 5e/2`, `(x ^ (1/2 - ε)) ^ e < (2 L k) ^ e`, and
`c = 1 / (2 L)` works.
-/
import Mathlib
import OAI.NumberTheory.ABC.Main

namespace G9Derived.HallWeak

open Nat

/-- The abc conjecture (form `abc.variants.lt_constant_mul`), stated with Mathlib notions only:
for every `ε > 0` there is `K` such that every pairwise coprime triple of positive integers with
`a + b = c` satisfies `c < K * rad(abc) ^ (1 + ε)`, where `rad(n) = n.primeFactors.prod id`. -/
def AbcHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

/-! ### Radical bounds and coprimality (Mathlib only) -/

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

/-- `rad(u ^ i * k * w ^ j) ≤ u * k * w`. -/
lemma rad_bound {u k w i j : ℕ} (hu : u ≠ 0) (hk : k ≠ 0) (hw : w ≠ 0) (hi : i ≠ 0)
    (hj : j ≠ 0) : (u ^ i * k * w ^ j).primeFactors.prod id ≤ u * k * w :=
  calc (u ^ i * k * w ^ j).primeFactors.prod id
      ≤ (u ^ i * k).primeFactors.prod id * (w ^ j).primeFactors.prod id :=
        rad_mul_le (mul_ne_zero (pow_ne_zero _ hu) hk) (pow_ne_zero _ hw)
    _ ≤ ((u ^ i).primeFactors.prod id * k.primeFactors.prod id) * (w ^ j).primeFactors.prod id :=
        Nat.mul_le_mul_right _ (rad_mul_le (pow_ne_zero _ hu) hk)
    _ ≤ u * k * w := by
        rw [rad_pow u hi, rad_pow w hj]
        exact Nat.mul_le_mul (Nat.mul_le_mul (rad_le hu) (rad_le hk)) (rad_le hw)

/-- If `a, b` are coprime and `a + b = c`, then `a, b, c` are pairwise coprime. -/
theorem pairwise_of_coprime {a b c : ℕ} (hab : Nat.Coprime a b) (hc : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a c := by rw [← hc]; simpa using hab
  have hbc : Nat.Coprime b c := by rw [← hc]; simpa using hab.symm
  intro u hu v hv huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact absurd rfl huv | assumption | exact Nat.Coprime.symm ‹_›

/-! ### The real-exponent estimate (Mathlib only) -/

/-- Real-arithmetic core: from `x ^ 3 < L (x y k) ^ e` and `y ^ 2 ≤ 2 x ^ 3`, with
`(1/2 - ε) e ≤ 3 - 5e/2`, get `x ^ (1/2 - ε) < 2 L k`. -/
lemma real_core {ε e L X Y k : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2)
    (hexp : (1 / 2 - ε) * e ≤ 3 - 5 * e / 2) (hL : 1 ≤ L) (hX1 : 1 ≤ X) (hY0 : 0 ≤ Y)
    (hk1 : 1 ≤ k) (hY : Y ^ 2 ≤ 2 * X ^ 3) (H : X ^ 3 < L * (X * Y * k) ^ e) :
    X ^ (1 / 2 - ε) < 2 * L * k := by
  have he0 : 0 < e := by linarith
  have hX0 : 0 < X := by linarith
  have hk0 : 0 < k := by linarith
  have hL0 : 0 < L := by linarith
  -- `y ^ e = (y ^ 2) ^ (e/2) ≤ (2 x ^ 3) ^ (e/2) ≤ 2 x ^ (3 (e/2))`
  have hYe : Y ^ e ≤ 2 * X ^ (3 * (e / 2)) := by
    have h1 : Y ^ e = (Y ^ 2) ^ (e / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hY0]; congr 1; ring
    have h2 : (Y ^ 2) ^ (e / 2) ≤ (2 * X ^ 3) ^ (e / 2) :=
      Real.rpow_le_rpow (pow_nonneg hY0 2) hY (by linarith)
    have h3 : (2 * X ^ 3) ^ (e / 2) = (2 : ℝ) ^ (e / 2) * X ^ (3 * (e / 2)) := by
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hX0.le 3), ← Real.rpow_natCast X 3,
        ← Real.rpow_mul hX0.le]
      norm_num
    have h4 : (2 : ℝ) ^ (e / 2) ≤ 2 :=
      calc (2 : ℝ) ^ (e / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc Y ^ e = (Y ^ 2) ^ (e / 2) := h1
      _ ≤ (2 * X ^ 3) ^ (e / 2) := h2
      _ = (2 : ℝ) ^ (e / 2) * X ^ (3 * (e / 2)) := h3
      _ ≤ 2 * X ^ (3 * (e / 2)) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hX0.le _)
  -- `x ^ 3 < (2 L k ^ e) x ^ (5e/2)`
  have hXYk : (X * Y * k) ^ e = X ^ e * Y ^ e * k ^ e := by
    rw [Real.mul_rpow (mul_nonneg hX0.le hY0) hk0.le, Real.mul_rpow hX0.le hY0]
  have h5 : X ^ 3 < (2 * L * k ^ e) * X ^ (5 * e / 2) :=
    calc X ^ 3 < L * (X * Y * k) ^ e := H
      _ = L * (X ^ e * Y ^ e * k ^ e) := by rw [hXYk]
      _ ≤ L * (X ^ e * (2 * X ^ (3 * (e / 2))) * k ^ e) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hYe (Real.rpow_nonneg hX0.le _))
            (Real.rpow_nonneg hk0.le _)) hL0.le
      _ = (2 * L * k ^ e) * (X ^ e * X ^ (3 * (e / 2))) := by ring
      _ = (2 * L * k ^ e) * X ^ (5 * e / 2) := by
          rw [← Real.rpow_add hX0, show e + 3 * (e / 2) = 5 * e / 2 by ring]
  -- `x ^ (3 - 5e/2) < 2 L k ^ e`
  have h6 : X ^ (3 - 5 * e / 2) < 2 * L * k ^ e := by
    have hpos : 0 < X ^ (5 * e / 2) := Real.rpow_pos_of_pos hX0 _
    have hsplit : X ^ (3 - 5 * e / 2) * X ^ (5 * e / 2) = X ^ 3 := by
      rw [← Real.rpow_add hX0, show (3 : ℝ) - 5 * e / 2 + 5 * e / 2 = ((3 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast]
    have : X ^ (3 - 5 * e / 2) * X ^ (5 * e / 2) < (2 * L * k ^ e) * X ^ (5 * e / 2) := by
      rw [hsplit]; exact h5
    exact lt_of_mul_lt_mul_right this hpos.le
  -- compare exponents and take `e`-th roots
  have h7 : (X ^ (1 / 2 - ε)) ^ e < (2 * L * k) ^ e :=
    calc (X ^ (1 / 2 - ε)) ^ e = X ^ ((1 / 2 - ε) * e) := (Real.rpow_mul hX0.le _ _).symm
      _ ≤ X ^ (3 - 5 * e / 2) := Real.rpow_le_rpow_of_exponent_le hX1 hexp
      _ < 2 * L * k ^ e := h6
      _ ≤ (2 * L) ^ e * k ^ e :=
          mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le (by linarith) he1)
            (Real.rpow_nonneg hk0.le _)
      _ = (2 * L * k) ^ e := (Real.mul_rpow (by linarith) hk0.le).symm
  exact (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hX0.le _) (mul_nonneg (by linarith) hk0.le)
    he0).1 h7

/-! ### The weak Hall conjecture from abc (Mathlib only) -/

/-- Under abc: for every `ε > 0` there is `c > 0` with `|x ^ 3 - y ^ 2| ≥ c * x ^ (1/2 - ε)` for all
coprime positive integers `x, y` with `x ^ 3 ≠ y ^ 2`. -/
theorem weakHall_of_abc (h : AbcHyp) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      x ^ 3 ≠ y ^ 2 →
      c * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ ((|(x : ℤ) ^ 3 - (y : ℤ) ^ 2| : ℤ) : ℝ) := by
  intro ε hε
  by_cases hε2 : 1 / 2 ≤ ε
  · -- trivial range: `x ^ (1/2 - ε) ≤ 1 ≤ |x ^ 3 - y ^ 2|`
    refine ⟨1, one_pos, fun x y hx _ _ hne => ?_⟩
    have hX1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have h1 : (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have hd : (x : ℤ) ^ 3 - (y : ℤ) ^ 2 ≠ 0 := by
      intro h0
      apply hne
      have : ((x ^ 3 : ℕ) : ℤ) = ((y ^ 2 : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ ((|(x : ℤ) ^ 3 - (y : ℤ) ^ 2| : ℤ) : ℝ) := by
      exact_mod_cast Int.one_le_abs hd
    linarith
  replace hε2 : ε < 1 / 2 := lt_of_not_ge hε2
  obtain ⟨K, hK⟩ := h (ε / 3) (by linarith)
  have hL1 : 1 ≤ max K 1 := le_max_right K 1
  have h2L : 0 < 2 * max K 1 := by linarith
  refine ⟨1 / (2 * max K 1), one_div_pos.2 h2L, fun x y hx hy hxy hne => ?_⟩
  have he1 : (1 : ℝ) ≤ 1 + ε / 3 := by linarith
  have he2 : 1 + ε / 3 ≤ (2 : ℝ) := by linarith
  have hexp : (1 / 2 - ε) * (1 + ε / 3) ≤ 3 - 5 * (1 + ε / 3) / 2 := by nlinarith [sq_nonneg ε]
  have hX1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hY0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  -- it suffices to show `x ^ (1/2 - ε) ≤ 2 L k` with `k = |x ^ 3 - y ^ 2|`
  suffices hmain : ∃ k : ℕ, ((|(x : ℤ) ^ 3 - (y : ℤ) ^ 2| : ℤ) : ℝ) = k ∧
      (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ 2 * max K 1 * k by
    obtain ⟨k, hk, hle⟩ := hmain
    rw [hk]
    calc 1 / (2 * max K 1) * (x : ℝ) ^ ((1 : ℝ) / 2 - ε)
        ≤ 1 / (2 * max K 1) * (2 * max K 1 * k) :=
          mul_le_mul_of_nonneg_left hle (one_div_pos.2 h2L).le
      _ = k := by rw [← mul_assoc, one_div_mul_cancel h2L.ne', one_mul]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `x ^ 3 + k = y ^ 2`
    obtain ⟨k, hk⟩ : ∃ k, y ^ 2 = x ^ 3 + k := ⟨y ^ 2 - x ^ 3, by omega⟩
    have hk0 : 0 < k := by omega
    refine ⟨k, ?_, ?_⟩
    · have : (x : ℤ) ^ 3 - (y : ℤ) ^ 2 = -(k : ℤ) := by
        have := congrArg (Nat.cast : ℕ → ℤ) hk
        push_cast at this
        linarith
      rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
      simp
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    by_cases hkx : x ^ 3 ≤ k
    · -- `x ^ (1/2 - ε) ≤ x ≤ x ^ 3 ≤ k ≤ 2 L k`
      have h1 : (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ x := Real.rpow_le_self_of_one_le hX1 (by linarith)
      have h2 : (x : ℝ) ≤ (x : ℝ) ^ 3 := le_self_pow₀ hX1 (by norm_num)
      have h3 : (x : ℝ) ^ 3 ≤ k := by exact_mod_cast hkx
      have h4 : (k : ℝ) ≤ 2 * max K 1 * k := le_mul_of_one_le_left (by linarith) (by linarith)
      linarith
    · replace hkx : k < x ^ 3 := lt_of_not_ge hkx
      have hcop : Nat.Coprime (x ^ 3) k := by
        have : Nat.Coprime (x ^ 3) (y ^ 2) := Nat.Coprime.pow 3 2 hxy
        rw [hk] at this
        exact Nat.coprime_self_add_right.1 this
      have habc := hK (x ^ 3) k (y ^ 2) (pow_pos hx 3) hk0 (pow_pos hy 2)
        (pairwise_of_coprime hcop hk.symm) hk.symm
      have hRle : (x ^ 3 * k * y ^ 2).primeFactors.prod id ≤ x * k * y :=
        rad_bound (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
      have hR0 : (0 : ℝ) ≤ (((x ^ 3 * k * y ^ 2).primeFactors.prod id : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      have hRle' : (((x ^ 3 * k * y ^ 2).primeFactors.prod id : ℕ) : ℝ) ≤ (x : ℝ) * y * k := by
        calc (((x ^ 3 * k * y ^ 2).primeFactors.prod id : ℕ) : ℝ) ≤ ((x * k * y : ℕ) : ℝ) := by
              exact_mod_cast hRle
          _ = (x : ℝ) * y * k := by push_cast; ring
      have hxy3 : ((x : ℝ)) ^ 3 ≤ (y : ℝ) ^ 2 := by exact_mod_cast hlt.le
      have H : (x : ℝ) ^ 3 < max K 1 * ((x : ℝ) * y * k) ^ (1 + ε / 3) :=
        calc (x : ℝ) ^ 3 ≤ (y : ℝ) ^ 2 := hxy3
          _ = ((y ^ 2 : ℕ) : ℝ) := (Nat.cast_pow y 2).symm
          _ < K * (((x ^ 3 * k * y ^ 2).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε / 3) := habc
          _ ≤ max K 1 * (((x ^ 3 * k * y ^ 2).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε / 3) :=
              mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg hR0 _)
          _ ≤ max K 1 * ((x : ℝ) * y * k) ^ (1 + ε / 3) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR0 hRle' (by linarith)) (by linarith)
      have hY : (y : ℝ) ^ 2 ≤ 2 * (x : ℝ) ^ 3 := by
        have : y ^ 2 ≤ 2 * x ^ 3 := by omega
        exact_mod_cast this
      exact (real_core he1 he2 hexp hL1 hX1 hY0 hk1 hY H).le
  · -- `y ^ 2 + k = x ^ 3`
    obtain ⟨k, hk⟩ : ∃ k, x ^ 3 = y ^ 2 + k := ⟨x ^ 3 - y ^ 2, by omega⟩
    have hk0 : 0 < k := by omega
    refine ⟨k, ?_, ?_⟩
    · have : (x : ℤ) ^ 3 - (y : ℤ) ^ 2 = (k : ℤ) := by
        have := congrArg (Nat.cast : ℕ → ℤ) hk
        push_cast at this
        linarith
      rw [this, abs_of_nonneg (Nat.cast_nonneg k)]
      simp
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have hcop : Nat.Coprime (y ^ 2) k := by
      have : Nat.Coprime (y ^ 2) (x ^ 3) := Nat.Coprime.pow 2 3 hxy.symm
      rw [hk] at this
      exact Nat.coprime_self_add_right.1 this
    have habc := hK (y ^ 2) k (x ^ 3) (pow_pos hy 2) hk0 (pow_pos hx 3)
      (pairwise_of_coprime hcop hk.symm) hk.symm
    have hRle : (y ^ 2 * k * x ^ 3).primeFactors.prod id ≤ y * k * x :=
      rad_bound (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    have hR0 : (0 : ℝ) ≤ (((y ^ 2 * k * x ^ 3).primeFactors.prod id : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hRle' : (((y ^ 2 * k * x ^ 3).primeFactors.prod id : ℕ) : ℝ) ≤ (x : ℝ) * y * k := by
      calc (((y ^ 2 * k * x ^ 3).primeFactors.prod id : ℕ) : ℝ) ≤ ((y * k * x : ℕ) : ℝ) := by
            exact_mod_cast hRle
        _ = (x : ℝ) * y * k := by push_cast; ring
    have H : (x : ℝ) ^ 3 < max K 1 * ((x : ℝ) * y * k) ^ (1 + ε / 3) :=
      calc (x : ℝ) ^ 3 = ((x ^ 3 : ℕ) : ℝ) := (Nat.cast_pow x 3).symm
        _ < K * (((y ^ 2 * k * x ^ 3).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε / 3) := habc
        _ ≤ max K 1 * (((y ^ 2 * k * x ^ 3).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε / 3) :=
            mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg hR0 _)
        _ ≤ max K 1 * ((x : ℝ) * y * k) ^ (1 + ε / 3) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR0 hRle' (by linarith)) (by linarith)
    have hY : (y : ℝ) ^ 2 ≤ 2 * (x : ℝ) ^ 3 := by
      have : y ^ 2 ≤ 2 * x ^ 3 := by omega
      exact_mod_cast this
    exact (real_core he1 he2 hexp hL1 hX1 hY0 hk1 hY H).le

/-! ### Discharging the hypothesis with the library under test -/

/-- The radical of the library under test is literally the one used in `AbcHyp`. -/
example (n : ℕ) : OAI.NumberTheory.ABC.radical n = n.primeFactors.prod id := rfl

/-- `AbcHyp` holds, by OpenAI's machine-checked abc theorem. -/
theorem abcHyp : AbcHyp := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  exact ⟨K, fun a b c ha hb hc hpair habc => hK a b c ha hb hc hpair habc⟩

/-- The weak (coprime) Hall conjecture (via OpenAI's abc). -/
theorem weakHall :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      x ^ 3 ≠ y ^ 2 →
      c * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ ((|(x : ℤ) ^ 3 - (y : ℤ) ^ 2| : ℤ) : ℝ) :=
  weakHall_of_abc abcHyp

/-! ### Sanity check: the hypotheses are satisfiable -/

/-- `x = 2, y = 3`: coprime, `2 ^ 3 ≠ 3 ^ 2`, and `|2 ^ 3 - 3 ^ 2| = 1`. -/
example : Nat.Coprime 2 3 ∧ (2 : ℕ) ^ 3 ≠ 3 ^ 2 ∧ |((2 : ℕ) : ℤ) ^ 3 - ((3 : ℕ) : ℤ) ^ 2| = 1 := by
  norm_num

end G9Derived.HallWeak

/-! ### Axiom pins -/

/-- info: 'G9Derived.HallWeak.weakHall_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.HallWeak.weakHall_of_abc

/-- info: 'G9Derived.HallWeak.abcHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.HallWeak.abcHyp

/-- info: 'G9Derived.HallWeak.weakHall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.HallWeak.weakHall
