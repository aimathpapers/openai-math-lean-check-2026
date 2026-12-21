/-
Written by the checking session (not part of the repository under test).

The finiteness part of the Fermat–Catalan conjecture as a consequence of *abc*:
* `AbcHyp` is the *abc* statement written with Mathlib only;
* `fermatCatalan_finite_of_abc : AbcHyp → FCPowers.Finite` is proved with Mathlib only;
* `fermatCatalan_finite : FCPowers.Finite` is obtained unconditionally from OpenAI's
  `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.

Key arithmetic lemma: for positive integers `p, q, r` with `1/p + 1/q + 1/r < 1`, the sum is at
most `41/42` (extreme case `(2, 3, 7)`).
-/
import Mathlib
import OAI.NumberTheory.ABC.Main

namespace G9Derived.FermatCatalan

/-- Sorted case of the `41/42` bound, with denominators cleared. -/
theorem key_sorted (p q r : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : q * r + p * r + p * q < p * q * r) :
    42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  obtain rfl | rfl | rfl | hp4 : p = 1 ∨ p = 2 ∨ p = 3 ∨ 4 ≤ p := by omega
  · nlinarith
  · obtain rfl | rfl | rfl | rfl | hq6 : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ 6 ≤ q := by omega
    · linarith
    · linarith
    · linarith
    · linarith
    · have h1 : 6 * r ≤ q * r := Nat.mul_le_mul_right _ hq6
      have h2 : q * 6 ≤ q * r := Nat.mul_le_mul_left _ (by omega)
      linarith
  · obtain rfl | hq4 : q = 3 ∨ 4 ≤ q := by omega
    · linarith
    · have h1 : 4 * r ≤ q * r := Nat.mul_le_mul_right _ hq4
      have h2 : q * 4 ≤ q * r := Nat.mul_le_mul_left _ (by omega)
      linarith
  · have h1 : 4 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right _ hp4
    have h2 : 4 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right _ (by omega)
    have h3 : 4 * (p * q) ≤ r * (p * q) := Nat.mul_le_mul_right _ (by omega)
    have h4 : 0 ≤ p * q * r := Nat.zero_le _
    linarith

/-- The `41/42` bound, with denominators cleared. -/
theorem key_nat (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : q * r + p * r + p * q < p * q * r) :
    42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
    rcases le_total p r with h3 | h3
  all_goals first
    | (have := key_sorted p q r hp (by omega) (by omega) (by linarith); linarith)
    | (have := key_sorted p r q hp (by omega) (by omega) (by linarith); linarith)
    | (have := key_sorted q p r hq (by omega) (by omega) (by linarith); linarith)
    | (have := key_sorted q r p hq (by omega) (by omega) (by linarith); linarith)
    | (have := key_sorted r p q hr (by omega) (by omega) (by linarith); linarith)
    | (have := key_sorted r q p hr (by omega) (by omega) (by linarith); linarith)

/-- Clearing denominators in the hypothesis. -/
theorem clear_hyp (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : (1:ℚ)/p + 1/q + 1/r < 1) : q * r + p * r + p * q < p * q * r := by
  have hp' : (0:ℚ) < p := by exact_mod_cast hp
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hr' : (0:ℚ) < r := by exact_mod_cast hr
  rw [div_add_div _ _ hp'.ne' hq'.ne', div_add_div _ _ (by positivity) hr'.ne',
    div_lt_one (by positivity)] at h
  have : ((q * r + p * r + p * q : ℕ) : ℚ) < ((p * q * r : ℕ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast this

/-- The `41/42` bound, in `ℝ`. -/
theorem sum_le (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : (1:ℚ)/p + 1/q + 1/r < 1) :
    (p:ℝ)⁻¹ + (q:ℝ)⁻¹ + (r:ℝ)⁻¹ ≤ 41/42 := by
  have hk := key_nat p q r hp hq hr (clear_hyp p q r hp hq hr h)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hk' : (42:ℝ) * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by exact_mod_cast hk
  rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hp'.ne' hq'.ne',
    div_add_div _ _ (by positivity) hr'.ne', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The *abc* statement (OpenAI's `abc.variants.lt_constant_mul`), written with Mathlib only:
the radical of `a * b * c` is spelled out as `(a * b * c).primeFactors.prod id`. -/
def AbcHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

/-- Triples of powers `(x^p, y^q, z^r)` in Fermat–Catalan solutions: `x^p + y^q = z^r` with
`x, y, z, p, q, r` positive, `x, y` coprime and `1/p + 1/q + 1/r < 1`. Finiteness is stated for the
triples of powers (not for the exponent tuples), since `1^p + 2^3 = 3^2` holds for every `p`. -/
def FCPowers : Set (ℕ × ℕ × ℕ) :=
  {t | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ Nat.Coprime x y ∧
    (1:ℚ)/p + 1/q + 1/r < 1 ∧ x^p + y^q = z^r ∧ t = (x^p, y^q, z^r)}

/-- If `a, b` are coprime and `a + b = c`, then `a, b, c` are pairwise coprime. -/
theorem pairwise_of_coprime {a b c : ℕ} (hab : Nat.Coprime a b) (hc : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a c := by rw [← hc]; simpa using hab
  have hbc : Nat.Coprime b c := by rw [← hc]; simpa using hab.symm
  intro u hu v hv huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact absurd rfl huv | assumption | exact Nat.Coprime.symm ‹_›

/-- `rad(x^p * y^q * z^r) ≤ x * y * z` for positive `x, y, z` and positive exponents. -/
theorem rad_le {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) :
    (x ^ p * y ^ q * z ^ r).primeFactors.prod id ≤ x * y * z := by
  have e1 : (x ^ p * y ^ q * z ^ r).primeFactors = (x ^ p * y ^ q).primeFactors ∪
      (z ^ r).primeFactors := Nat.primeFactors_mul (by positivity) (by positivity)
  have e2 : (x ^ p * y ^ q).primeFactors = (x ^ p).primeFactors ∪ (y ^ q).primeFactors :=
    Nat.primeFactors_mul (by positivity) (by positivity)
  have e3 : (x * y * z).primeFactors = (x * y).primeFactors ∪ z.primeFactors :=
    Nat.primeFactors_mul (by positivity) (by positivity)
  have e4 : (x * y).primeFactors = x.primeFactors ∪ y.primeFactors :=
    Nat.primeFactors_mul (by positivity) (by positivity)
  have e : (x ^ p * y ^ q * z ^ r).primeFactors = (x * y * z).primeFactors := by
    rw [e1, e2, e3, e4, Nat.primeFactors_pow _ hp.ne', Nat.primeFactors_pow _ hq.ne',
      Nat.primeFactors_pow _ hr.ne']
  rw [e]
  exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)

/-- Under `abc` (applied with `ε = 1/82`), the right-hand side `z^r` of a Fermat–Catalan solution
is bounded by an absolute constant. With `C = z^r`: `rad ≤ x*y*z ≤ C^(1/p+1/q+1/r) ≤ C^(41/42)`,
so `C < K * C^((41/42)*(83/82)) = K * C^(83/84)`, hence `C^(1/84) < K` and `C < K^84`. -/
theorem bound_of_abc (h : AbcHyp) : ∃ N : ℕ, ∀ x y z p q r : ℕ, 0 < x → 0 < y → 0 < z →
    0 < p → 0 < q → 0 < r → Nat.Coprime x y → (1:ℚ)/p + 1/q + 1/r < 1 →
    x^p + y^q = z^r → z^r ≤ N := by
  obtain ⟨K, hK⟩ := h (1/82) (by norm_num)
  refine ⟨⌈K ^ 84⌉₊, ?_⟩
  intro x y z p q r hx hy hz hp hq hr hxy hs he
  have hC := hK (x^p) (y^q) (z^r) (by positivity) (by positivity) (by positivity)
    (pairwise_of_coprime (Nat.Coprime.pow p q hxy) he) he
  rw [Nat.cast_pow] at hC
  have hRle : (((x ^ p * y ^ q * z ^ r).primeFactors.prod id : ℕ) : ℝ) ≤ (x:ℝ) * y * z := by
    exact_mod_cast rad_le hx hy hz hp hq hr
  have hR0 : (0:ℝ) ≤ (((x ^ p * y ^ q * z ^ r).primeFactors.prod id : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  generalize (((x ^ p * y ^ q * z ^ r).primeFactors.prod id : ℕ) : ℝ) = R at hC hRle hR0
  have hxp : (x:ℝ)^p ≤ (z:ℝ)^r := by
    have : x^p ≤ z^r := by rw [← he]; exact Nat.le_add_right _ _
    exact_mod_cast this
  have hyq : (y:ℝ)^q ≤ (z:ℝ)^r := by
    have : y^q ≤ z^r := by rw [← he]; exact Nat.le_add_left _ _
    exact_mod_cast this
  have hx' : (x:ℝ) ≤ ((z:ℝ)^r)^((p:ℝ)⁻¹) :=
    calc (x:ℝ) = ((x:ℝ)^p)^((p:ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hp.ne').symm
      _ ≤ ((z:ℝ)^r)^((p:ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hxp (by positivity)
  have hy' : (y:ℝ) ≤ ((z:ℝ)^r)^((q:ℝ)⁻¹) :=
    calc (y:ℝ) = ((y:ℝ)^q)^((q:ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hq.ne').symm
      _ ≤ ((z:ℝ)^r)^((q:ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hyq (by positivity)
  have hz' : (z:ℝ) = ((z:ℝ)^r)^((r:ℝ)⁻¹) :=
    (Real.pow_rpow_inv_natCast (by positivity) hr.ne').symm
  have hC1 : (1:ℝ) ≤ (z:ℝ)^r := one_le_pow₀ (by exact_mod_cast hz)
  have hzr : ((z^r : ℕ) : ℝ) = (z:ℝ)^r := Nat.cast_pow _ _
  generalize (z:ℝ)^r = C at hC hx' hy' hz' hC1 hzr
  have hCpos : 0 < C := by linarith
  have hxyz : (x:ℝ) * y * z ≤ C ^ (41/42 : ℝ) :=
    calc (x:ℝ) * y * z ≤ C ^ ((p:ℝ)⁻¹) * C ^ ((q:ℝ)⁻¹) * C ^ ((r:ℝ)⁻¹) :=
          mul_le_mul (mul_le_mul hx' hy' (by positivity) (by positivity)) hz'.le
            (by positivity) (by positivity)
      _ = C ^ ((p:ℝ)⁻¹ + (q:ℝ)⁻¹ + (r:ℝ)⁻¹) := by
          rw [Real.rpow_add hCpos, Real.rpow_add hCpos]
      _ ≤ C ^ (41/42 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 (sum_le p q r hp hq hr hs)
  have hR83 : R ^ ((1:ℝ) + 1/82) ≤ C ^ (83/84 : ℝ) :=
    calc R ^ ((1:ℝ) + 1/82) ≤ (C ^ (41/42 : ℝ)) ^ ((1:ℝ) + 1/82) :=
          Real.rpow_le_rpow hR0 (hRle.trans hxyz) (by norm_num)
      _ = C ^ (83/84 : ℝ) := by rw [← Real.rpow_mul hCpos.le]; norm_num
  have hK0 : 0 ≤ K := by
    by_contra hneg
    have h1 : K * R ^ ((1:ℝ) + 1/82) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hneg)) (Real.rpow_nonneg hR0 _)
    linarith
  have hmain : C < K * C ^ (83/84 : ℝ) :=
    hC.trans_le (mul_le_mul_of_nonneg_left hR83 hK0)
  have hsplit : C = C ^ (84:ℝ)⁻¹ * C ^ (83/84 : ℝ) := by
    rw [← Real.rpow_add hCpos]; norm_num
  have hlt : C ^ (84:ℝ)⁻¹ < K := by
    have hpos : 0 < C ^ (83/84 : ℝ) := Real.rpow_pos_of_pos hCpos _
    have h2 : C ^ (84:ℝ)⁻¹ * C ^ (83/84 : ℝ) < K * C ^ (83/84 : ℝ) := by
      rw [← hsplit]; exact hmain
    exact lt_of_mul_lt_mul_right h2 hpos.le
  have hpow : C = (C ^ (84:ℝ)⁻¹) ^ (84:ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hCpos.le]; norm_num
  have hCK : C < K ^ 84 :=
    calc C = (C ^ (84:ℝ)⁻¹) ^ (84:ℕ) := hpow
      _ < K ^ 84 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hCpos.le _) (by norm_num)
  have hfin : ((z^r : ℕ) : ℝ) ≤ (⌈K ^ 84⌉₊ : ℝ) := by
    rw [hzr]; exact hCK.le.trans (Nat.le_ceil _)
  exact_mod_cast hfin

/-- **Fermat–Catalan, finiteness part, conditional on abc.** -/
theorem fermatCatalan_finite_of_abc (h : AbcHyp) : FCPowers.Finite := by
  obtain ⟨N, hN⟩ := bound_of_abc h
  refine ((Set.finite_Iic N).prod ((Set.finite_Iic N).prod (Set.finite_Iic N))).subset ?_
  rintro t ⟨x, y, z, p, q, r, hx, hy, hz, hp, hq, hr, hxy, hs, he, rfl⟩
  have hb := hN x y z p q r hx hy hz hp hq hr hxy hs he
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨by omega, by omega, hb⟩

/-- Sanity: `2^5 + 7^2 = 3^4`, with `1/5 + 1/2 + 1/4 < 1`. -/
theorem sanity_32_49_81 : ((32, 49, 81) : ℕ × ℕ × ℕ) ∈ FCPowers :=
  ⟨2, 7, 3, 5, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Sanity: `1^7 + 2^3 = 3^2`, with `1/7 + 1/3 + 1/2 = 41/42 < 1` (the extreme case). -/
theorem sanity_1_8_9 : ((1, 8, 9) : ℕ × ℕ × ℕ) ∈ FCPowers :=
  ⟨1, 2, 3, 7, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `AbcHyp` is, by definition, exactly the statement of OpenAI's
`abc.variants.lt_constant_mul` (`radical n` unfolds to `n.primeFactors.prod id`). -/
theorem abcHyp_iff_oai : AbcHyp ↔ ∀ ε : ℝ, 0 < ε → ∃ K, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (OAI.NumberTheory.ABC.radical <| a * b * c : ℝ) ^ (1 + ε) :=
  Iff.rfl

/-- `AbcHyp` holds, by OpenAI's machine-checked proof of *abc*. -/
theorem abcHyp_holds : AbcHyp := fun ε hε =>
  OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε

/-- **Fermat–Catalan, finiteness part**, unconditionally (from OpenAI's proof of *abc*). -/
theorem fermatCatalan_finite : FCPowers.Finite :=
  fermatCatalan_finite_of_abc abcHyp_holds

end G9Derived.FermatCatalan

/-- info: 'G9Derived.FermatCatalan.fermatCatalan_finite_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.FermatCatalan.fermatCatalan_finite_of_abc

/-- info: 'G9Derived.FermatCatalan.fermatCatalan_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.FermatCatalan.fermatCatalan_finite
