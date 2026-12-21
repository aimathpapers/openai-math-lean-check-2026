/-
Written by the checking session (not part of the repository under test).

Explicit versions of the abc finiteness theorems in `Check/Derived/*.lean`, using OpenAI's
*effective* abc (`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`):

  `∀ δ > 0, ∀ a b c, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →`
  `  (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)`,

where `cutoff δ = 3 ^ heightThreshold (eta δ)`, `heightThreshold η = 2 ^ (digitCount η) ^ 3`,
`digitCount η = 2 ^ (wittLength η) ^ 50`, `wittLength η = 2 ^ ⌈64000 / η⌉₊`,
`eta δ = δ / (1 + 2 δ)` (all in `OAI/NumberTheory/ABC/Effective/Statement.lean`).

Structure:
* `ExplicitAbcAt ε K` is abc at exponent `1 + ε` with the explicit multiplier `K : ℕ`, written with
  Mathlib notions only (radical = `primeFactors.prod id`), in the same form as OpenAI's
  statement (non-strict, `Nat.Coprime a b`).
* `…_of_explicit` / `…_bound_of_explicit`: Mathlib-only proofs (reusing Mathlib-only lemmas of the
  derived files) that `ExplicitAbcAt ε K` bounds every solution by an explicit function of `K`.
* `explicitAbcAt_cutoff`: OpenAI's theorem gives `ExplicitAbcAt δ (cutoff δ)`.
* `…_explicit`: every solution is below an explicit bound in terms of `cutoff δ` at a concrete
  `δ`; `…_explicit_numeral`: the same bound as a closed numeral expression (towers of powers),
  via `cutoff_eq` (the ceiling `⌈64000 / eta δ⌉₊` is evaluated; nothing else is).

The towers are never evaluated: the closed forms are obtained by rewriting only.
-/
import Mathlib
import OAI.NumberTheory.ABC.Effective.Main
import Check.Derived.Brocard
import Check.Derived.PowerfulTriples
import Check.Derived.ErdosWoods
import Check.Derived.FermatCatalan
import Check.Derived.Pillai
import Check.Derived.WeakHall

namespace G9Derived.ExplicitBounds

open Nat OAI.NumberTheory.ABC.Effective

/-! ### The explicit abc hypothesis (Mathlib only) and OpenAI's instance of it -/

/-- abc at exponent `1 + ε` with the explicit multiplier `K`, with Mathlib notions only. Same
shape as OpenAI's `explicit_abc_bound`. -/
def ExplicitAbcAt (ε : ℝ) (K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ (K : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

/-- OpenAI's effective abc: `ExplicitAbcAt δ (cutoff δ)` for every `δ > 0`. -/
theorem explicitAbcAt_cutoff (δ : ℝ) (hδ : 0 < δ) : ExplicitAbcAt δ (cutoff δ) :=
  fun a b c ha hb hadd hcop => explicit_abc_bound δ hδ a b c ha hb hadd hcop

/-! ### OpenAI's constant in closed form -/

lemma cutoff_pos (δ : ℝ) : 0 < cutoff δ := by unfold cutoff; positivity

/-- `cutoff δ = 3 ^ H ≤ 4 ^ H = 2 ^ (2 H)` with `H = heightThreshold (eta δ)`. -/
lemma cutoff_le_two_pow (δ : ℝ) : cutoff δ ≤ 2 ^ (2 * heightThreshold (eta δ)) := by
  unfold cutoff
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) _

/-- If `64000 / eta δ` is the natural number `N`, the height threshold is a closed tower. -/
theorem heightThreshold_eq {δ : ℝ} {N : ℕ} (h : (64000 : ℝ) / eta δ = N) :
    heightThreshold (eta δ) = 2 ^ (2 ^ (2 ^ N) ^ 50) ^ 3 := by
  unfold heightThreshold digitCount wittLength
  rw [h, Nat.ceil_natCast]

/-- If `64000 / eta δ` is the natural number `N`, `cutoff δ = 3 ^ 2 ^ (2 ^ (2 ^ N) ^ 50) ^ 3`. -/
theorem cutoff_eq {δ : ℝ} {N : ℕ} (h : (64000 : ℝ) / eta δ = N) :
    cutoff δ = 3 ^ 2 ^ (2 ^ (2 ^ N) ^ 50) ^ 3 := by
  unfold cutoff
  rw [heightThreshold_eq h]

/-- `δ = 1/2`: `eta = 1/4`, `64000 / eta = 256000`. -/
theorem heightThreshold_half : heightThreshold (eta (1 / 2)) = 2 ^ (2 ^ (2 ^ 256000) ^ 50) ^ 3 :=
  heightThreshold_eq (N := 256000) (by unfold eta; norm_num)

theorem cutoff_half : cutoff (1 / 2) = 3 ^ 2 ^ (2 ^ (2 ^ 256000) ^ 50) ^ 3 :=
  cutoff_eq (N := 256000) (by unfold eta; norm_num)

/-- The same constant is the value at `(1, 2)` of OpenAI's primitive recursive `threshold`
(OpenAI's `effective_abc.threshold_eq`). Computing it is infeasible. -/
theorem cutoff_half_eq_threshold : cutoff (1 / 2) = threshold 1 2 := by
  rw [effective_abc.threshold_eq 1 2 (by norm_num) (by norm_num)]
  congr 1
  norm_num

/-- `δ = 1/5`: `eta = 1/7`, `64000 / eta = 448000`. -/
theorem cutoff_fifth : cutoff (1 / 5) = 3 ^ 2 ^ (2 ^ (2 ^ 448000) ^ 50) ^ 3 :=
  cutoff_eq (N := 448000) (by unfold eta; norm_num)

/-- `δ = 1/6`: `eta = 1/8`, `64000 / eta = 512000`. -/
theorem cutoff_sixth : cutoff (1 / 6) = 3 ^ 2 ^ (2 ^ (2 ^ 512000) ^ 50) ^ 3 :=
  cutoff_eq (N := 512000) (by unfold eta; norm_num)

/-- `δ = 1/82`: `eta = 1/84`, `64000 / eta = 5376000`. -/
theorem cutoff_82 : cutoff (1 / 82) = 3 ^ 2 ^ (2 ^ (2 ^ 5376000) ^ 50) ^ 3 :=
  cutoff_eq (N := 5376000) (by unfold eta; norm_num)

/-- `δ = (1/4)/3 = 1/12`: `eta = 1/14`, `64000 / eta = 896000`. -/
theorem cutoff_twelfth : cutoff (1 / 4 / 3) = 3 ^ 2 ^ (2 ^ (2 ^ 896000) ^ 50) ^ 3 :=
  cutoff_eq (N := 896000) (by unfold eta; norm_num)

/-! ### Integer form of the explicit hypothesis (Mathlib only) -/

/-- `ExplicitAbcAt ε K` with `ε j = 1`, raised to the `j`-th power:
`c ^ j ≤ K ^ j * rad(abc) ^ (j + 1)`. -/
lemma explicit_nat {ε : ℝ} {K j : ℕ} (hεj : ε * j = 1) (h : ExplicitAbcAt ε K) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b) :
    c ^ j ≤ K ^ j * ((a * b * c).primeFactors.prod id) ^ (j + 1) := by
  have h1 := h a b c ha hb habc hcop
  set R : ℕ := (a * b * c).primeFactors.prod id with hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h2 : (c : ℝ) ^ j ≤ ((K : ℝ) * (R : ℝ) ^ (1 + ε)) ^ j :=
    pow_le_pow_left₀ (Nat.cast_nonneg c) h1 j
  have hpow : ((R : ℝ) ^ (1 + ε)) ^ j = (R : ℝ) ^ (j + 1) := by
    rw [← Real.rpow_mul_natCast hR0, show (1 + ε) * (j : ℝ) = ((j + 1 : ℕ) : ℝ) by
      push_cast; linear_combination hεj, Real.rpow_natCast]
  rw [mul_pow, hpow] at h2
  exact_mod_cast h2

/-! ### Brocard: `n ! + 1 = m ^ 2` -/

lemma pow_le_factorial (M j : ℕ) : (M + 1) ^ j ≤ (M + j) ! :=
  le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos M)) Nat.factorial_mul_pow_le_factorial

/-- Mathlib only: if `K ≤ 2 ^ L` and abc holds at `ε = 1/2` with multiplier `K`, every solution
of `n ! + 1 = m ^ 2` has `n < 4 L + 106483`.  (`n ! < m ^ 2 ≤ K ^ 4 4096 ^ n`, and
`n ! ≥ 8192 ^ (n - 8191)`.) -/
theorem brocard_bound_of_explicit {K L : ℕ} (hKL : K ≤ 2 ^ L) (h : ExplicitAbcAt (1 / 2) K)
    {n m : ℕ} (hm : n ! + 1 = m ^ 2) : n < 4 * L + 106483 := by
  rcases Nat.lt_or_ge n 8191 with hn | hn
  · omega
  obtain ⟨j, hnj⟩ : ∃ j, 8191 + j = n := ⟨n - 8191, by omega⟩
  have hfpos : 0 < n ! := Nat.factorial_pos n
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm; simp at hm
    · exact h0
  have habc := explicit_nat (j := 2) (by norm_num) h one_pos hfpos
    (show 1 + n ! = m ^ 2 by omega) (Nat.coprime_one_left _)
  set R := (1 * n ! * m ^ 2).primeFactors.prod id with hR
  have h4 : (4 : ℕ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hRle : R ≤ (2 ^ n) ^ 2 * m := by
    rw [hR, one_mul, ← h4]
    calc (n ! * m ^ 2).primeFactors.prod id
        ≤ (n !).primeFactors.prod id * (m ^ 2).primeFactors.prod id :=
          Brocard.rad_mul_le hfpos.ne' (pow_ne_zero 2 hm0.ne')
      _ ≤ 4 ^ n * m := by
          rw [Brocard.rad_pow m two_ne_zero]
          exact Nat.mul_le_mul (Brocard.rad_factorial_le n) (Brocard.rad_le hm0.ne')
  have hmK : m ≤ K ^ 2 * (2 ^ n) ^ 6 := by
    have h1 : m * m ^ 3 ≤ (K ^ 2 * (2 ^ n) ^ 6) * m ^ 3 :=
      calc m * m ^ 3 = (m ^ 2) ^ 2 := by ring
        _ ≤ K ^ 2 * R ^ 3 := habc
        _ ≤ K ^ 2 * ((2 ^ n) ^ 2 * m) ^ 3 := by gcongr
        _ = (K ^ 2 * (2 ^ n) ^ 6) * m ^ 3 := by ring
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos hm0 3)
  have hfac_lt : n ! < K ^ 4 * (2 ^ n) ^ 12 :=
    calc n ! < n ! + 1 := Nat.lt_succ_self _
      _ = m ^ 2 := hm
      _ ≤ (K ^ 2 * (2 ^ n) ^ 6) ^ 2 := Nat.pow_le_pow_left hmK 2
      _ = K ^ 4 * (2 ^ n) ^ 12 := by ring
  have hfac : 2 ^ (13 * j) ≤ n ! := by
    have := pow_le_factorial 8191 j
    rw [hnj, show (8191 + 1 : ℕ) = 2 ^ 13 by norm_num, ← pow_mul] at this
    exact this
  have hlt : 2 ^ (13 * j) < 2 ^ (4 * L + 12 * n) :=
    calc 2 ^ (13 * j) ≤ n ! := hfac
      _ < K ^ 4 * (2 ^ n) ^ 12 := hfac_lt
      _ ≤ (2 ^ L) ^ 4 * (2 ^ n) ^ 12 := by gcongr
      _ = 2 ^ (4 * L + 12 * n) := by rw [pow_add, pow_mul', pow_mul']
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt
  omega

/-- **Brocard, explicit**: every solution of `n ! + 1 = m ^ 2` has
`n < 8 * heightThreshold (eta (1/2)) + 106483` (OpenAI's height threshold at `δ = 1/2`). -/
theorem brocard_explicit {n m : ℕ} (hm : n ! + 1 = m ^ 2) :
    n < 8 * heightThreshold (eta (1 / 2)) + 106483 := by
  have := brocard_bound_of_explicit (cutoff_le_two_pow (1 / 2))
    (explicitAbcAt_cutoff (1 / 2) (by norm_num)) hm
  omega

/-- **Brocard, explicit numeral**: `n < 8 * 2 ^ (2 ^ (2 ^ 256000) ^ 50) ^ 3 + 106483`. -/
theorem brocard_explicit_numeral {n m : ℕ} (hm : n ! + 1 = m ^ 2) :
    n < 8 * 2 ^ (2 ^ (2 ^ 256000) ^ 50) ^ 3 + 106483 := by
  have := brocard_explicit hm
  rwa [heightThreshold_half] at this

/-! ### Three consecutive powerful numbers -/

/-- Mathlib only: under abc at `ε = 1/5` with multiplier `K`, if `n, n+1, n+2` are powerful then
`n + 1 ≤ K ^ 5`. -/
theorem powerful_bound_of_explicit {K : ℕ} (h : ExplicitAbcAt (1 / 5) K) {n : ℕ}
    (h0 : PowerfulTriples.Powerful n) (h1 : PowerfulTriples.Powerful (n + 1))
    (h2 : PowerfulTriples.Powerful (n + 2)) : n + 1 ≤ K ^ 5 := by
  have hn0 : 0 < n := h0.1
  have habc := explicit_nat (j := 5) (by norm_num) h one_pos (Nat.mul_pos hn0 (by omega))
    (show 1 + n * (n + 2) = (n + 1) ^ 2 by ring) (Nat.coprime_one_left _)
  set R := (1 * (n * (n + 2)) * (n + 1) ^ 2).primeFactors.prod id with hR
  set r0 := n.primeFactors.prod id
  set r1 := (n + 1).primeFactors.prod id
  set r2 := (n + 2).primeFactors.prod id
  have hRle : R ≤ r0 * r2 * r1 := by
    rw [hR, one_mul]
    calc (n * (n + 2) * (n + 1) ^ 2).primeFactors.prod id
        ≤ (n * (n + 2)).primeFactors.prod id * ((n + 1) ^ 2).primeFactors.prod id :=
          PowerfulTriples.rad_mul_le (by positivity) (by positivity)
      _ ≤ r0 * r2 * r1 := by
          rw [PowerfulTriples.rad_pow (n + 1) two_ne_zero]
          exact Nat.mul_le_mul_right _ (PowerfulTriples.rad_mul_le (by positivity) (by positivity))
  have hR2 : R ^ 2 ≤ (n + 1) ^ 3 := by
    calc R ^ 2 ≤ (r0 * r2 * r1) ^ 2 := Nat.pow_le_pow_left hRle 2
      _ = r0 ^ 2 * r2 ^ 2 * r1 ^ 2 := by ring
      _ ≤ n * (n + 2) * (n + 1) := by
          gcongr
          · exact PowerfulTriples.rad_sq_le_of_powerful h0
          · exact PowerfulTriples.rad_sq_le_of_powerful h2
          · exact PowerfulTriples.rad_sq_le_of_powerful h1
      _ ≤ (n + 1) ^ 3 := by nlinarith
  have h7 : (n + 1) * (n + 1) ^ 9 ≤ K ^ 5 * (n + 1) ^ 9 :=
    calc (n + 1) * (n + 1) ^ 9 = ((n + 1) ^ 2) ^ 5 := by ring
      _ ≤ K ^ 5 * R ^ 6 := habc
      _ = K ^ 5 * (R ^ 2) ^ 3 := by ring
      _ ≤ K ^ 5 * ((n + 1) ^ 3) ^ 3 := by gcongr
      _ = K ^ 5 * (n + 1) ^ 9 := by ring
  exact Nat.le_of_mul_le_mul_right h7 (by positivity)

/-- **Three consecutive powerful numbers, explicit**: if `n, n+1, n+2` are all powerful then
`n < cutoff (1/5) ^ 5`. -/
theorem powerful_triples_explicit {n : ℕ} (h0 : PowerfulTriples.Powerful n)
    (h1 : PowerfulTriples.Powerful (n + 1)) (h2 : PowerfulTriples.Powerful (n + 2)) :
    n < cutoff (1 / 5) ^ 5 := by
  have := powerful_bound_of_explicit (explicitAbcAt_cutoff (1 / 5) (by norm_num)) h0 h1 h2
  omega

/-- **Three consecutive powerful numbers, explicit numeral**. -/
theorem powerful_triples_explicit_numeral {n : ℕ} (h0 : PowerfulTriples.Powerful n)
    (h1 : PowerfulTriples.Powerful (n + 1)) (h2 : PowerfulTriples.Powerful (n + 2)) :
    n < (3 ^ 2 ^ (2 ^ (2 ^ 448000) ^ 50) ^ 3) ^ 5 := by
  have := powerful_triples_explicit h0 h1 h2
  rwa [cutoff_fifth] at this

/-! ### Erdős–Woods with three terms -/

/-- Mathlib only: under abc at `ε = 1/2` with multiplier `K`, if `x < y` and
`rad (x + i) = rad (y + i)` for `i ≤ 2`, then `y + 1 ≤ K ^ 2`. -/
theorem erdosWoods_bound_of_explicit {K : ℕ} (h : ExplicitAbcAt (1 / 2) K) {x y : ℕ}
    (hxy : x < y) (hrad : ∀ i ≤ 2, ErdosWoodsThree.rad (x + i) = ErdosWoodsThree.rad (y + i)) :
    y + 1 ≤ K ^ 2 := by
  have hy0 : 0 < y := by omega
  have habc := explicit_nat (j := 2) (by norm_num) h one_pos (Nat.mul_pos hy0 (by omega))
    (show 1 + y * (y + 2) = (y + 1) ^ 2 by ring) (Nat.coprime_one_left _)
  set R := (1 * (y * (y + 2)) * (y + 1) ^ 2).primeFactors.prod id with hR
  have hRle : R ≤ y + 1 :=
    ((Nat.le_of_dvd (by omega) (ErdosWoodsThree.rad_dvd_sub hy0 hrad)).trans
      (Nat.sub_le y x)).trans (Nat.le_succ y)
  have h1 : (y + 1) * (y + 1) ^ 3 ≤ K ^ 2 * (y + 1) ^ 3 :=
    calc (y + 1) * (y + 1) ^ 3 = ((y + 1) ^ 2) ^ 2 := by ring
      _ ≤ K ^ 2 * R ^ 3 := habc
      _ ≤ K ^ 2 * (y + 1) ^ 3 := by gcongr
  exact Nat.le_of_mul_le_mul_right h1 (by positivity)

/-- **Erdős–Woods (three terms), explicit**: if `x < y` and `rad (x + i) = rad (y + i)` for
`i = 0, 1, 2`, then `x < y < cutoff (1/2) ^ 2`. -/
theorem erdosWoods_three_explicit {x y : ℕ} (hxy : x < y)
    (hrad : ∀ i ≤ 2, ErdosWoodsThree.rad (x + i) = ErdosWoodsThree.rad (y + i)) :
    x < cutoff (1 / 2) ^ 2 ∧ y < cutoff (1 / 2) ^ 2 := by
  have := erdosWoods_bound_of_explicit (explicitAbcAt_cutoff (1 / 2) (by norm_num)) hxy hrad
  set B := cutoff (1 / 2) ^ 2
  omega

/-- **Erdős–Woods (three terms), explicit numeral**. -/
theorem erdosWoods_three_explicit_numeral {x y : ℕ} (hxy : x < y)
    (hrad : ∀ i ≤ 2, ErdosWoodsThree.rad (x + i) = ErdosWoodsThree.rad (y + i)) :
    x < (3 ^ 2 ^ (2 ^ (2 ^ 256000) ^ 50) ^ 3) ^ 2 ∧ y < (3 ^ 2 ^ (2 ^ (2 ^ 256000) ^ 50) ^ 3) ^ 2 := by
  have := erdosWoods_three_explicit hxy hrad
  rwa [cutoff_half] at this

/-! ### Fermat–Catalan -/

/-- Mathlib only: under abc at `ε = 1/82` with multiplier `K`, every Fermat–Catalan solution
(`x ^ p + y ^ q = z ^ r`, `x, y` coprime, `1/p + 1/q + 1/r < 1`) has `z ^ r ≤ K ^ 84`.
(`rad ≤ x y z`, `(x y z) ^ 42 ≤ (z ^ r) ^ 41`, `(z ^ r) ^ 82 ≤ K ^ 82 rad ^ 83`.) -/
theorem fermatCatalan_bound_of_explicit {K : ℕ} (h : ExplicitAbcAt (1 / 82) K)
    {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hxy : Nat.Coprime x y) (hs : (1 : ℚ) / p + 1 / q + 1 / r < 1)
    (he : x ^ p + y ^ q = z ^ r) : z ^ r ≤ K ^ 84 := by
  have habc := explicit_nat (j := 82) (by norm_num) h (pow_pos hx p) (pow_pos hy q) he
    (Nat.Coprime.pow p q hxy)
  have hRle := FermatCatalan.rad_le hx hy hz hp hq hr
  set R := (x ^ p * y ^ q * z ^ r).primeFactors.prod id with hR
  have hxp : x ^ p ≤ z ^ r := by rw [← he]; exact Nat.le_add_right _ _
  have hyq : y ^ q ≤ z ^ r := by rw [← he]; exact Nat.le_add_left _ _
  have hC0 : 0 < z ^ r := pow_pos hz r
  have hpqr : p * q * r ≠ 0 := (Nat.mul_pos (Nat.mul_pos hp hq) hr).ne'
  have hk := FermatCatalan.key_nat p q r hp hq hr (FermatCatalan.clear_hyp p q r hp hq hr hs)
  have hxyz : (x * y * z) ^ 42 ≤ (z ^ r) ^ 41 := by
    have key : ((x * y * z) ^ 42) ^ (p * q * r) ≤ ((z ^ r) ^ 41) ^ (p * q * r) :=
      calc ((x * y * z) ^ 42) ^ (p * q * r)
          = (x ^ p) ^ (42 * q * r) * (y ^ q) ^ (42 * p * r) * (z ^ r) ^ (42 * p * q) := by ring
        _ ≤ (z ^ r) ^ (42 * q * r) * (z ^ r) ^ (42 * p * r) * (z ^ r) ^ (42 * p * q) := by
          gcongr
        _ = (z ^ r) ^ (42 * (q * r + p * r + p * q)) := by ring
        _ ≤ (z ^ r) ^ (41 * (p * q * r)) := Nat.pow_le_pow_right hC0 hk
        _ = ((z ^ r) ^ 41) ^ (p * q * r) := by ring
    exact (Nat.pow_le_pow_iff_left hpqr).1 key
  have hmain : (z ^ r) ^ 41 * (z ^ r) ^ 3403 ≤ (K ^ 84) ^ 41 * (z ^ r) ^ 3403 :=
    calc (z ^ r) ^ 41 * (z ^ r) ^ 3403 = ((z ^ r) ^ 82) ^ 42 := by ring
      _ ≤ (K ^ 82 * R ^ 83) ^ 42 := Nat.pow_le_pow_left habc 42
      _ = K ^ 3444 * (R ^ 42) ^ 83 := by ring
      _ ≤ K ^ 3444 * ((x * y * z) ^ 42) ^ 83 := by gcongr
      _ ≤ K ^ 3444 * ((z ^ r) ^ 41) ^ 83 := by gcongr
      _ = (K ^ 84) ^ 41 * (z ^ r) ^ 3403 := by ring
  have h41 : (z ^ r) ^ 41 ≤ (K ^ 84) ^ 41 :=
    Nat.le_of_mul_le_mul_right hmain (pow_pos hC0 3403)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h41

/-- **Fermat–Catalan, explicit**: every solution of `x ^ p + y ^ q = z ^ r` with `x, y, z, p, q, r`
positive, `x, y` coprime and `1/p + 1/q + 1/r < 1` has all three powers at most
`cutoff (1/82) ^ 84`. -/
theorem fermatCatalan_explicit {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hxy : Nat.Coprime x y)
    (hs : (1 : ℚ) / p + 1 / q + 1 / r < 1) (he : x ^ p + y ^ q = z ^ r) :
    x ^ p ≤ cutoff (1 / 82) ^ 84 ∧ y ^ q ≤ cutoff (1 / 82) ^ 84 ∧ z ^ r ≤ cutoff (1 / 82) ^ 84 := by
  have hb := fermatCatalan_bound_of_explicit (explicitAbcAt_cutoff (1 / 82) (by norm_num))
    hx hy hz hp hq hr hxy hs he
  set B := cutoff (1 / 82) ^ 84
  omega

/-- The set `FCPowers` of `Check/Derived/FermatCatalan.lean` lies in an explicit box. -/
theorem fcPowers_subset_box :
    FermatCatalan.FCPowers ⊆ Set.Iic (cutoff (1 / 82) ^ 84) ×ˢ
      (Set.Iic (cutoff (1 / 82) ^ 84) ×ˢ Set.Iic (cutoff (1 / 82) ^ 84)) := by
  rintro t ⟨x, y, z, p, q, r, hx, hy, hz, hp, hq, hr, hxy, hs, he, rfl⟩
  obtain ⟨h1, h2, h3⟩ := fermatCatalan_explicit hx hy hz hp hq hr hxy hs he
  exact ⟨h1, h2, h3⟩

/-- **Fermat–Catalan, explicit numeral**. -/
theorem fermatCatalan_explicit_numeral {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hxy : Nat.Coprime x y)
    (hs : (1 : ℚ) / p + 1 / q + 1 / r < 1) (he : x ^ p + y ^ q = z ^ r) :
    z ^ r ≤ (3 ^ 2 ^ (2 ^ (2 ^ 5376000) ^ 50) ^ 3) ^ 84 := by
  have := (fermatCatalan_explicit hx hy hz hp hq hr hxy hs he).2.2
  rwa [cutoff_82] at this

/-! ### Pillai: `b ^ y = a ^ x + k` -/

/-- Mathlib only: under abc at `ε = 1/6` with multiplier `K`, every solution of
`b ^ y = a ^ x + k` with `a, b, x, y ≥ 2` has `b ^ y ≤ K ^ 36 * k ^ 78 + k ^ 2`. -/
theorem pillai_bound_of_explicit {K : ℕ} (h : ExplicitAbcAt (1 / 6) K) {k a b x y : ℕ}
    (hk : 0 < k) (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (he : b ^ y = a ^ x + k) : b ^ y ≤ K ^ 36 * k ^ 78 + k ^ 2 := by
  by_cases h22 : x = 2 ∧ y = 2
  · -- `b ^ 2 = a ^ 2 + k`: then `b = a + d` with `d ≥ 1` and `k = d (2 a + d) ≥ b`
    obtain ⟨rfl, rfl⟩ := h22
    have hab : a < b := by
      by_contra hc
      have : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (not_lt.1 hc) 2
      omega
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have hbk : a + d ≤ k := by nlinarith
    exact (Nat.pow_le_pow_left hbk 2).trans (Nat.le_add_left _ _)
  · have hax : a ^ x ≤ b ^ y := he ▸ Nat.le_add_right _ _
    obtain ⟨g, A, B, hg0, hAB, hA, hB⟩ :=
      Nat.exists_coprime' (Nat.gcd_pos_of_pos_right (a ^ x) hk)
    have hA0 : 0 < A := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at hA; exact absurd hA (by positivity)
    have hB0 : 0 < B := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at hB; omega
    have hgk : g ≤ k := by rw [hB]; nlinarith
    have hNC : b ^ y = (A + B) * g := by rw [he, hA, hB]; ring
    have hC6 := explicit_nat (j := 6) (by norm_num) h hA0 hB0 rfl hAB
    have hR := PillaiEq.rad_le_of_dvd (by omega : 0 < a) (by omega : 0 < b) hk ⟨g, hA⟩ ⟨g, hB⟩
      ⟨g, hNC⟩
    set R := (A * B * (A + B)).primeFactors.prod id
    set N := b ^ y with hN
    have hN6 : N ^ 6 ≤ K ^ 6 * (a * b) ^ 7 * k ^ 13 :=
      calc N ^ 6 = (A + B) ^ 6 * g ^ 6 := by rw [hNC, mul_pow]
        _ ≤ K ^ 6 * R ^ 7 * g ^ 6 := Nat.mul_le_mul_right _ hC6
        _ ≤ K ^ 6 * (a * k * b) ^ 7 * k ^ 6 := by gcongr
        _ = K ^ 6 * (a * b) ^ 7 * k ^ 13 := by ring
    -- `(x, y) ≠ (2, 2)` gives `1/x + 1/y ≤ 5/6`, hence `(a b) ^ 6 ≤ N ^ 5`
    have hxy : 6 * (x + y) ≤ 5 * (x * y) := by
      rcases not_and_or.1 h22 with h3 | h3
      · have : 3 ≤ x := by omega
        nlinarith
      · have : 3 ≤ y := by omega
        nlinarith
    have hN1 : 0 < N := pow_pos (by omega) y
    have key : ((a * b) ^ 6) ^ (x * y) ≤ (N ^ 5) ^ (x * y) :=
      calc ((a * b) ^ 6) ^ (x * y) = (a ^ x) ^ (6 * y) * N ^ (6 * x) := by rw [hN]; ring
        _ ≤ N ^ (6 * y) * N ^ (6 * x) := Nat.mul_le_mul (Nat.pow_le_pow_left hax _) le_rfl
        _ = N ^ (6 * (x + y)) := by ring
        _ ≤ N ^ (5 * (x * y)) := Nat.pow_le_pow_right hN1 hxy
        _ = (N ^ 5) ^ (x * y) := by ring
    have hab6 : (a * b) ^ 6 ≤ N ^ 5 :=
      (Nat.pow_le_pow_iff_left (mul_ne_zero (by omega) (by omega))).1 key
    have h36 : N * N ^ 35 ≤ (K ^ 36 * k ^ 78) * N ^ 35 :=
      calc N * N ^ 35 = (N ^ 6) ^ 6 := by ring
        _ ≤ (K ^ 6 * (a * b) ^ 7 * k ^ 13) ^ 6 := Nat.pow_le_pow_left hN6 6
        _ = (K ^ 36 * k ^ 78) * ((a * b) ^ 6) ^ 7 := by ring
        _ ≤ (K ^ 36 * k ^ 78) * (N ^ 5) ^ 7 := by gcongr
        _ = (K ^ 36 * k ^ 78) * N ^ 35 := by ring
    exact (Nat.le_of_mul_le_mul_right h36 (pow_pos hN1 35)).trans (Nat.le_add_right _ _)

/-- **Pillai, explicit**: for `k ≥ 1`, every solution of `b ^ y = a ^ x + k` with
`a, b, x, y ≥ 2` has `a, b, x, y ≤ cutoff (1/6) ^ 36 * k ^ 78 + k ^ 2`. -/
theorem pillai_explicit {k a b x y : ℕ} (hk : 0 < k) (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : 2 ≤ x)
    (hy : 2 ≤ y) (he : b ^ y = a ^ x + k) :
    a ≤ cutoff (1 / 6) ^ 36 * k ^ 78 + k ^ 2 ∧ b ≤ cutoff (1 / 6) ^ 36 * k ^ 78 + k ^ 2 ∧
      x ≤ cutoff (1 / 6) ^ 36 * k ^ 78 + k ^ 2 ∧ y ≤ cutoff (1 / 6) ^ 36 * k ^ 78 + k ^ 2 := by
  have hN := pillai_bound_of_explicit (explicitAbcAt_cutoff (1 / 6) (by norm_num)) hk ha hb hx hy he
  set T := cutoff (1 / 6) ^ 36 * k ^ 78 + k ^ 2
  have hax : a ^ x ≤ b ^ y := he ▸ Nat.le_add_right _ _
  have h1 : a ≤ a ^ x := Nat.le_self_pow (by omega) a
  have h2 : b ≤ b ^ y := Nat.le_self_pow (by omega) b
  have h3 : x < a ^ x := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left ha x)
  have h4 : y < b ^ y := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb y)
  omega

/-- **Pillai, explicit numeral**. -/
theorem pillai_explicit_numeral {k a b x y : ℕ} (hk : 0 < k) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (he : b ^ y = a ^ x + k) :
    b ^ y ≤ (3 ^ 2 ^ (2 ^ (2 ^ 512000) ^ 50) ^ 3) ^ 36 * k ^ 78 + k ^ 2 := by
  have := pillai_bound_of_explicit (explicitAbcAt_cutoff (1 / 6) (by norm_num)) hk ha hb hx hy he
  rwa [cutoff_sixth] at this

/-! ### Weak Hall: `|x ^ 3 - y ^ 2| ≥ c(ε) x ^ (1/2 - ε)` -/

/-- `HallWeak.real_core` with a non-strict hypothesis and conclusion (Mathlib only). -/
lemma real_core_le {ε e L X Y k : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2)
    (hexp : (1 / 2 - ε) * e ≤ 3 - 5 * e / 2) (hL : 1 ≤ L) (hX1 : 1 ≤ X) (hY0 : 0 ≤ Y)
    (hk1 : 1 ≤ k) (hY : Y ^ 2 ≤ 2 * X ^ 3) (H : X ^ 3 ≤ L * (X * Y * k) ^ e) :
    X ^ (1 / 2 - ε) ≤ 2 * L * k := by
  have he0 : 0 < e := by linarith
  have hX0 : 0 < X := by linarith
  have hk0 : 0 < k := by linarith
  have hL0 : 0 < L := by linarith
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
  have hXYk : (X * Y * k) ^ e = X ^ e * Y ^ e * k ^ e := by
    rw [Real.mul_rpow (mul_nonneg hX0.le hY0) hk0.le, Real.mul_rpow hX0.le hY0]
  have h5 : X ^ 3 ≤ (2 * L * k ^ e) * X ^ (5 * e / 2) :=
    calc X ^ 3 ≤ L * (X * Y * k) ^ e := H
      _ = L * (X ^ e * Y ^ e * k ^ e) := by rw [hXYk]
      _ ≤ L * (X ^ e * (2 * X ^ (3 * (e / 2))) * k ^ e) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hYe (Real.rpow_nonneg hX0.le _))
            (Real.rpow_nonneg hk0.le _)) hL0.le
      _ = (2 * L * k ^ e) * (X ^ e * X ^ (3 * (e / 2))) := by ring
      _ = (2 * L * k ^ e) * X ^ (5 * e / 2) := by
          rw [← Real.rpow_add hX0, show e + 3 * (e / 2) = 5 * e / 2 by ring]
  have h6 : X ^ (3 - 5 * e / 2) ≤ 2 * L * k ^ e := by
    have hpos : 0 < X ^ (5 * e / 2) := Real.rpow_pos_of_pos hX0 _
    have hsplit : X ^ (3 - 5 * e / 2) * X ^ (5 * e / 2) = X ^ 3 := by
      rw [← Real.rpow_add hX0, show (3 : ℝ) - 5 * e / 2 + 5 * e / 2 = ((3 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast]
    have : X ^ (3 - 5 * e / 2) * X ^ (5 * e / 2) ≤ (2 * L * k ^ e) * X ^ (5 * e / 2) := by
      rw [hsplit]; exact h5
    exact le_of_mul_le_mul_right this hpos
  have h7 : (X ^ (1 / 2 - ε)) ^ e ≤ (2 * L * k) ^ e :=
    calc (X ^ (1 / 2 - ε)) ^ e = X ^ ((1 / 2 - ε) * e) := (Real.rpow_mul hX0.le _ _).symm
      _ ≤ X ^ (3 - 5 * e / 2) := Real.rpow_le_rpow_of_exponent_le hX1 hexp
      _ ≤ 2 * L * k ^ e := h6
      _ ≤ (2 * L) ^ e * k ^ e :=
          mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le (by linarith) he1)
            (Real.rpow_nonneg hk0.le _)
      _ = (2 * L * k) ^ e := (Real.mul_rpow (by linarith) hk0.le).symm
  exact (Real.rpow_le_rpow_iff (Real.rpow_nonneg hX0.le _) (mul_nonneg (by linarith) hk0.le)
    he0).1 h7

/-- Mathlib only: under abc at exponent `1 + ε/3` with multiplier `K ≥ 1`, the constant
`c = 1 / (2 K)` works in the weak Hall inequality. -/
theorem weakHall_of_explicit {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 0 < K)
    (h : ExplicitAbcAt (ε / 3) K) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : Nat.Coprime x y)
    (hne : x ^ 3 ≠ y ^ 2) :
    1 / (2 * (K : ℝ)) * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ ((|(x : ℤ) ^ 3 - (y : ℤ) ^ 2| : ℤ) : ℝ) := by
  have hL1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2L : 0 < 2 * (K : ℝ) := by linarith
  have hX1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  by_cases hε2 : 1 / 2 ≤ ε
  · -- trivial range: `c x ^ (1/2 - ε) ≤ 1 ≤ |x ^ 3 - y ^ 2|`
    have h1 : (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have hd : (x : ℤ) ^ 3 - (y : ℤ) ^ 2 ≠ 0 := by
      intro h0
      apply hne
      have : ((x ^ 3 : ℕ) : ℤ) = ((y ^ 2 : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ ((|(x : ℤ) ^ 3 - (y : ℤ) ^ 2| : ℤ) : ℝ) := by
      exact_mod_cast Int.one_le_abs hd
    have hc : 1 / (2 * (K : ℝ)) ≤ 1 := by
      rw [div_le_one₀ h2L]; linarith
    calc 1 / (2 * (K : ℝ)) * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ 1 * 1 :=
          mul_le_mul hc h1 (Real.rpow_nonneg (by linarith) _) (by norm_num)
      _ ≤ _ := by linarith
  replace hε2 : ε < 1 / 2 := lt_of_not_ge hε2
  have he1 : (1 : ℝ) ≤ 1 + ε / 3 := by linarith
  have he2 : 1 + ε / 3 ≤ (2 : ℝ) := by linarith
  have hexp : (1 / 2 - ε) * (1 + ε / 3) ≤ 3 - 5 * (1 + ε / 3) / 2 := by nlinarith [sq_nonneg ε]
  have hY0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  -- it suffices to show `x ^ (1/2 - ε) ≤ 2 K k` with `k = |x ^ 3 - y ^ 2|`
  suffices hmain : ∃ k : ℕ, ((|(x : ℤ) ^ 3 - (y : ℤ) ^ 2| : ℤ) : ℝ) = k ∧
      (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ 2 * (K : ℝ) * k by
    obtain ⟨k, hk, hle⟩ := hmain
    rw [hk]
    calc 1 / (2 * (K : ℝ)) * (x : ℝ) ^ ((1 : ℝ) / 2 - ε)
        ≤ 1 / (2 * (K : ℝ)) * (2 * (K : ℝ) * k) :=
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
    · -- `x ^ (1/2 - ε) ≤ x ≤ x ^ 3 ≤ k ≤ 2 K k`
      have h1 : (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ x := Real.rpow_le_self_of_one_le hX1 (by linarith)
      have h2 : (x : ℝ) ≤ (x : ℝ) ^ 3 := le_self_pow₀ hX1 (by norm_num)
      have h3 : (x : ℝ) ^ 3 ≤ k := by exact_mod_cast hkx
      have h4 : (k : ℝ) ≤ 2 * (K : ℝ) * k := le_mul_of_one_le_left (by linarith) (by linarith)
      linarith
    · replace hkx : k < x ^ 3 := lt_of_not_ge hkx
      have hcop : Nat.Coprime (x ^ 3) k := by
        have : Nat.Coprime (x ^ 3) (y ^ 2) := Nat.Coprime.pow 3 2 hxy
        rw [hk] at this
        exact Nat.coprime_self_add_right.1 this
      have habc := h (x ^ 3) k (y ^ 2) (pow_pos hx 3) hk0 hk.symm hcop
      have hRle : (x ^ 3 * k * y ^ 2).primeFactors.prod id ≤ x * k * y :=
        HallWeak.rad_bound (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
      have hR0 : (0 : ℝ) ≤ (((x ^ 3 * k * y ^ 2).primeFactors.prod id : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      have hRle' : (((x ^ 3 * k * y ^ 2).primeFactors.prod id : ℕ) : ℝ) ≤ (x : ℝ) * y * k := by
        calc (((x ^ 3 * k * y ^ 2).primeFactors.prod id : ℕ) : ℝ) ≤ ((x * k * y : ℕ) : ℝ) := by
              exact_mod_cast hRle
          _ = (x : ℝ) * y * k := by push_cast; ring
      have hxy3 : ((x : ℝ)) ^ 3 ≤ (y : ℝ) ^ 2 := by exact_mod_cast hlt.le
      have H : (x : ℝ) ^ 3 ≤ (K : ℝ) * ((x : ℝ) * y * k) ^ (1 + ε / 3) :=
        calc (x : ℝ) ^ 3 ≤ (y : ℝ) ^ 2 := hxy3
          _ = ((y ^ 2 : ℕ) : ℝ) := (Nat.cast_pow y 2).symm
          _ ≤ (K : ℝ) * (((x ^ 3 * k * y ^ 2).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε / 3) :=
              habc
          _ ≤ (K : ℝ) * ((x : ℝ) * y * k) ^ (1 + ε / 3) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR0 hRle' (by linarith)) (by linarith)
      have hY : (y : ℝ) ^ 2 ≤ 2 * (x : ℝ) ^ 3 := by
        have : y ^ 2 ≤ 2 * x ^ 3 := by omega
        exact_mod_cast this
      exact real_core_le he1 he2 hexp hL1 hX1 hY0 hk1 hY H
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
    have habc := h (y ^ 2) k (x ^ 3) (pow_pos hy 2) hk0 hk.symm hcop
    have hRle : (y ^ 2 * k * x ^ 3).primeFactors.prod id ≤ y * k * x :=
      HallWeak.rad_bound (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    have hR0 : (0 : ℝ) ≤ (((y ^ 2 * k * x ^ 3).primeFactors.prod id : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hRle' : (((y ^ 2 * k * x ^ 3).primeFactors.prod id : ℕ) : ℝ) ≤ (x : ℝ) * y * k := by
      calc (((y ^ 2 * k * x ^ 3).primeFactors.prod id : ℕ) : ℝ) ≤ ((y * k * x : ℕ) : ℝ) := by
            exact_mod_cast hRle
        _ = (x : ℝ) * y * k := by push_cast; ring
    have H : (x : ℝ) ^ 3 ≤ (K : ℝ) * ((x : ℝ) * y * k) ^ (1 + ε / 3) :=
      calc (x : ℝ) ^ 3 = ((x ^ 3 : ℕ) : ℝ) := (Nat.cast_pow x 3).symm
        _ ≤ (K : ℝ) * (((y ^ 2 * k * x ^ 3).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε / 3) := habc
        _ ≤ (K : ℝ) * ((x : ℝ) * y * k) ^ (1 + ε / 3) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR0 hRle' (by linarith)) (by linarith)
    have hY : (y : ℝ) ^ 2 ≤ 2 * (x : ℝ) ^ 3 := by
      have : y ^ 2 ≤ 2 * x ^ 3 := by omega
      exact_mod_cast this
    exact real_core_le he1 he2 hexp hL1 hX1 hY0 hk1 hY H

/-- **Weak Hall, explicit**: for every `ε > 0` and coprime positive `x, y` with `x ^ 3 ≠ y ^ 2`,
`c(ε) * x ^ (1/2 - ε) ≤ |x ^ 3 - y ^ 2|` with `c(ε) = 1 / (2 * cutoff (ε / 3))`. -/
theorem weakHall_explicit {ε : ℝ} (hε : 0 < ε) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : Nat.Coprime x y) (hne : x ^ 3 ≠ y ^ 2) :
    1 / (2 * (cutoff (ε / 3) : ℝ)) * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤
      ((|(x : ℤ) ^ 3 - (y : ℤ) ^ 2| : ℤ) : ℝ) :=
  weakHall_of_explicit hε (cutoff_pos _) (explicitAbcAt_cutoff _ (by positivity)) hx hy hxy hne

/-- **Weak Hall, explicit numeral at `ε = 1/4`**: `c(1/4) = 1 / (2 * 3 ^ 2 ^ (2 ^ (2 ^ 896000) ^ 50) ^ 3)`. -/
theorem weakHall_quarter_numeral {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : Nat.Coprime x y)
    (hne : x ^ 3 ≠ y ^ 2) :
    1 / (2 * ((3 ^ 2 ^ (2 ^ (2 ^ 896000) ^ 50) ^ 3 : ℕ) : ℝ)) * (x : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4) ≤
      ((|(x : ℤ) ^ 3 - (y : ℤ) ^ 2| : ℤ) : ℝ) := by
  have := weakHall_explicit (ε := 1 / 4) (by norm_num) hx hy hxy hne
  rwa [cutoff_twelfth] at this

end G9Derived.ExplicitBounds

/-! ### Axioms -/

#print axioms G9Derived.ExplicitBounds.explicitAbcAt_cutoff
#print axioms G9Derived.ExplicitBounds.cutoff_eq
#print axioms G9Derived.ExplicitBounds.cutoff_half_eq_threshold
#print axioms G9Derived.ExplicitBounds.brocard_bound_of_explicit
#print axioms G9Derived.ExplicitBounds.brocard_explicit
#print axioms G9Derived.ExplicitBounds.brocard_explicit_numeral
#print axioms G9Derived.ExplicitBounds.powerful_bound_of_explicit
#print axioms G9Derived.ExplicitBounds.powerful_triples_explicit
#print axioms G9Derived.ExplicitBounds.powerful_triples_explicit_numeral
#print axioms G9Derived.ExplicitBounds.erdosWoods_bound_of_explicit
#print axioms G9Derived.ExplicitBounds.erdosWoods_three_explicit
#print axioms G9Derived.ExplicitBounds.erdosWoods_three_explicit_numeral
#print axioms G9Derived.ExplicitBounds.fermatCatalan_bound_of_explicit
#print axioms G9Derived.ExplicitBounds.fermatCatalan_explicit
#print axioms G9Derived.ExplicitBounds.fcPowers_subset_box
#print axioms G9Derived.ExplicitBounds.fermatCatalan_explicit_numeral
#print axioms G9Derived.ExplicitBounds.pillai_bound_of_explicit
#print axioms G9Derived.ExplicitBounds.pillai_explicit
#print axioms G9Derived.ExplicitBounds.pillai_explicit_numeral
#print axioms G9Derived.ExplicitBounds.weakHall_of_explicit
#print axioms G9Derived.ExplicitBounds.weakHall_explicit
#print axioms G9Derived.ExplicitBounds.weakHall_quarter_numeral
