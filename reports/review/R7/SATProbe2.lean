import Mathlib

/-! SATProbe2: the runtime scale of the SubexponentialSAT challenge.
Definitions are verbatim copies of ComparatorChallenges/SubexponentialSAT.lean
lines 130-141 (no OAI import). -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLog.Statement

noncomputable def runtimeScale (n : ℕ) : ℝ :=
  (n : ℝ) * (Real.log (Real.log ((n : ℝ) + 16))) ^ 2 /
    Real.sqrt (Real.log ((n : ℝ) + 16))

noncomputable def runtimeBound (constant exponentConstant : ℝ)
    (degree inputBits numVars : ℕ) : ℝ :=
  constant * ((inputBits : ℝ) + 1) ^ degree *
    (2 : ℝ) ^ (exponentConstant * runtimeScale numVars)

end OAI.Algorithms.SubexponentialSAT.SqrtLog.Statement

namespace SATProbe2

open Real Filter Asymptotics Topology
open OAI.Algorithms.SubexponentialSAT.SqrtLog.Statement

/-- (R1) `(log y)^2 / sqrt y → 0` as `y → ∞`. -/
theorem logsq_div_sqrt_tendsto :
    Tendsto (fun y : ℝ => (Real.log y) ^ 2 / Real.sqrt y) atTop (𝓝 0) := by
  have h := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  refine h.tendsto_div_nhds_zero.congr' ?_
  filter_upwards with y
  rw [Real.rpow_two, Real.sqrt_eq_rpow]

/-- (R2) `runtimeScale n / n → 0`: the exponent is `o(n)`. -/
theorem runtimeScale_div_tendsto :
    Tendsto (fun n : ℕ => runtimeScale n / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 16)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 16 tendsto_natCast_atTop_atTop)
  refine (logsq_div_sqrt_tendsto.comp hlog).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp, runtimeScale]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hn']

/-- (R3) For every `A ≥ 0` and `ε > 0`, eventually `A * runtimeScale n ≤ ε * n`;
so `2^(A * runtimeScale n) ≤ 2^(ε n)` for all large `n`. -/
theorem exponent_eventually_le (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * runtimeScale n ≤ ε * n := by
  have hδ : 0 < ε / (A + 1) := by positivity
  filter_upwards [runtimeScale_div_tendsto.eventually (gt_mem_nhds hδ),
    eventually_gt_atTop 0] with n hlt hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : runtimeScale n < ε / (A + 1) * n := by
    rwa [div_lt_iff₀ hnpos] at hlt
  have h2 : A * runtimeScale n ≤ A * (ε / (A + 1) * n) :=
    mul_le_mul_of_nonneg_left h1.le hA
  have h3 : A * (ε / (A + 1) * n) ≤ ε * n := by
    have : A * (ε / (A + 1) * n) = (A / (A + 1)) * (ε * n) := by
      field_simp
    rw [this]
    have hq : A / (A + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hεn : 0 ≤ ε * n := by positivity
    calc A / (A + 1) * (ε * n) ≤ 1 * (ε * n) := mul_le_mul_of_nonneg_right hq hεn
      _ = ε * n := one_mul _
  exact h2.trans h3

/-- (R4) Band lemma: if `a ≥ 0`, `a ≤ log log (n+16)` and `log (n+16) ≤ a^4`,
then the exponent scale is at least `n` (so the bound is no better than `2^(A n)`
in that range). -/
theorem le_runtimeScale_of_band (n : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (h1 : a ≤ Real.log (Real.log ((n : ℝ) + 16)))
    (h2 : Real.log ((n : ℝ) + 16) ≤ a ^ 4) :
    (n : ℝ) ≤ runtimeScale n := by
  have hy1 : (1 : ℝ) < (n : ℝ) + 16 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hypos : 0 < Real.log ((n : ℝ) + 16) := Real.log_pos hy1
  have hs : 0 < Real.sqrt (Real.log ((n : ℝ) + 16)) := Real.sqrt_pos.mpr hypos
  have hsq : Real.sqrt (Real.log ((n : ℝ) + 16)) ≤ a ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc Real.log ((n : ℝ) + 16) ≤ a ^ 4 := h2
      _ = (a ^ 2) ^ 2 := by ring
  have hll : a ^ 2 ≤ (Real.log (Real.log ((n : ℝ) + 16))) ^ 2 :=
    pow_le_pow_left₀ ha h1 2
  unfold runtimeScale
  rw [le_div_iff₀ hs]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 16)) ≤ (n : ℝ) * a ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hn0
    _ ≤ (n : ℝ) * (Real.log (Real.log ((n : ℝ) + 16))) ^ 2 :=
        mul_le_mul_of_nonneg_left hll hn0

/-- (R5) Concrete instance: at `n = 10^6` the exponent scale exceeds `n`. -/
theorem le_runtimeScale_million : ((10 ^ 6 : ℕ) : ℝ) ≤ runtimeScale (10 ^ 6) := by
  apply le_runtimeScale_of_band _ 2 (by norm_num)
  · -- 2 ≤ log (log (10^6 + 16)) since exp 2 < 13 < log (10^6+16)
    have he2 : Real.exp 2 < 13 := by
      have h := Real.exp_one_lt_d9
      have : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      nlinarith [Real.exp_pos 1]
    have he13 : Real.exp 13 < ((10 ^ 6 : ℕ) : ℝ) + 16 := by
      have h := Real.exp_one_lt_d9
      have : Real.exp 13 = Real.exp 1 ^ 13 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have hlt : Real.exp 1 ^ 13 < (2.7182818286 : ℝ) ^ 13 :=
        pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)
      calc Real.exp 1 ^ 13 < (2.7182818286 : ℝ) ^ 13 := hlt
        _ < ((10 ^ 6 : ℕ) : ℝ) + 16 := by norm_num
    have hl13 : 13 < Real.log (((10 ^ 6 : ℕ) : ℝ) + 16) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]; exact he13
    have hl2 : 2 < Real.log (Real.log (((10 ^ 6 : ℕ) : ℝ) + 16)) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
    exact hl2.le
  · -- log (10^6 + 16) ≤ 16 = 2^4 since 10^6 + 16 < exp 16
    have he16 : ((10 ^ 6 : ℕ) : ℝ) + 16 < Real.exp 16 := by
      have h := Real.exp_one_gt_d9
      have : Real.exp 16 = Real.exp 1 ^ 16 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have hlt : (2.7182818283 : ℝ) ^ 16 < Real.exp 1 ^ 16 :=
        pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      calc ((10 ^ 6 : ℕ) : ℝ) + 16 < (2.7182818283 : ℝ) ^ 16 := by norm_num
        _ < Real.exp 1 ^ 16 := hlt
    have : Real.log (((10 ^ 6 : ℕ) : ℝ) + 16) < 16 := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]; exact he16
    norm_num at this ⊢
    linarith

end SATProbe2

#print axioms SATProbe2.logsq_div_sqrt_tendsto
#print axioms SATProbe2.runtimeScale_div_tendsto
#print axioms SATProbe2.exponent_eventually_le
#print axioms SATProbe2.le_runtimeScale_of_band
#print axioms SATProbe2.le_runtimeScale_million
