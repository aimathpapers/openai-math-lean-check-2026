/-
Written by the checking session (not part of the repository under test).

Proves `G9Stmt.DedekindNonvanishing`: an entire continuation `g` of `(s - 1) ζ_F(s)` has no zero
on the closed half-plane `Re s ≥ 1` away from `s = 1` (Hadamard / de la Vallée-Poussin 3-4-1
argument, following Mathlib's `Mathlib/NumberTheory/LSeries/Nonvanishing.lean`), and deduces
`G9Stmt.ArchiveErh` from it via `G9Check.archive_erh_of_nonvanishing`.

The only input taken from the library under test in the proof of `dedekind_nonvanishing` is the
Euler product `OAI.NumberTheory.Transcendence.Artin.Dedekind.euler`.
-/
import Check.ErhClosed
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind

open Complex Filter Topology Asymptotics NumberField

namespace G9Check

/-- The 3-4-1 inequality (copied from the private Mathlib lemma
`DirichletCharacter.re_log_comb_nonneg'`). -/
theorem re_log_comb_nonneg_aux {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert! (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring

/-- For `‖w‖ < 1`, the norm of the Euler factor `(1 - w)⁻¹` is `exp (Re (-log (1 - w)))`. -/
theorem norm_inv_one_sub_eq_exp {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(1 - w)⁻¹‖ = Real.exp ((-log (1 - w)).re) := by
  have h : 1 - w ≠ 0 := by
    intro h
    have hw1 : w = 1 := by linear_combination -h
    rw [hw1, norm_one] at hw
    exact lt_irrefl _ hw
  rw [← Complex.norm_exp, Complex.exp_neg, Complex.exp_log h]

/-- The 3-4-1 inequality for abstract Euler factors. -/
theorem one_le_norm_factor {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    1 ≤ ‖(1 - (a : ℂ))⁻¹ ^ 3 * (1 - a * z)⁻¹ ^ 4 * (1 - a * z ^ 2)⁻¹‖ := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv_one_sub_eq_exp hac₀,
    norm_inv_one_sub_eq_exp hac₁, norm_inv_one_sub_eq_exp hac₂, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
  have h := re_log_comb_nonneg_aux ha₀ ha₁ hz
  simp only [Nat.cast_ofNat]
  linarith

/-- The 3-4-1 inequality for the Euler factors at a prime of norm `N ≥ 2`. -/
theorem one_le_norm_euler_factor {N : ℕ} (hN : 2 ≤ N) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    1 ≤ ‖(1 - (N : ℂ) ^ (-(σ : ℂ)))⁻¹ ^ 3 * (1 - (N : ℂ) ^ (-((σ : ℂ) + I * y)))⁻¹ ^ 4 *
      (1 - (N : ℂ) ^ (-((σ : ℂ) + 2 * I * y)))⁻¹‖ := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ha0 : (0 : ℝ) ≤ (N : ℝ) ^ (-σ) := by positivity
  have ha1 : (N : ℝ) ^ (-σ) < 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg N), inv_lt_one_iff₀]
    exact .inr <| Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) hσ
  have hz : ‖(N : ℂ) ^ (-(I * y))‖ = 1 := by
    rw [norm_natCast_cpow_of_pos (by omega)]
    simp
  have key := one_le_norm_factor ha0 ha1 hz
  have e0 : (N : ℂ) ^ (-(σ : ℂ)) = (((N : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [ofReal_cpow N.cast_nonneg (-σ), ofReal_natCast, ofReal_neg]
  have e1 : (N : ℂ) ^ (-((σ : ℂ) + I * y)) =
      (((N : ℝ) ^ (-σ) : ℝ) : ℂ) * (N : ℂ) ^ (-(I * y)) := by
    rw [neg_add, cpow_add _ _ hN0, e0]
  have e2 : (N : ℂ) ^ (-((σ : ℂ) + 2 * I * y)) =
      (((N : ℝ) ^ (-σ) : ℝ) : ℂ) * ((N : ℂ) ^ (-(I * y))) ^ 2 := by
    rw [neg_add, cpow_add _ _ hN0, e0,
      show -(2 * I * (y : ℂ)) = ((2 : ℕ) : ℂ) * -(I * y) by push_cast; ring, cpow_nat_mul]
  rw [e0, e1, e2]
  exact key

/-- The norm of a nonzero prime ideal of `𝓞 F` is at least `2`. -/
theorem two_le_absNorm (F : Type) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

/-- The 3-4-1 inequality for the Dedekind zeta function. -/
theorem one_le_norm_dedekindZeta_product (F : Type) [Field F] [NumberField F] {σ : ℝ}
    (hσ : 1 < σ) (y : ℝ) :
    1 ≤ ‖dedekindZeta F σ ^ 3 * dedekindZeta F (σ + I * y) ^ 4 *
      dedekindZeta F (σ + 2 * I * y)‖ := by
  have h0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have h1 : 1 < ((σ : ℂ) + I * y).re := by simpa using hσ
  have h2 : 1 < ((σ : ℂ) + 2 * I * y).re := by simpa using hσ
  have hp := (((OAI.NumberTheory.Transcendence.Artin.Dedekind.euler F h0).pow 3).mul
    ((OAI.NumberTheory.Transcendence.Artin.Dedekind.euler F h1).pow 4)).mul
    (OAI.NumberTheory.Transcendence.Artin.Dedekind.euler F h2)
  refine le_hasProd_of_le_prod hp.norm fun S => Finset.one_le_prod₀ fun v _ => ?_
  exact one_le_norm_euler_factor (two_le_absNorm F v) (by linarith) y

/-- The 3-4-1 inequality for the Dedekind zeta function, in the form `1 + x`. -/
theorem one_le_norm_dedekindZeta_product' (F : Type) [Field F] [NumberField F] {x : ℝ}
    (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖dedekindZeta F (1 + x) ^ 3 * dedekindZeta F (1 + x + I * y) ^ 4 *
      dedekindZeta F (1 + x + 2 * I * y)‖ := by
  have h := one_le_norm_dedekindZeta_product F (σ := 1 + x) (by linarith) y
  simpa only [ofReal_add, ofReal_one] using h

/-- No zero in the open half-plane `Re s > 1`. -/
theorem dedekindZeta_ne_zero_of_one_lt_re (F : Type) [Field F] [NumberField F] {s : ℂ}
    (hs : 1 < s.re) : dedekindZeta F s ≠ 0 := by
  intro hz
  have h := one_le_norm_dedekindZeta_product F hs s.im
  have hs' : (s.re : ℂ) + I * s.im = s := by rw [mul_comm]; exact re_add_im s
  rw [hs', hz] at h
  norm_num at h

section line

variable {F : Type} [Field F] [NumberField F] {g : ℂ → ℂ}

theorem isBigO_zeta_real (hg : Differentiable ℂ g)
    (hser : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta F s) :
    (fun x : ℝ ↦ dedekindZeta F (1 + x)) =O[𝓝[>] 0] fun x ↦ (1 : ℂ) / x := by
  have hc : (fun x : ℝ ↦ g (1 + x)) =O[𝓝[>] 0] fun _ ↦ (1 : ℂ) := by
    refine IsBigO.mono ?_ nhdsWithin_le_nhds
    have hcont : ContinuousAt (fun x : ℝ ↦ g (1 + x)) 0 :=
      (hg.continuous.comp (by fun_prop)).continuousAt
    exact hcont.tendsto.isBigO_one ℂ
  have he : (fun x : ℝ ↦ g (1 + x) * ((1 : ℂ) / x)) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ dedekindZeta F (1 + x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
    rw [hser (1 + x) (by simpa using hx)]
    field_simp
    ring
  have h := hc.mul (isBigO_refl (fun x : ℝ ↦ (1 : ℂ) / x) (𝓝[>] 0))
  simp only [one_mul] at h
  exact h.congr' he EventuallyEq.rfl

theorem isBigO_zeta_shift
    (hser : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta F s) {c : ℂ} (hc : c ≠ 0)
    (hcre : c.re = 0) {φ : ℝ → ℂ}
    (hφ : (fun x : ℝ ↦ g (1 + x + c)) =O[𝓝[>] 0] φ) :
    (fun x : ℝ ↦ dedekindZeta F (1 + x + c)) =O[𝓝[>] 0] φ := by
  have hinv : (fun x : ℝ ↦ ((x : ℂ) + c)⁻¹) =O[𝓝[>] 0] fun _ ↦ (1 : ℂ) := by
    refine IsBigO.mono ?_ nhdsWithin_le_nhds
    have hcont : ContinuousAt (fun x : ℝ ↦ ((x : ℂ) + c)⁻¹) 0 := by
      refine ContinuousAt.inv₀ (by fun_prop) ?_
      simpa using hc
    exact hcont.tendsto.isBigO_one ℂ
  have he : (fun x : ℝ ↦ g (1 + x + c) * ((x : ℂ) + c)⁻¹) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ dedekindZeta F (1 + x + c) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (x : ℂ) + c ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [add_re, ofReal_re, hcre, add_zero, zero_re] at this
      exact (ne_of_gt hx) this
    rw [hser (1 + x + c) (by simpa [hcre] using hx)]
    field_simp
    ring
  have h := hφ.mul hinv
  simp only [mul_one] at h
  exact h.congr' he EventuallyEq.rfl

theorem isBigO_g_of_eq_zero (hg : Differentiable ℂ g) {c : ℂ} (h0 : g (1 + c) = 0) :
    (fun x : ℝ ↦ g (1 + x + c)) =O[𝓝[>] 0] fun x : ℝ ↦ (x : ℂ) := by
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ g (1 + w + c)) ((0 : ℝ) : ℂ) :=
    (hg _).comp _ (by fun_prop)
  have h := (Complex.isBigO_comp_ofReal_nhds hd.isBigO_sub).mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa only [ofReal_zero, add_zero, h0, sub_zero] using h

theorem isBigO_g_one (hg : Differentiable ℂ g) (c : ℂ) :
    (fun x : ℝ ↦ g (1 + x + c)) =O[𝓝[>] 0] fun _ ↦ (1 : ℂ) := by
  refine IsBigO.mono ?_ nhdsWithin_le_nhds
  have hcont : ContinuousAt (fun x : ℝ ↦ g (1 + x + c)) 0 :=
    (hg.continuous.comp (by fun_prop)).continuousAt
  exact hcont.tendsto.isBigO_one ℂ

/-- No zero on the line `Re s = 1` away from `s = 1`. -/
theorem g_ne_zero_on_line (hg : Differentiable ℂ g)
    (hser : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta F s) {y : ℝ} (hy : y ≠ 0) :
    g (1 + I * y) ≠ 0 := by
  intro Hz
  have hc1 : I * (y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hy)
  have hc2 : 2 * I * (y : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.mpr hy)
  have B0 := isBigO_zeta_real hg hser
  have B1 := isBigO_zeta_shift hser hc1 (by simp) (isBigO_g_of_eq_zero hg Hz)
  have B2 := isBigO_zeta_shift hser hc2 (by simp) (isBigO_g_one hg (2 * I * y))
  have help (x : ℝ) : ((1 / x) ^ 3 * x ^ 4 * 1 : ℂ) = x := by
    rcases eq_or_ne x 0 with rfl | h
    · rw [ofReal_zero, zero_pow (by norm_num), mul_zero, mul_one]
    · rw [one_div, inv_pow, pow_succ _ 3, ← mul_assoc,
        inv_mul_cancel₀ <| pow_ne_zero 3 (ofReal_ne_zero.mpr h), one_mul, mul_one]
  have H₀ : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0]
      fun x ↦ dedekindZeta F (1 + x) ^ 3 * dedekindZeta F (1 + x + I * y) ^ 4 *
        dedekindZeta F (1 + x + 2 * I * y) :=
    IsBigO.of_bound' <| eventually_nhdsWithin_of_forall
      fun _ hx ↦ (norm_one (α := ℝ)).symm ▸ one_le_norm_dedekindZeta_product' F hx y
  have H := ((B0.pow 3).mul (B1.pow 4)).mul B2
  simp only [help] at H
  replace H := (H₀.trans H).norm_right
  simp only [norm_real] at H
  exact isLittleO_irrefl (.of_forall (fun _ ↦ one_ne_zero)) <|
    H.of_norm_right.trans_isLittleO <| isLittleO_id_one.mono nhdsWithin_le_nhds

end line

theorem dedekind_nonvanishing : G9Stmt.DedekindNonvanishing := by
  intro F _ _ g hg hser s hs hs1
  rcases hs.eq_or_lt with hre | hre
  · have hs' : s = 1 + I * s.im := by
      conv_lhs => rw [← re_add_im s, ← hre, ofReal_one, mul_comm]
    have hy : s.im ≠ 0 := by
      intro h0
      apply hs1
      rw [hs', h0, ofReal_zero, mul_zero, add_zero]
    rw [hs']
    exact g_ne_zero_on_line hg hser hy
  · rw [hser s hre]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (dedekindZeta_ne_zero_of_one_lt_re F hre)

theorem archive_erh : G9Stmt.ArchiveErh := archive_erh_of_nonvanishing dedekind_nonvanishing

end G9Check

#print axioms G9Check.dedekind_nonvanishing
#print axioms G9Check.archive_erh
