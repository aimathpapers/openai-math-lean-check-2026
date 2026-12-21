import Mathlib

/-! Variant of HKDirichlet.lean that re-elaborates a verbatim copy of the challenge's definitions
(lines 1-236 of ComparatorChallenges/HeckeSevenEighths.lean, namespace OAI renamed HKCopy)
instead of importing the compiled module. -/

namespace HKCopy

noncomputable section
open Filter Asymptotics Set MeasureTheory
open scoped Topology BigOperators

namespace SevenEighths.ThetaProduct

theorem rapid_product_sub (f g : ℝ → ℂ) (a b : ℂ)
    (hf : ∀ r : ℝ, (fun x => f x - a) =O[atTop] (fun x : ℝ => x ^ r))
    (hg : ∀ r : ℝ, (fun x => g x - b) =O[atTop] (fun x : ℝ => x ^ r))
    (r : ℝ) :
    (fun x => f x * g x - a * b) =O[atTop] (fun x : ℝ => x ^ r) := by
  have hg0 : g =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    have hc : (fun _ : ℝ => b) =O[atTop] (fun x : ℝ => x ^ (0 : ℝ)) := by
      simpa using (isBigO_const_one ℝ b (atTop : Filter ℝ))
    have h := (hg 0).add hc
    simpa using h
  have h₁ := (hf r).mul hg0
  have h₂ := (hg r).const_mul_left a
  have hid : (fun x => f x * g x - a * b) =
      fun x => (f x - a) * g x + a * (g x - b) := by
    funext x
    ring
  rw [hid]
  have h₁' : (fun x => (f x - a) * g x) =O[atTop] (fun x : ℝ => x ^ r) := by
    simpa using h₁
  exact h₁'.add h₂

def product (P Q : WeakFEPair ℂ)
    (hPf : ContinuousOn P.f (Ioi 0)) (hPg : ContinuousOn P.g (Ioi 0))
    (hQf : ContinuousOn Q.f (Ioi 0)) (hQg : ContinuousOn Q.g (Ioi 0)) :
    WeakFEPair ℂ where
  f := fun x => P.f x * Q.f x
  g := fun x => P.g x * Q.g x
  k := P.k + Q.k
  ε := P.ε * Q.ε
  f₀ := P.f₀ * Q.f₀
  g₀ := P.g₀ * Q.g₀
  hf_int := (hPf.mul hQf).locallyIntegrableOn measurableSet_Ioi
  hg_int := (hPg.mul hQg).locallyIntegrableOn measurableSet_Ioi
  hk := add_pos P.hk Q.hk
  hε := mul_ne_zero P.hε Q.hε
  h_feq x hx := by
    rw [P.h_feq x hx, Q.h_feq x hx, Real.rpow_add hx]
    simp only [smul_eq_mul, Complex.ofReal_mul]
    ring
  hf_top := rapid_product_sub P.f Q.f P.f₀ Q.f₀ P.hf_top Q.hf_top
  hg_top := rapid_product_sub P.g Q.g P.g₀ Q.g₀ P.hg_top Q.hg_top

theorem rapid_rescale (f : ℝ → ℂ) (a : ℂ)
    (hf : ∀ r : ℝ, (fun x => f x - a) =O[atTop] (fun x : ℝ => x ^ r))
    {u : ℝ} (hu : 0 < u) (r : ℝ) :
    (fun x => f (u * x) - a) =O[atTop] (fun x : ℝ => x ^ r) := by
  have ht : Tendsto (fun x : ℝ => u * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hu).2 tendsto_id
  have h := (hf r).comp_tendsto ht
  have heq : (fun x : ℝ => (u * x) ^ r) =ᶠ[atTop]
      (fun x : ℝ => u ^ r * x ^ r) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact Real.mul_rpow hu.le hx
  exact h.trans (heq.isBigO.trans ((isBigO_refl (fun x : ℝ => x ^ r) atTop).const_mul_left _))

def rescale (P : WeakFEPair ℂ)
    (hPf : ContinuousOn P.f (Ioi 0)) (hPg : ContinuousOn P.g (Ioi 0))
    (u : ℝ) (hu : 0 < u) : WeakFEPair ℂ where
  f := fun x => P.f (u * x)
  g := fun x => P.g (u⁻¹ * x)
  k := P.k
  ε := P.ε * (u ^ (-P.k) : ℝ)
  f₀ := P.f₀
  g₀ := P.g₀
  hf_int := (hPf.comp (by fun_prop) (fun x hx => mul_pos hu hx)).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (hPg.comp (by fun_prop) (fun x hx => mul_pos (inv_pos.mpr hu) hx)).locallyIntegrableOn
    measurableSet_Ioi
  hk := P.hk
  hε := mul_ne_zero P.hε (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu _).ne')
  h_feq x hx := by
    have heq : u * (1 / x) = 1 / (u⁻¹ * x) := by field_simp
    rw [heq, P.h_feq _ (mul_pos (inv_pos.mpr hu) hx),
      Real.mul_rpow (inv_pos.mpr hu).le hx.le, Real.inv_rpow hu.le,
      ← Real.rpow_neg hu.le]
    simp only [smul_eq_mul, Complex.ofReal_mul]
    ring
  hf_top := rapid_rescale P.f P.f₀ P.hf_top hu
  hg_top := rapid_rescale P.g P.g₀ P.hg_top (inv_pos.mpr hu)

def shiftedPair (a b : UnitAddCircle) : WeakFEPair ℂ :=
  product (HurwitzZeta.hurwitzEvenFEPair a) (HurwitzZeta.hurwitzEvenFEPair b)
    (Complex.continuous_ofReal.comp_continuousOn (HurwitzZeta.continuousOn_evenKernel a))
    (Complex.continuous_ofReal.comp_continuousOn (HurwitzZeta.continuousOn_cosKernel a))
    (Complex.continuous_ofReal.comp_continuousOn (HurwitzZeta.continuousOn_evenKernel b))
    (Complex.continuous_ofReal.comp_continuousOn (HurwitzZeta.continuousOn_cosKernel b))

@[simp] theorem shiftedPair_k (a b : UnitAddCircle) : (shiftedPair a b).k = 1 := by
  norm_num [shiftedPair, product, HurwitzZeta.hurwitzEvenFEPair]

@[simp] theorem shiftedPair_f (a b : UnitAddCircle) (t : ℝ) :
    (shiftedPair a b).f t =
      (HurwitzZeta.evenKernel a t : ℂ) * (HurwitzZeta.evenKernel b t : ℂ) := rfl

theorem shiftedPair_differentiableAt (a b : UnitAddCircle) {s : ℂ}
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) :
    DifferentiableAt ℂ (shiftedPair a b).Λ s := by
  exact (shiftedPair a b).differentiableAt_Λ (Or.inl hs₀)
    (Or.inl (by simpa using hs₁))

def scaledEvenPair (a : UnitAddCircle) (u : ℝ) (hu : 0 < u) : WeakFEPair ℂ :=
  rescale (HurwitzZeta.hurwitzEvenFEPair a)
    (Complex.continuous_ofReal.comp_continuousOn (HurwitzZeta.continuousOn_evenKernel a))
    (Complex.continuous_ofReal.comp_continuousOn (HurwitzZeta.continuousOn_cosKernel a)) u hu

theorem scaledEvenPair_f_continuous (a : UnitAddCircle) (u : ℝ) (hu : 0 < u) :
    ContinuousOn (scaledEvenPair a u hu).f (Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (HurwitzZeta.continuousOn_evenKernel a)).comp (by fun_prop)
      (fun x hx => mul_pos hu hx)

theorem scaledEvenPair_g_continuous (a : UnitAddCircle) (u : ℝ) (hu : 0 < u) :
    ContinuousOn (scaledEvenPair a u hu).g (Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (HurwitzZeta.continuousOn_cosKernel a)).comp (by fun_prop)
      (fun x hx => mul_pos (inv_pos.mpr hu) hx)

def rectangularPair (a b : UnitAddCircle) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    WeakFEPair ℂ :=
  product (scaledEvenPair a u hu) (scaledEvenPair b v hv)
    (scaledEvenPair_f_continuous a u hu) (scaledEvenPair_g_continuous a u hu)
    (scaledEvenPair_f_continuous b v hv) (scaledEvenPair_g_continuous b v hv)

@[simp] theorem rectangularPair_k (a b : UnitAddCircle) (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) : (rectangularPair a b u v hu hv).k = 1 := by
  norm_num [rectangularPair, scaledEvenPair, rescale, product, HurwitzZeta.hurwitzEvenFEPair]

end SevenEighths.ThetaProduct

namespace SevenEighths.EisensteinTheta
open ThetaProduct

def xShift (a b L : ℝ) (e : Fin 2) : ℝ := (2 * a - b - L * e) / (2 * L)
def yShift (b L : ℝ) (e : Fin 2) : ℝ := (b + L * e) / (2 * L)

def parityPair (a b L : ℝ) (hL : 0 < L) (e : Fin 2) : WeakFEPair ℂ :=
  rectangularPair (xShift a b L e) (yShift b L e) (L ^ 2) (3 * L ^ 2)
    (sq_pos_of_pos hL) (mul_pos (by norm_num) (sq_pos_of_pos hL))

end SevenEighths.EisensteinTheta

namespace SevenEighths.HeckeTheta
open EisensteinTheta

theorem locallyIntegrableOn_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) (Ioi 0)) :
    LocallyIntegrableOn (∑ i ∈ s, f i) (Ioi 0) := by
  exact Finset.sum_induction f (fun g => LocallyIntegrableOn g (Ioi 0))
    (fun _ _ => LocallyIntegrableOn.add) (locallyIntegrableOn_const 0) hf

def finitePair {ι : Type*} [Fintype ι] (P : ι → WeakFEPair ℂ)
    (hk : ∀ i, (P i).k = 1) (w : ι → ℂ) : WeakFEPair ℂ where
  f := ∑ i, w i • (P i).f
  g := ∑ i, (w i * (P i).ε) • (P i).g
  k := 1
  ε := 1
  f₀ := ∑ i, w i * (P i).f₀
  g₀ := ∑ i, w i * (P i).ε * (P i).g₀
  hf_int := locallyIntegrableOn_sum Finset.univ _
    (fun i _ => (P i).hf_int.smul (w i))
  hg_int := locallyIntegrableOn_sum Finset.univ _
    (fun i _ => (P i).hg_int.smul (w i * (P i).ε))
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(P i).h_feq x hx, hk i]
    simp only [smul_eq_mul]
    ring
  hf_top r := by
    have h := Asymptotics.IsBigO.fun_sum (s := Finset.univ)
      (fun i _ => ((P i).hf_top r).const_mul_left (w i))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      mul_sub] using h
  hg_top r := by
    have h := Asymptotics.IsBigO.fun_sum (s := Finset.univ)
      (fun i _ => ((P i).hg_top r).const_mul_left (w i * (P i).ε))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      mul_sub] using h

def pair {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) : WeakFEPair ℂ :=
  finitePair (fun p : (Fin N × Fin N) × Fin 2 =>
    parityPair p.1.1 p.1.2 N (Nat.cast_pos.mpr (NeZero.pos N)) p.2)
    (fun _ => ThetaProduct.rectangularPair_k ..) (fun p => w p.1)

def completed {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) : ℂ → ℂ := (pair w).Λ

def latticeL {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * completed w s

end SevenEighths.HeckeTheta

namespace SevenEighths.HeckeFamily

abbrev K := CyclotomicField 3 ℚ
abbrev O := NumberField.RingOfIntegers K

instance : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ

def omega : O := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger

def coordinateElement (x y : ℤ) : O := (x : O) + (y : O) * omega

structure Character where
  modulus : Ideal O
  modulus_ne_bot : modulus ≠ ⊥
  residue : MulChar (O ⧸ modulus) ℂ
  unit_trivial : ∀ u : Oˣ, residue (Ideal.Quotient.mk modulus (u : O)) = 1
  period : ℕ
  period_pos : 0 < period
  period_mem : (period : O) ∈ modulus

instance (χ : Character) : NeZero χ.period := ⟨Nat.ne_of_gt χ.period_pos⟩

def elementCoeff (χ : Character) (z : O) : ℂ := χ.residue (Ideal.Quotient.mk χ.modulus z)

def coefficients (χ : Character) (a : Fin χ.period × Fin χ.period) : ℂ :=
  elementCoeff χ (coordinateElement a.1 a.2)

def continuedLattice (χ : Character) : ℂ → ℂ := HeckeTheta.latticeL (coefficients χ)

def LFunction (χ : Character) (s : ℂ) : ℂ := continuedLattice χ s / 6

end SevenEighths.HeckeFamily

end

end HKCopy

/-!
# What `HKCopy.SevenEighths.HeckeFamily.LFunction` computes for `Re s > 1`

Imports the compiled challenge module and proves, about the challenge's own definitions, that
for `1 < re s`

  `LFunction χ s = (1/6) * ∑_{(x,y) ∈ ℤ², (x,y) ≠ 0} χ(x + y ω) / (x² - x y + y²)^s`

where `χ(z) = elementCoeff χ z = χ.residue (z mod χ.modulus)` and `ω = omega`.
-/

namespace HKCopy.SevenEighths.HKReview

open HKCopy.SevenEighths HKCopy.SevenEighths.HeckeTheta HKCopy.SevenEighths.EisensteinTheta
  HKCopy.SevenEighths.ThetaProduct HKCopy.SevenEighths.HeckeFamily
open Complex Filter Set Topology
open scoped Real

noncomputable section

/-! ## Reindexing `ℤ² ≃ ((a,b),e) × (m,n)` with `x = (m+n)N + a`, `y = (2n+e)N + b`. -/

def R (N : ℕ) : (ℤ × Fin N) × ((ℤ × Fin 2) × Fin N) ≃ ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ) where
  toFun x := (((x.1.2, x.2.2), x.2.1.2), (x.1.1 - x.2.1.1, x.2.1.1))
  invFun y := ((y.2.1 + y.2.2, y.1.1.1), ((y.2.2, y.1.2), y.1.1.2))
  left_inv x := by simp
  right_inv y := by simp

def E (N : ℕ) [NeZero N] : ℤ × ℤ ≃ ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ) :=
  ((Int.divModEquiv N).prodCongr (Int.divModEquiv N)).trans
    (((Equiv.refl (ℤ × Fin N)).prodCongr
      ((Int.divModEquiv 2).prodCongr (Equiv.refl (Fin N)))).trans (R N))

lemma E_symm_apply (N : ℕ) [NeZero N] (i : (Fin N × Fin N) × Fin 2) (mn : ℤ × ℤ) :
    (E N).symm (i, mn) =
      ((mn.1 + mn.2) * N + ((i.1.1 : ℕ) : ℤ), (mn.2 * 2 + ((i.2 : ℕ) : ℤ)) * N + ((i.1.2 : ℕ) : ℤ)) :=
  rfl

lemma E_zero (N : ℕ) [NeZero N] : (E N 0).1.1 = (0, 0) := by
  simp [E, R, Int.divModEquiv, Int.natMod]

/-! ## The norm form -/

/-- `x² - x y + y²`, the norm of `x + y ω`. -/
def Qr (z : ℤ × ℤ) : ℝ := (z.1 : ℝ) ^ 2 - (z.1 : ℝ) * z.2 + (z.2 : ℝ) ^ 2

lemma Qr_nonneg (z : ℤ × ℤ) : 0 ≤ Qr z := by
  unfold Qr; nlinarith [sq_nonneg ((z.1 : ℝ) - z.2), sq_nonneg (z.1 : ℝ), sq_nonneg (z.2 : ℝ)]

lemma Qr_eq_zero_iff (z : ℤ × ℤ) : Qr z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold Qr at h
    have hy2 : (z.2 : ℝ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * (z.1 : ℝ) - z.2), sq_nonneg (z.2 : ℝ)]
    have hy : (z.2 : ℝ) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hy2
    rw [hy] at h
    have hx : (z.1 : ℝ) = 0 := by nlinarith [sq_nonneg (z.1 : ℝ)]
    ext
    · exact_mod_cast hx
    · exact_mod_cast hy
  · rintro rfl; simp [Qr]

lemma Qr_lower (z : ℤ × ℤ) : ‖z‖ ^ 2 ≤ 2 * Qr z := by
  have h1 : ‖z‖ = max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
    simp [Prod.norm_def, Int.norm_eq_abs]
  rw [h1]
  unfold Qr
  rcases le_total |(z.1 : ℝ)| |(z.2 : ℝ)| with h | h
  · rw [max_eq_right h, sq_abs]
    nlinarith [sq_nonneg ((z.1 : ℝ) - z.2)]
  · rw [max_eq_left h, sq_abs]
    nlinarith [sq_nonneg ((z.1 : ℝ) - z.2)]

/-! ## Unfolding the challenge's pair -/

lemma pair_f_apply {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (t : ℝ) :
    (pair w).f t = ∑ i : (Fin N × Fin N) × Fin 2, w i.1 *
      ((HurwitzZeta.evenKernel (xShift i.1.1 i.1.2 N i.2) ((N : ℝ) ^ 2 * t) : ℂ) *
       (HurwitzZeta.evenKernel (yShift i.1.2 N i.2) (3 * (N : ℝ) ^ 2 * t) : ℂ)) := by
  simp only [pair, finitePair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

lemma pair_f₀_eq {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) :
    (pair w).f₀ = ∑ i : (Fin N × Fin N) × Fin 2, w i.1 *
      ((if ((xShift i.1.1 i.1.2 N i.2 : ℝ) : UnitAddCircle) = 0 then 1 else 0) *
       (if ((yShift i.1.2 N i.2 : ℝ) : UnitAddCircle) = 0 then 1 else 0)) := rfl

lemma eq_zero_of_coe_eq_zero {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (h : (x : UnitAddCircle) = 0) :
    x = 0 := by
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_one] at hn
  subst hn
  have h0' : (0 : ℤ) ≤ n := by exact_mod_cast h0
  have h1' : n < 1 := by exact_mod_cast h1
  have : n = 0 := by omega
  simp [this]

lemma pair_f₀ {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) : (pair w).f₀ = w (0, 0) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [pair_f₀_eq, Finset.sum_eq_single ((0, 0), 0)]
  · simp [xShift, yShift]
  · rintro ⟨⟨a, b⟩, e⟩ _ hne
    by_cases hy : ((yShift b N e : ℝ) : UnitAddCircle) = 0
    · by_cases hx : ((xShift a b N e : ℝ) : UnitAddCircle) = 0
      · exfalso
        apply hne
        have ha := a.isLt
        have hb := b.isLt
        have he := e.isLt
        have hb' : ((b : ℕ) : ℝ) < N := by exact_mod_cast hb
        have he' : ((e : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (Nat.lt_succ_iff.mp he)
        have hy0 := eq_zero_of_coe_eq_zero (by unfold yShift; positivity)
          (by
            unfold yShift
            rw [div_lt_one (by positivity)]
            nlinarith) hy
        unfold yShift at hy0
        rw [div_eq_zero_iff] at hy0
        have hbe : ((b : ℕ) : ℝ) + N * ((e : ℕ) : ℝ) = 0 := by
          rcases hy0 with h | h
          · exact h
          · exfalso; linarith
        have hb0 : ((b : ℕ) : ℝ) = 0 := by nlinarith [(Nat.cast_nonneg (b : ℕ) : (0:ℝ) ≤ _),
          (Nat.cast_nonneg (e : ℕ) : (0:ℝ) ≤ _)]
        have he0 : ((e : ℕ) : ℝ) = 0 := by
          rw [hb0, zero_add] at hbe
          rcases mul_eq_zero.mp hbe with h | h
          · linarith
          · exact h
        have hb00 : b = 0 := by exact_mod_cast hb0
        have he00 : e = 0 := by exact_mod_cast he0
        subst hb00 he00
        have ha' : ((a : ℕ) : ℝ) < N := by exact_mod_cast ha
        have hx0 := eq_zero_of_coe_eq_zero (by simp [xShift]; positivity)
          (by
            simp only [xShift, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
            rw [div_lt_one (by positivity)]
            linarith) hx
        simp only [xShift, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at hx0
        rw [div_eq_zero_iff] at hx0
        have ha0 : ((a : ℕ) : ℝ) = 0 := by
          rcases hx0 with h | h
          · linarith
          · exfalso; linarith
        have ha00 : a = 0 := by exact_mod_cast ha0
        subst ha00
        rfl
      · simp [hx]
    · simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## The theta identity -/

lemma theta_hasSum (N : ℕ) [NeZero N] (i : (Fin N × Fin N) × Fin 2) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ ↦ ((Real.exp (-π * Qr ((E N).symm (i, mn)) * t) : ℝ) : ℂ))
      ((HurwitzZeta.evenKernel (xShift i.1.1 i.1.2 N i.2) ((N : ℝ) ^ 2 * t) : ℂ) *
       (HurwitzZeta.evenKernel (yShift i.1.2 N i.2) (3 * (N : ℝ) ^ 2 * t) : ℂ)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1 := HurwitzZeta.hasSum_int_evenKernel (xShift i.1.1 i.1.2 N i.2)
    (by positivity : 0 < (N : ℝ) ^ 2 * t)
  have h2 := HurwitzZeta.hasSum_int_evenKernel (yShift i.1.2 N i.2)
    (by positivity : 0 < 3 * (N : ℝ) ^ 2 * t)
  have h3 := h1.mul h2 (h1.summable.mul_of_nonneg h2.summable
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le))
  rw [← Complex.ofReal_mul]
  convert Complex.hasSum_ofReal.mpr h3 using 1
  funext mn
  congr 1
  rw [← Real.exp_add]
  congr 1
  rw [E_symm_apply]
  simp only [Qr, xShift, yShift]
  push_cast
  field_simp
  ring

lemma pair_f_hasSum {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun z : ℤ × ℤ ↦ w (E N z).1.1 * ((Real.exp (-π * Qr z * t) : ℝ) : ℂ))
      ((pair w).f t) := by
  rw [pair_f_apply]
  have key : ∀ i : (Fin N × Fin N) × Fin 2,
      HasSum (fun z ↦ if (E N z).1 = i then w i.1 * ((Real.exp (-π * Qr z * t) : ℝ) : ℂ) else 0)
        (w i.1 * ((HurwitzZeta.evenKernel (xShift i.1.1 i.1.2 N i.2) ((N : ℝ) ^ 2 * t) : ℂ) *
          (HurwitzZeta.evenKernel (yShift i.1.2 N i.2) (3 * (N : ℝ) ^ 2 * t) : ℂ))) := by
    intro i
    have hinj : Function.Injective (fun mn : ℤ × ℤ ↦ (E N).symm (i, mn)) := by
      intro mn mn' h
      have := congrArg Prod.snd ((E N).symm.injective h)
      simpa using this
    rw [← hinj.hasSum_iff]
    · convert (theta_hasSum N i ht).mul_left (w i.1) using 1
      funext mn
      simp
    · intro z hz
      rw [if_neg]
      intro h
      exact hz ⟨(E N z).2, by simp [← h]⟩
  convert hasSum_sum (s := Finset.univ) (fun i _ ↦ key i) using 1
  funext z
  rw [Finset.sum_ite_eq]
  simp

/-! ## Summability -/

lemma summable_norm_rpow_prod {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun z : ℤ × ℤ ↦ ‖z‖ ^ (-(2 * σ))) := by
  have hE := EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ) (by linarith)
  rw [← (finTwoArrowEquiv ℤ).summable_iff]
  convert hE using 2 with v
  simp [EisensteinSeries.norm_eq_max_natAbs, Prod.norm_def, Int.norm_eq_abs, finTwoArrowEquiv,
    piFinTwoEquiv, Nat.cast_natAbs, Int.cast_abs]

lemma summable_coeff_div {σ : ℝ} (hσ : 1 < σ) (c : ℤ × ℤ → ℂ) (C : ℝ) (hc : ∀ z, ‖c z‖ ≤ C) :
    Summable (fun z : ℤ × ℤ ↦ ‖c z‖ / (Qr z) ^ σ) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  have hσ0 : 0 < σ := by linarith
  refine Summable.of_nonneg_of_le (fun z ↦ by have := Qr_nonneg z; positivity) (fun z ↦ ?_)
    ((summable_norm_rpow_prod hσ).mul_left (C * 2 ^ σ))
  by_cases hz : z = 0
  · subst hz
    have : Qr 0 = 0 := (Qr_eq_zero_iff 0).mpr rfl
    rw [this, Real.zero_rpow hσ0.ne', div_zero]
    positivity
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hQ := Qr_lower z
    have hM : 0 < ‖z‖ ^ 2 / 2 := by positivity
    have hMQ : ‖z‖ ^ 2 / 2 ≤ Qr z := by linarith
    have h1 : (‖z‖ ^ 2 / 2) ^ σ ≤ Qr z ^ σ := Real.rpow_le_rpow hM.le hMQ hσ0.le
    have h2 : 0 < (‖z‖ ^ 2 / 2) ^ σ := Real.rpow_pos_of_pos hM σ
    calc ‖c z‖ / Qr z ^ σ ≤ C / (‖z‖ ^ 2 / 2) ^ σ := div_le_div₀ hC (hc z) h2 h1
      _ = C * 2 ^ σ * ‖z‖ ^ (-(2 * σ)) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg hzpos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hzpos.le]
        push_cast
        field_simp

/-! ## Main identity -/

theorem latticeL_hasSum {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : ℤ × ℤ ↦ w (E N z).1.1 / ((Qr z : ℝ) : ℂ) ^ s) (latticeL w s) := by
  have hs0 : 0 < s.re := by linarith
  have hk1 : (pair w).k = 1 := rfl
  have hk : (pair w).k < s.re := hk1 ▸ hs
  have hM := (pair w).hasMellin hk
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum
      (fun z ↦ if Qr z = 0 then 0 else w (E N z).1.1 * ((Real.exp (-π * Qr z * t) : ℝ) : ℂ))
      ((pair w).f t - (pair w).f₀) := by
    intro t ht
    have h' := hasSum_ite_sub_hasSum (pair_f_hasSum w ht) 0
    rw [pair_f₀]
    convert h' using 1
    · funext z
      simp only [Qr_eq_zero_iff]
    · rw [E_zero, (Qr_eq_zero_iff 0).mpr rfl]
      simp
  have hsum : Summable fun z ↦ ‖w (E N z).1.1‖ / (Qr z) ^ s.re :=
    summable_coeff_div hs (fun z ↦ w (E N z).1.1) (∑ j, ‖w j‖)
      (fun z ↦ Finset.single_le_sum (f := fun j ↦ ‖w j‖) (fun j _ ↦ norm_nonneg (w j))
        (Finset.mem_univ _))
  have H := hasSum_mellin_pi_mul₀ (fun z ↦ Qr_nonneg z) hs0 hF hsum
  rw [hM.2] at H
  have H2 := H.mul_left ((π : ℂ) ^ s * (Gamma s)⁻¹)
  have hπ : (π : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    simp [Real.pi_ne_zero]
  have hΓ : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  unfold latticeL completed
  convert H2 using 1
  funext z
  rw [Complex.cpow_neg]
  field_simp

/-! ## Specialisation to the challenge's `Character` -/

lemma coeff_E (χ : Character) (z : ℤ × ℤ) :
    coefficients χ (E χ.period z).1.1 = elementCoeff χ (coordinateElement z.1 z.2) := by
  have key : ∀ p : ((Fin χ.period × Fin χ.period) × Fin 2) × (ℤ × ℤ),
      coefficients χ p.1.1 = elementCoeff χ
        (coordinateElement ((E χ.period).symm p).1 ((E χ.period).symm p).2) := by
    rintro ⟨⟨⟨a, b⟩, e⟩, ⟨m, n⟩⟩
    rw [E_symm_apply]
    unfold coefficients elementCoeff
    congr 1
    apply Ideal.Quotient.eq.mpr
    have h : coordinateElement ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) -
        coordinateElement ((m + n) * (χ.period : ℤ) + ((a : ℕ) : ℤ))
          ((n * 2 + ((e : ℕ) : ℤ)) * (χ.period : ℤ) + ((b : ℕ) : ℤ)) =
        (χ.period : O) * (-((m + n : ℤ) : O) - ((n * 2 + ((e : ℕ) : ℤ) : ℤ) : O) * omega) := by
      unfold coordinateElement
      push_cast
      ring
    simp only at h ⊢
    rw [h]
    exact Ideal.mul_mem_right _ _ χ.period_mem
  simpa using key (E χ.period z)

/-- **Main result.** For `1 < re s`, the challenge's `LFunction χ s` is
`(1/6) ∑_{(x,y) ≠ 0} χ(x + y ω) (x² - x y + y²)^(-s)`. -/
theorem LFunction_hasSum (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : ℤ × ℤ ↦ if z = 0 then 0 else
        elementCoeff χ (coordinateElement z.1 z.2) /
          ((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℂ) ^ s / 6)
      (LFunction χ s) := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs; linarith
  have H := (latticeL_hasSum (coefficients χ) hs).div_const 6
  unfold LFunction continuedLattice
  convert H using 1
  funext z
  rw [coeff_E]
  by_cases hz : z = 0
  · subst hz
    simp [Qr, Complex.zero_cpow hs0]
  · rw [if_neg hz]
    congr 3
    simp [Qr]

end

end HKCopy.SevenEighths.HKReview

namespace HKCopy.SevenEighths.HKReview


open HKCopy.SevenEighths HKCopy.SevenEighths.HeckeFamily

noncomputable section

lemma omega_isPrimitiveRoot : IsPrimitiveRoot (omega : O) 3 :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot

lemma omega_sq_add : (omega : O) ^ 2 + omega + 1 = 0 := by
  have h := omega_isPrimitiveRoot.geom_sum_eq_zero (by norm_num : 1 < 3)
  simp [Finset.sum_range_succ] at h
  linear_combination h

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

instance cyc31 : IsCyclotomicExtension {3 ^ 1} ℚ K := by rw [pow_one]; infer_instance

lemma zeta31 : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K) (3 ^ 1) := by
  rw [pow_one]; exact IsCyclotomicExtension.zeta_spec 3 ℚ K

def pb : PowerBasis ℤ O := zeta31.integralPowerBasisOfPrimePow

lemma pb_gen : pb.gen = omega := by
  rw [pb, IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen]
  rfl

lemma pb_dim : pb.dim = 2 := by
  rw [pb, IsPrimitiveRoot.integralPowerBasisOfPrimePow_dim]
  rfl

def b2 : Module.Basis (Fin 2) ℤ O := pb.basis.reindex (finCongr pb_dim)

lemma b2_apply (i : Fin 2) : b2 i = omega ^ (i : ℕ) := by
  simp [b2, PowerBasis.coe_basis, pb_gen]

lemma coordinateElement_eq (x y : ℤ) :
    coordinateElement x y = b2.equivFun.symm ![x, y] := by
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, b2_apply, b2_apply]
  simp [coordinateElement, zsmul_eq_mul]

lemma coordinateElement_bijective :
    Function.Bijective (fun z : ℤ × ℤ ↦ coordinateElement z.1 z.2) := by
  have : (fun z : ℤ × ℤ ↦ coordinateElement z.1 z.2) =
      b2.equivFun.symm ∘ (finTwoArrowEquiv ℤ).symm := by
    funext z
    simp [coordinateElement_eq]
  rw [this]
  exact b2.equivFun.symm.bijective.comp (finTwoArrowEquiv ℤ).symm.bijective

def coordEquiv : ℤ × ℤ ≃ O := Equiv.ofBijective _ coordinateElement_bijective

lemma b2_repr (x y : ℤ) : b2.repr (coordinateElement x y) = fun i ↦ ![x, y] i := by
  rw [coordinateElement_eq]
  ext i
  have := b2.equivFun.apply_symm_apply ![x, y]
  rw [Module.Basis.equivFun_apply] at this
  exact congrFun this i

lemma norm_coordinateElement (x y : ℤ) :
    Algebra.norm ℤ (coordinateElement x y) = x ^ 2 - x * y + y ^ 2 := by
  rw [Algebra.norm_eq_matrix_det b2, Matrix.det_fin_two]
  have h0 : coordinateElement x y * b2 0 = coordinateElement x y := by
    rw [b2_apply]; simp
  have h1 : coordinateElement x y * b2 1 = coordinateElement (-y) (x - y) := by
    rw [b2_apply]
    simp only [coordinateElement, Fin.val_one, pow_one]
    push_cast
    linear_combination (y : O) * omega_sq_add
  simp only [Algebra.leftMulMatrix_eq_repr_mul, h0, h1, b2_repr]
  simp
  ring


/-! ## Re-indexing by elements of `O` -/

open Classical in
/-- **Main result, element form.** For `1 < re s`,
`LFunction χ s = (1/6) ∑_{α ∈ O, α ≠ 0} χ(α mod 𝔪) / N(α)^s`, with `N = Algebra.norm ℤ`. -/
theorem LFunction_hasSum_O (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun α : O ↦ if α = 0 then 0 else
        elementCoeff χ α / ((Algebra.norm ℤ α : ℤ) : ℂ) ^ s / 6) (LFunction χ s) := by
  rw [← coordEquiv.hasSum_iff]
  convert LFunction_hasSum χ hs using 1
  funext z
  have hz : coordinateElement z.1 z.2 = 0 ↔ z = 0 := by
    constructor
    · intro h
      apply coordinateElement_bijective.1
      show coordinateElement z.1 z.2 = coordinateElement (0 : ℤ × ℤ).1 (0 : ℤ × ℤ).2
      rw [h]
      simp [coordinateElement]
    · rintro rfl
      simp [coordinateElement]
  simp only [Function.comp_apply, coordEquiv, Equiv.ofBijective_apply]
  by_cases h0 : z = 0
  · subst h0
    simp [coordinateElement]
  · rw [if_neg (mt hz.mp h0), if_neg h0, norm_coordinateElement]

end

end HKCopy.SevenEighths.HKReview

namespace HKCopy.SevenEighths.HKReview

open HKCopy.SevenEighths HKCopy.SevenEighths.HeckeTheta HKCopy.SevenEighths.EisensteinTheta
  HKCopy.SevenEighths.ThetaProduct HKCopy.SevenEighths.HeckeFamily
open Complex
open scoped Real

noncomputable section

/-! ## Holomorphy and the pole -/

/-- `LFunction χ` is holomorphic away from `s = 0, 1` (so on `re s > 7/8, s ≠ 1` it is the
analytic continuation of the series in `LFunction_hasSum`). -/
theorem LFunction_differentiableAt (χ : Character) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (LFunction χ) s := by
  have hΛ : DifferentiableAt ℂ (pair (coefficients χ)).Λ s :=
    (pair (coefficients χ)).differentiableAt_Λ (Or.inl h0) (Or.inl (by
      show s ≠ ((1 : ℝ) : ℂ)
      simpa using h1))
  have hπ : DifferentiableAt ℂ (fun s : ℂ ↦ (π : ℂ) ^ s) s :=
    (differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  unfold LFunction continuedLattice latticeL completed
  exact ((hπ.mul (Complex.differentiable_one_div_Gamma s)).mul hΛ).div_const 6

/-- The constant `g₀` of the challenge's pair: a fixed positive multiple of `∑ w`. -/
lemma pair_g₀ {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) :
    (pair w).g₀ = (∑ i : (Fin N × Fin N) × Fin 2, w i.1) *
      ((1 : ℂ) * ((((N : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((1 : ℂ) * (((3 * (N : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  show w i.1 * _ * ((1 : ℂ) * 1) = _
  rw [mul_one, mul_one]
  rfl

/-- If the residue weights sum to zero, there is no pole at `s = 1`. -/
theorem LFunction_differentiableAt_one (χ : Character)
    (hsum : ∑ ab : Fin χ.period × Fin χ.period, coefficients χ ab = 0) :
    DifferentiableAt ℂ (LFunction χ) 1 := by
  have hg : (pair (coefficients χ)).g₀ = 0 := by
    have h2 : ∑ i : (Fin χ.period × Fin χ.period) × Fin 2, coefficients χ i.1 =
        2 * ∑ ab, coefficients χ ab := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      rw [← Finset.mul_sum]
    rw [pair_g₀, h2, hsum]
    simp
  have hΛ : DifferentiableAt ℂ (pair (coefficients χ)).Λ 1 :=
    (pair (coefficients χ)).differentiableAt_Λ (Or.inl one_ne_zero) (Or.inr hg)
  have hπ : DifferentiableAt ℂ (fun s : ℂ ↦ (π : ℂ) ^ s) 1 :=
    (differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  unfold LFunction continuedLattice latticeL completed
  exact ((hπ.mul (Complex.differentiable_one_div_Gamma 1)).mul hΛ).div_const 6

end

end HKCopy.SevenEighths.HKReview

namespace HKCopy.SevenEighths.HKReview

open HKCopy.SevenEighths HKCopy.SevenEighths.HeckeFamily

noncomputable section

/-! ## Modulus `⊤`: the Dedekind zeta function of `ℚ(ζ₃)` -/

/-- Modulus `⊤`, residue `1`, period `1` (same as `trivialCharacter` in `HKNonVacuity.lean`). -/
def unitCharacter : Character where
  modulus := ⊤
  modulus_ne_bot := top_ne_bot
  residue := 1
  unit_trivial u := MulChar.one_apply ((u.isUnit).map _)
  period := 1
  period_pos := one_pos
  period_mem := Submodule.mem_top

lemma elementCoeff_unitCharacter (α : O) : elementCoeff unitCharacter α = 1 := by
  have : Subsingleton (O ⧸ unitCharacter.modulus) := Ideal.Quotient.subsingleton_iff.mpr rfl
  exact MulChar.one_apply (isUnit_of_subsingleton _)

open Classical in
/-- For modulus `⊤` (where `0` is a unit of the zero ring and gets weight `1`), the challenge's
function is `(1/6) ∑_{α ≠ 0} N(α)^(-s) = ζ_{ℚ(ζ₃)}(s)`: the `α = 0` term is removed by `Λ`'s
constant-term subtraction. -/
theorem LFunction_unitCharacter_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun α : O ↦ if α = 0 then 0 else 1 / ((Algebra.norm ℤ α : ℤ) : ℂ) ^ s / 6)
      (LFunction unitCharacter s) := by
  simpa only [elementCoeff_unitCharacter] using LFunction_hasSum_O unitCharacter hs

end

end HKCopy.SevenEighths.HKReview

namespace HKCopy.SevenEighths.HKReview

open HKCopy.SevenEighths HKCopy.SevenEighths.HeckeTheta HKCopy.SevenEighths.EisensteinTheta
  HKCopy.SevenEighths.ThetaProduct HKCopy.SevenEighths.HeckeFamily
open Complex Filter Topology
open scoped Real

noncomputable section

/-! ## Orthogonality: the pole at `s = 1` occurs exactly when `χ.residue = 1` -/

lemma mk_coord_mod (χ : Character) (x y p q : ℤ) :
    Ideal.Quotient.mk χ.modulus
        (coordinateElement (p * χ.period + x) (q * χ.period + y)) =
      Ideal.Quotient.mk χ.modulus (coordinateElement x y) := by
  apply Ideal.Quotient.eq.mpr
  have h : coordinateElement (p * χ.period + x) (q * χ.period + y) - coordinateElement x y =
      (χ.period : O) * ((p : O) + (q : O) * omega) := by
    unfold coordinateElement; push_cast; ring
  rw [h]
  exact Ideal.mul_mem_right _ _ χ.period_mem

/-- `(a, b) ↦ (a + b ω) mod 𝔪` as an additive map on `(ℤ/N)²`. -/
def resHom (χ : Character) : (Fin χ.period × Fin χ.period) →+ (O ⧸ χ.modulus) where
  toFun ab := Ideal.Quotient.mk χ.modulus (coordinateElement ((ab.1 : ℕ) : ℤ) ((ab.2 : ℕ) : ℤ))
  map_zero' := by simp [coordinateElement]
  map_add' ab cd := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ab
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := cd
    show Ideal.Quotient.mk χ.modulus (coordinateElement (((a + c) % χ.period : ℕ) : ℤ)
        (((b + d) % χ.period : ℕ) : ℤ)) =
      Ideal.Quotient.mk χ.modulus (coordinateElement (a : ℤ) (b : ℤ)) +
        Ideal.Quotient.mk χ.modulus (coordinateElement (c : ℤ) (d : ℤ))
    rw [← map_add]
    have e1 := Nat.div_add_mod' (a + c) χ.period
    have e2 := Nat.div_add_mod' (b + d) χ.period
    generalize (a + c) / χ.period = q1 at e1 ⊢
    generalize (a + c) % χ.period = r1 at e1 ⊢
    generalize (b + d) / χ.period = q2 at e2 ⊢
    generalize (b + d) % χ.period = r2 at e2 ⊢
    have h1 : (q1 : O) * (χ.period : O) + (r1 : O) = (a : O) + c := by exact_mod_cast e1
    have h2 : (q2 : O) * (χ.period : O) + (r2 : O) = (b : O) + d := by exact_mod_cast e2
    have hadd : coordinateElement (a : ℤ) (b : ℤ) + coordinateElement (c : ℤ) (d : ℤ) =
        coordinateElement ((q1 : ℤ) * χ.period + (r1 : ℤ)) ((q2 : ℤ) * χ.period + (r2 : ℤ)) := by
      unfold coordinateElement
      push_cast
      linear_combination (-1 : O) * h1 - omega * h2
    rw [hadd, mk_coord_mod]

lemma resHom_surjective (χ : Character) : Function.Surjective (resHom χ) := by
  intro y
  obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨z, hz⟩ := coordinateElement_bijective.2 α
  refine ⟨(E χ.period z).1.1, ?_⟩
  rw [← hz]
  have key : ∀ p : ((Fin χ.period × Fin χ.period) × Fin 2) × (ℤ × ℤ),
      resHom χ p.1.1 = Ideal.Quotient.mk χ.modulus
        (coordinateElement ((E χ.period).symm p).1 ((E χ.period).symm p).2) := by
    rintro ⟨⟨⟨a, b⟩, e⟩, ⟨m, n⟩⟩
    rw [E_symm_apply]
    exact (mk_coord_mod χ _ _ _ _).symm
  simpa using key (E χ.period z)

lemma coefficients_eq_resHom (χ : Character) (ab : Fin χ.period × Fin χ.period) :
    coefficients χ ab = χ.residue (resHom χ ab) := rfl

lemma sum_coefficients_eq (χ : Character) [Fintype (O ⧸ χ.modulus)]
    [DecidableEq (O ⧸ χ.modulus)] :
    ∑ ab, coefficients χ ab =
      (Finset.univ.filter (fun ab ↦ resHom χ ab = 0)).card •
        ∑ y : O ⧸ χ.modulus, χ.residue y := by
  simp only [coefficients_eq_resHom]
  rw [← Finset.sum_fiberwise Finset.univ (resHom χ) (fun ab ↦ χ.residue (resHom χ ab)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [Finset.sum_congr rfl (g := fun _ ↦ χ.residue y) (fun ab hab ↦ by
    rw [(Finset.mem_filter.mp hab).2]), Finset.sum_const]
  congr 1
  exact AddMonoidHom.card_fiber_eq_of_mem_range (resHom χ) (resHom_surjective χ y)
    ⟨0, map_zero _⟩

theorem sum_coefficients_eq_zero (χ : Character) (h : χ.residue ≠ 1) :
    ∑ ab, coefficients χ ab = 0 := by
  classical
  let _ : Fintype (O ⧸ χ.modulus) := Fintype.ofSurjective _ (resHom_surjective χ)
  rw [sum_coefficients_eq, MulChar.sum_eq_zero_of_ne_one h, smul_zero]

theorem sum_coefficients_ne_zero (χ : Character) (h : χ.residue = 1) :
    ∑ ab, coefficients χ ab ≠ 0 := by
  classical
  let _ : Fintype (O ⧸ χ.modulus) := Fintype.ofSurjective _ (resHom_surjective χ)
  rw [sum_coefficients_eq, h]
  have hS : ∑ y : O ⧸ χ.modulus, (1 : MulChar (O ⧸ χ.modulus) ℂ) y =
      (((Finset.univ.filter (fun y : O ⧸ χ.modulus ↦ IsUnit y)).card : ℕ) : ℂ) := by
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    by_cases hy : IsUnit y
    · rw [if_pos hy, MulChar.one_apply hy]
    · rw [if_neg hy, MulChar.map_nonunit _ hy]
  rw [hS, nsmul_eq_mul]
  refine mul_ne_zero ?_ ?_
  · exact_mod_cast (Finset.card_pos.mpr ⟨0, by simp⟩).ne'
  · exact_mod_cast (Finset.card_pos.mpr ⟨1, by simp⟩).ne'

/-- The residue of `LFunction χ` at `s = 1` is `π g₀ / 6`. -/
theorem LFunction_residue (χ : Character) :
    Tendsto (fun s ↦ (s - 1) * LFunction χ s) (𝓝[≠] 1)
      (𝓝 ((π : ℂ) ^ (1 : ℂ) * (Gamma 1)⁻¹ * (pair (coefficients χ)).g₀ / 6)) := by
  have hres := (pair (coefficients χ)).Λ_residue_k
  have hk : ((pair (coefficients χ)).k : ℂ) = 1 := by
    show (((1 : ℝ)) : ℂ) = 1
    simp
  have hε : (pair (coefficients χ)).ε = 1 := rfl
  rw [hk, hε, one_smul] at hres
  have hπ : ContinuousAt (fun s : ℂ ↦ (π : ℂ) ^ s * (Gamma s)⁻¹) 1 :=
    (((differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))).mul
      (Complex.differentiable_one_div_Gamma 1)).continuousAt
  have := ((hπ.tendsto.mono_left nhdsWithin_le_nhds).mul hres).div_const 6
  refine this.congr' (Eventually.of_forall (fun s ↦ ?_))
  simp only [smul_eq_mul, LFunction, continuedLattice, latticeL, completed]
  ring

/-- `hpole` is exactly the pole set: if `χ.residue ≠ 1` there is no pole at `1`, and if
`χ.residue = 1` then `(s - 1) LFunction χ s` tends to a nonzero limit. -/
theorem pole_iff (χ : Character) :
    (χ.residue ≠ 1 → DifferentiableAt ℂ (LFunction χ) 1) ∧
    (χ.residue = 1 → (π : ℂ) ^ (1 : ℂ) * (Gamma 1)⁻¹ * (pair (coefficients χ)).g₀ / 6 ≠ 0) := by
  refine ⟨fun h ↦ LFunction_differentiableAt_one χ (sum_coefficients_eq_zero χ h), fun h ↦ ?_⟩
  rw [pair_g₀]
  have h2 : ∑ i : (Fin χ.period × Fin χ.period) × Fin 2, coefficients χ i.1 =
      2 * ∑ ab, coefficients χ ab := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [← Finset.mul_sum]
  rw [h2]
  have hN : (0 : ℝ) < χ.period := Nat.cast_pos.mpr χ.period_pos
  have hc1 : ((((χ.period : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (pow_pos hN 2) _).ne'
  have hc2 : (((3 * (χ.period : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (mul_pos (by norm_num : (0 : ℝ) < 3) (pow_pos hN 2)) _).ne'
  have hπ : (π : ℂ) ^ (1 : ℂ) ≠ 0 := by
    rw [Complex.cpow_one]; exact_mod_cast Real.pi_ne_zero
  have hΓ : (Gamma 1)⁻¹ ≠ 0 := by simp
  have := sum_coefficients_ne_zero χ h
  simp only [one_mul]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hπ hΓ)
    (mul_ne_zero (mul_ne_zero two_ne_zero this) (mul_ne_zero hc1 hc2))) (by norm_num)

end

end HKCopy.SevenEighths.HKReview

#print axioms HKCopy.SevenEighths.HKReview.LFunction_hasSum
#print axioms HKCopy.SevenEighths.HKReview.LFunction_hasSum_O
#check @HKCopy.SevenEighths.HKReview.LFunction_hasSum_O
#print axioms HKCopy.SevenEighths.HKReview.LFunction_differentiableAt
#print axioms HKCopy.SevenEighths.HKReview.LFunction_differentiableAt_one
#print axioms HKCopy.SevenEighths.HKReview.LFunction_unitCharacter_hasSum
#print axioms HKCopy.SevenEighths.HKReview.LFunction_residue
#print axioms HKCopy.SevenEighths.HKReview.pole_iff
