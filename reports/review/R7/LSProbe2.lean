import Mathlib

/-!
R7 review probe 2 for ComparatorChallenges/LocalSmoothing.lean (family 079).
Definitions copied verbatim from the challenge (namespace renamed). Mathlib only.
Checks that the Fourier-side operators are not junk on Schwartz data:
`angularFourier f ξ = 𝓕 f (ξ / 2π)` (Mathlib convention), the integrands fed to
`angularInverse` are integrable (no junk-zero Bochner integral), the normalisations are
mutually inverse (`halfWaveIntegral 0 f = f`, `besselPotential 0 f = f`), and the
spherical extension of the constant `1` at the origin is the total surface measure.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal FourierTransform

noncomputable section

namespace R7LSProbe2

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x

def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ

def halfWaveIntegral {n : ℕ} (t : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    angularFourier f ξ)

def besselPotential {n : ℕ} (s : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • angularFourier f ξ)

namespace Implications

/-- Surface measure on the unit sphere, viewed as a measure on ambient space. -/
def sphereMeasure (n : ℕ) : Measure (Space n) :=
  (volume : Measure (Space n)).toSphere.map Subtype.val

def sphericalExtension {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂sphereMeasure n

def bochnerRieszSymbol {n : ℕ} (δ R : ℝ) (ξ : Space n) : ℝ :=
  (max (1 - (‖ξ‖ / R) ^ 2) 0) ^ δ

def bochnerRiesz {n : ℕ} (δ R : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ bochnerRieszSymbol δ R ξ • angularFourier f ξ)

end Implications

open Implications

/-- The challenge's angular Fourier transform is Mathlib's `𝓕` evaluated at `ξ / (2π)`. -/
theorem angularFourier_eq {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    angularFourier f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [Real.fourier_eq']
  unfold angularFourier
  congr 1
  ext x
  rw [smul_eq_mul]
  have hr : -2 * Real.pi * inner ℝ x ((2 * Real.pi)⁻¹ • ξ) = -inner ℝ x ξ := by
    rw [real_inner_smul_right]
    field_simp
  rw [hr]
  push_cast
  ring_nf

theorem schwartz_fourier_integrable {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    Integrable (𝓕 (f : Space n → ℂ)) := by
  have h := (𝓕 f).integrable (μ := (volume : Measure (Space n)))
  rwa [SchwartzMap.fourier_coe] at h

theorem angularFourier_integrable {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    Integrable (angularFourier (f : Space n → ℂ)) := by
  have : angularFourier (f : Space n → ℂ) =
      fun ξ => 𝓕 (f : Space n → ℂ) ((2 * Real.pi)⁻¹ • ξ) := funext (angularFourier_eq _)
  rw [this]
  exact (schwartz_fourier_integrable f).comp_smul (by positivity)

/-- The half-wave integrand is integrable for every time `t`: `angularInverse` is the
honest Bochner integral, not the junk value `0`. -/
theorem halfWave_integrand_integrable {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    Integrable (fun ξ : Space n ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      angularFourier (f : Space n → ℂ) ξ) := by
  refine (angularFourier_integrable f).bdd_mul (c := 1) ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Filter.Eventually.of_forall (fun ξ => ?_)
    rw [show -Complex.I * ((t * ‖ξ‖ : ℝ) : ℂ) = ((-(t * ‖ξ‖) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Same for the Bochner–Riesz integrand (any `δ ≥ 0`, any `R`). -/
theorem br_integrand_integrable {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (R : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    Integrable (fun ξ : Space n ↦
      bochnerRieszSymbol δ R ξ • angularFourier (f : Space n → ℂ) ξ) := by
  refine (angularFourier_integrable f).bdd_smul (φ := fun ξ : Space n => bochnerRieszSymbol δ R ξ)
    1 ?_ ?_
  · unfold bochnerRieszSymbol
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine Filter.Eventually.of_forall (fun ξ => ?_)
    unfold bochnerRieszSymbol
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    refine Real.rpow_le_one (le_max_right _ _) (max_le ?_ zero_le_one) hδ
    have := sq_nonneg (‖ξ‖ / R)
    linarith

/-- Fourier inversion with the challenge's normalisation. -/
theorem angularInverse_angularFourier {n : ℕ} (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    angularInverse (angularFourier (f : Space n → ℂ)) x = f x := by
  have hc0 : (2 * Real.pi) ≠ 0 := by positivity
  have h := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Space n))
    (fun ξ : Space n => Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
      angularFourier (f : Space n → ℂ) ξ) (2 * Real.pi)
  rw [finrank_euclideanSpace_fin] at h
  beta_reduce at h
  have h2 : (∫ η : Space n, Complex.exp (Complex.I * ((inner ℝ x ((2 * Real.pi) • η) : ℝ) : ℂ)) *
      angularFourier (f : Space n → ℂ) ((2 * Real.pi) • η)) = 𝓕⁻ (𝓕 (f : Space n → ℂ)) x := by
    rw [Real.fourierInv_eq']
    congr 1
    ext η
    rw [angularFourier_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_eq_mul,
      real_inner_smul_right, real_inner_comm]
    congr 2
    push_cast
    ring
  rw [h2] at h
  have hinv : 𝓕⁻ (𝓕 (f : Space n → ℂ)) x = f x :=
    MeasureTheory.Integrable.fourierInv_fourier_eq f.integrable (schwartz_fourier_integrable f)
      f.continuous.continuousAt
  rw [hinv] at h
  unfold angularInverse
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
  rw [abs_inv, abs_of_pos hpos] at h
  exact h.symm

/-- At time `0` the challenge's half-wave operator is the identity on Schwartz data. -/
theorem halfWave_zero {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    halfWaveIntegral 0 (f : Space n → ℂ) = f := by
  funext x
  unfold halfWaveIntegral
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  exact angularInverse_angularFourier f x

/-- `J^0 = id` on Schwartz data. -/
theorem bessel_zero {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    besselPotential 0 (f : Space n → ℂ) = f := by
  funext x
  unfold besselPotential
  simp only [zero_div, Real.rpow_zero, one_smul]
  exact angularInverse_angularFourier f x

/-- Extension of the constant `1` at the origin is the total surface measure. -/
theorem sphericalExtension_one_zero (n : ℕ) :
    sphericalExtension (fun _ : Space n => (1 : ℂ)) 0 =
      ((sphereMeasure n).real Set.univ : ℂ) := by
  unfold sphericalExtension
  simp

theorem sphereMeasure_real_univ (n : ℕ) :
    (sphereMeasure n).real Set.univ = n * (volume : Measure (Space n)).real (Metric.ball 0 1) := by
  unfold sphereMeasure
  rw [measureReal_def, Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  simp [measureReal_def]

theorem sphericalExtension_one_zero_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    sphericalExtension (fun _ : Space n => (1 : ℂ)) 0 ≠ 0 := by
  rw [sphericalExtension_one_zero, sphereMeasure_real_univ, Complex.ofReal_ne_zero]
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : 0 < (volume : Measure (Space n)).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  positivity

end R7LSProbe2

#print axioms R7LSProbe2.angularFourier_eq
#print axioms R7LSProbe2.halfWave_integrand_integrable
#print axioms R7LSProbe2.br_integrand_integrable
#print axioms R7LSProbe2.angularInverse_angularFourier
#print axioms R7LSProbe2.halfWave_zero
#print axioms R7LSProbe2.bessel_zero
#print axioms R7LSProbe2.sphericalExtension_one_zero_ne_zero
