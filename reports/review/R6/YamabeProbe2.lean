/-
R6 review probe 2 for ComparatorChallenges/YamabeFamily.lean: sign and normalisation of the
challenge's coordinate curvature formulas. Imports only Mathlib. `Coord4`, `e`, `Mat`,
`partialCoord`, `christoffel`, `ricci` are copied verbatim from the challenge (lines 12, 35-61);
the final contraction `∑ i, ∑ j, (h y)⁻¹ i j * ricci h i j y` is verbatim the body of the
challenge's `scalarCurvature` (line 67) with `h := g.coeff x`.

Test metric: the conformally flat metric `h(y) = exp(y₀²) · δ = e^{2f} δ` with `f = y₀²/2`.
Textbook value (conformal change of the flat metric, n = 4):
  R = e^{-2f} (-2(n-1) Δf - (n-1)(n-2) |∇f|²) = e^{-y₀²} (-6 - 6 y₀²).
Both the derivative terms (Δf = 1) and the quadratic terms (|∇f|² = y₀²) contribute, so a
sign error in either part of the Ricci formula, or a wrong factor in Christoffel, changes it.
-/
import Mathlib

noncomputable section

open scoped Manifold Topology ContDiff

namespace R6Probe.YamabeCurv

abbrev Coord4 := EuclideanSpace ℝ (Fin 4)

namespace SmoothMetric

/-- Standard coordinate vector. -/
def e (i : Fin 4) : Coord4 := EuclideanSpace.single i 1

/-- A four-by-four real matrix. -/
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- Coordinate derivative ∂ᵢ f. -/
def partialCoord (i : Fin 4) (f : Coord4 → ℝ) (y : Coord4) : ℝ :=
  fderiv ℝ f y (e i)

/-- Christoffel symbol Γᵏᵢⱼ of metric with coefficients h. -/
def christoffel (h : Coord4 → Mat) (k i j : Fin 4) (y : Coord4) : ℝ :=
  ∑ l, (h y)⁻¹ k l *
    (partialCoord i (fun z ↦ h z l j) y +
     partialCoord j (fun z ↦ h z i l) y -
     partialCoord l (fun z ↦ h z i j) y) / 2

/-- Ricci component trace(w ↦ R(w, ∂ᵢ)∂ⱼ) in coordinates. -/
def ricci (h : Coord4 → Mat) (i j : Fin 4) (y : Coord4) : ℝ :=
  let Γ := christoffel h
  ∑ k, (partialCoord k (Γ k i j) y - partialCoord i (Γ k k j) y +
         ∑ l, (Γ k k l y * Γ l i j y - Γ k i l y * Γ l k j y))

end SmoothMetric

open SmoothMetric

/-- The coordinate function `y ↦ y₀`. -/
def p0 : Coord4 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)

lemma p0_e (i : Fin 4) : p0 (e i) = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [p0, e]

/-- Test metric coefficients `exp(y₀²) δ`. -/
def hF : Coord4 → Mat := fun y ↦ Real.exp (p0 y * p0 y) • (1 : Mat)

lemma hF_inv (y : Coord4) : (hF y)⁻¹ = (Real.exp (p0 y * p0 y))⁻¹ • (1 : Mat) := by
  apply Matrix.inv_eq_left_inv
  have hne : Real.exp (p0 y * p0 y) ≠ 0 := (Real.exp_pos _).ne'
  simp [hF, smul_smul, inv_mul_cancel₀ hne]

lemma hasFDerivAt_F (y : Coord4) :
    HasFDerivAt (fun z : Coord4 ↦ Real.exp (p0 z * p0 z))
      (Real.exp (p0 y * p0 y) • (p0 y • p0 + p0 y • p0)) y :=
  (p0.hasFDerivAt.mul p0.hasFDerivAt).exp

lemma partial_hF (i l j : Fin 4) (y : Coord4) :
    partialCoord i (fun z ↦ hF z l j) y =
      Real.exp (p0 y * p0 y) * (2 * p0 y * (if l = j ∧ i = 0 then 1 else 0)) := by
  unfold partialCoord
  by_cases hlj : l = j
  · have hfun : (fun z ↦ hF z l j) = fun z ↦ Real.exp (p0 z * p0 z) := by
      funext z; simp [hF, Matrix.one_apply, hlj]
    rw [hfun, (hasFDerivAt_F y).fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, p0_e,
      hlj, true_and]
    ring
  · have hfun : (fun z ↦ hF z l j) = fun _ ↦ (0 : ℝ) := by
      funext z; simp [hF, Matrix.one_apply, hlj]
    rw [hfun]
    simp [hlj]

lemma sum_scalar (c : ℝ) (k : Fin 4) (X : Fin 4 → ℝ) :
    ∑ l, (c • (1 : Mat)) k l * X l = c * X k := by
  simp [Matrix.smul_apply, Matrix.one_apply]

/-- Expected Christoffel symbols `y₀ (δₖⱼδᵢ₀ + δᵢₖδⱼ₀ - δᵢⱼδₖ₀)`. -/
def Γ0 (k i j : Fin 4) : ℝ :=
  (if k = j ∧ i = 0 then 1 else 0) + (if i = k ∧ j = 0 then 1 else 0) -
    (if i = j ∧ k = 0 then 1 else 0)

lemma christoffel_hF (k i j : Fin 4) (y : Coord4) :
    christoffel hF k i j y = p0 y * Γ0 k i j := by
  have hne : Real.exp (p0 y * p0 y) ≠ 0 := (Real.exp_pos _).ne'
  unfold christoffel
  simp only [hF_inv, partial_hF, mul_div_assoc]
  rw [sum_scalar]
  unfold Γ0
  field_simp

lemma christoffel_hF_fun (k i j : Fin 4) :
    christoffel hF k i j = fun z ↦ p0 z * Γ0 k i j :=
  funext fun z ↦ christoffel_hF k i j z

lemma partial_linear (c : ℝ) (k : Fin 4) (y : Coord4) :
    partialCoord k (fun z ↦ p0 z * c) y = c * (if k = 0 then 1 else 0) := by
  unfold partialCoord
  rw [(p0.hasFDerivAt.mul_const c).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, p0_e]

/-- Ricci tensor of the test metric: `-2δᵢ₀δⱼ₀ - δᵢⱼ + y₀² (2δᵢ₀δⱼ₀ - 2δᵢⱼ)`, which is the
textbook `-(n-2)(Hess f - df⊗df) - (Δf + (n-2)|df|²) δ` for `f = y₀²/2`, `n = 4`. -/
lemma ricci_hF (i j : Fin 4) (y : Coord4) :
    ricci hF i j y = -2 * (if i = 0 ∧ j = 0 then 1 else 0) - (if i = j then 1 else 0)
      + p0 y ^ 2 * (2 * (if i = 0 ∧ j = 0 then 1 else 0) - 2 * (if i = j then 1 else 0)) := by
  unfold ricci
  simp only [christoffel_hF_fun, christoffel_hF, partial_linear]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, Γ0] <;> ring

/-- The challenge's scalar-curvature contraction on the test metric equals the textbook value
`e^{-y₀²}(-6 - 6y₀²)` (negative, with both derivative and quadratic parts). -/
theorem scalar_hF (y : Coord4) :
    ∑ i, ∑ j, (hF y)⁻¹ i j * ricci hF i j y =
      -6 * (1 + p0 y ^ 2) * (Real.exp (p0 y * p0 y))⁻¹ := by
  simp only [hF_inv, ricci_hF, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp [Fin.sum_univ_four]
  ring

#print axioms christoffel_hF
#print axioms ricci_hF
#print axioms scalar_hF

end R6Probe.YamabeCurv
