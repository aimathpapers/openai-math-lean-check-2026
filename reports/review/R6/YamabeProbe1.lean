/-
R6 review probe for ComparatorChallenges/YamabeFamily.lean (theorem OAI.Yamabe.family).
Imports only Mathlib. The challenge definitions (YamabeFamily.lean lines 12-115) are copied
verbatim (namespace changed; `module`/`public`/`@[expose]` dropped). `SmoothConjectureFor` is
copied verbatim from ComparatorChallenges/SmoothPoincare.lean lines 30-39.
-/
import Mathlib

noncomputable section

open scoped Manifold Topology ContDiff
open MeasureTheory

namespace R6Probe.Yamabe

/-! ## Verbatim copy of the challenge definitions -/

abbrev Coord4 := EuclideanSpace ℝ (Fin 4)

abbrev Sphere4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)

/-- Exoticity is unoriented. The homeomorphism also implies compactness,
Hausdorff separation and second countability. -/
def ExoticFourSphere (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X] : Prop :=
  IsManifold (𝓡 4) ∞ X ∧ Nonempty (X ≃ₜ Sphere4) ∧ ¬ Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4)

section

variable (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X]
  [IsManifold (𝓡 4) ∞ X]

/-- Mathlib smooth Riemannian metric on a four-manifold. -/
abbrev SmoothMetric :=
  Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ Coord4 (TangentSpace (𝓡 4) (M := X))

variable {X}

namespace SmoothMetric

/-- Standard coordinate vector. -/
def e (i : Fin 4) : Coord4 := EuclideanSpace.single i 1

/-- A four-by-four real matrix. -/
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- Metric components in a chart. Evaluate at `y` in its target. -/
def coeff (g : SmoothMetric X) (x : X) (y : Coord4) : Mat :=
  let ψ := (chartAt Coord4 x).symm
  let dψ := mfderiv (𝓡 4) (𝓡 4) ψ y
  Matrix.of fun i j ↦ g.inner (ψ y) (dψ (e i)) (dψ (e j))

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

/-- Scalar curvature (round sphere positive). -/
def scalarCurvature (g : SmoothMetric X) (x : X) : ℝ :=
  let y := chartAt Coord4 x x
  let h := g.coeff x
  ∑ i, ∑ j, (h y)⁻¹ i j * ricci h i j y

/-- |du|². -/
def gradSq (g : SmoothMetric X) (u : X → ℝ) (x : X) : ℝ :=
  let y := chartAt Coord4 x x
  let f := u ∘ (chartAt Coord4 x).symm
  ∑ i, ∑ j, (g.coeff x y)⁻¹ i j * partialCoord i f y * partialCoord j f y

variable [MeasurableSpace X]

/-- A measure is the volume measure if its coordinate expression in each
chart is sqrt(det g) times Lebesgue measure. -/
def IsVolume (g : SmoothMetric X) (μ : Measure X) : Prop :=
  ∀ (x : X) (s : Set Coord4), MeasurableSet s → s ⊆ (chartAt Coord4 x).target →
    μ ((chartAt Coord4 x).symm '' s) =
      ∫⁻ y in s, ENNReal.ofReal (Real.sqrt (g.coeff x y).det)

/-- Volume measure (when volume exists and is unique). -/
def vol (g : SmoothMetric X) : Measure X :=
  Classical.epsilon g.IsVolume

/-- ‖R⁻‖₂. -/
def negNorm (g : SmoothMetric X) : ℝ :=
  Real.sqrt (∫ x, (max (-g.scalarCurvature x) 0) ^ 2 ∂g.vol)

/-- Four-dimensional Yamabe quotient, to be evaluated on smooth positive u. -/
def yamabeQuotient (g : SmoothMetric X) (u : X → ℝ) : ℝ :=
  (∫ x, 6 * g.gradSq u x + g.scalarCurvature x * (u x) ^ 2 ∂g.vol) /
    Real.sqrt (∫ x, (u x) ^ 4 ∂g.vol)

/-- Infimum of Yamabe quotient on smooth positive functions. -/
def yamabeConstant (g : SmoothMetric X) : EReal :=
  ⨅ (u : X → ℝ) (_ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (_ : ∀ x, 0 < u x), (g.yamabeQuotient u : EReal)

end SmoothMetric

variable (X) [MeasurableSpace X]

/-- The supremum of the Yamabe constants over all smooth metrics. -/
def yamabeInvariant : EReal :=
  ⨆ g : SmoothMetric X, g.yamabeConstant

/-- Uniform curvature and Yamabe bounds, including uniqueness of the volume measure. -/
def YamabeBounds (c : ℝ) : Prop :=
  (∀ g : SmoothMetric X, (∃! μ, g.IsVolume μ) ∧ c ≤ g.negNorm) ∧
    ((-8 * Real.sqrt 2 * Real.pi : ℝ) : EReal) ≤ yamabeInvariant X ∧
    yamabeInvariant X ≤ ((-c : ℝ) : EReal)

end

/-- The challenge theorem statement (YamabeFamily.lean lines 121-129), as a Prop. -/
def FamilyStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧
  ∃ (X : ℕ → Type)
    (_ : ∀ i, TopologicalSpace (X i))
    (_ : ∀ i, ChartedSpace Coord4 (X i))
    (_ : ∀ i, IsManifold (𝓡 4) ∞ (X i))
    (_ : ∀ i, MeasurableSpace (X i))
    (_ : ∀ i, BorelSpace (X i)),
    (∀ i, ExoticFourSphere (X i) ∧ YamabeBounds (X i) c) ∧
    ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₘ⟮𝓡 4, 𝓡 4⟯ X j)

end R6Probe.Yamabe

/-! ## Verbatim copy of the SmoothPoincare challenge definition -/

universe u

namespace R6Probe.SmoothPoincare

open scoped Manifold ContDiff ContinuousMap

local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

local macro:max "𝕊" noWs n:superscript(term) : term =>
  `(Metric.sphere (0 : EuclideanSpace ℝ (Fin ($(⟨n.raw[0]⟩) + 1))) 1)

/-- Every Hausdorff smooth manifold of dimension `n` homotopy equivalent to the
standard sphere is diffeomorphic to it. -/
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)

/-- The two challenges use the same target sphere (same type, same instances). -/
theorem sphere4_eq_macro : R6Probe.Yamabe.Sphere4 = ↥𝕊⁴ := rfl

end R6Probe.SmoothPoincare

namespace R6Probe.Yamabe

open SmoothPoincare

/-! ## 1. Notation and instance checks -/

/-- `≃ₘ⟮𝓡 4, 𝓡 4⟯` is the C^∞ Mathlib `Diffeomorph` (`((⊤ : ℕ∞) : WithTop ℕ∞)`, not `ω`). -/
theorem diffeo_notation_is_Cinfty (X Y : Type) [TopologicalSpace X] [ChartedSpace Coord4 X]
    [TopologicalSpace Y] [ChartedSpace Coord4 Y] :
    (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Y) =
      Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) X Y ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl

/-- `ExoticFourSphere` unfolds to the notation-free statement (C^∞ atlas, Mathlib
homeomorphism to the unit sphere in ℝ⁵, no C^∞ diffeomorphism to it). -/
theorem exotic_unfold (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X] :
    ExoticFourSphere X ↔
      (IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ((⊤ : ℕ∞) : WithTop ℕ∞) X ∧
        Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∧
        ¬ Nonempty (Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
          (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) X
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ((⊤ : ℕ∞) : WithTop ℕ∞))) :=
  Iff.rfl

#synth ChartedSpace Coord4 Sphere4
#synth IsManifold (𝓡 4) ∞ Sphere4
#synth T2Space Sphere4
#synth CompactSpace Sphere4

/-! ## 2. The exoticity predicate is not trivially true -/

/-- The standard sphere is not exotic (identity diffeomorphism). -/
theorem sphere4_not_exotic : ¬ ExoticFourSphere Sphere4 :=
  fun h ↦ h.2.2 ⟨Diffeomorph.refl (𝓡 4) Sphere4 ∞⟩

/-- A manifold diffeomorphic to the standard sphere is not exotic. -/
theorem not_exotic_of_diffeo (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X]
    (φ : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4) : ¬ ExoticFourSphere X :=
  fun h ↦ h.2.2 ⟨φ⟩

/-! ## 3. Relation to the SmoothPoincare challenge -/

/-- Any exotic four-sphere in the sense of the challenge refutes the (Formal Conjectures)
smooth Poincaré conjecture in dimension four, at universe 0. -/
theorem exotic_refutes_smoothPoincare (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X]
    (h : ExoticFourSphere X) : ¬ SmoothConjectureFor.{0} 4 := by
  intro hc
  obtain ⟨hm, ⟨e⟩, hnd⟩ := h
  haveI : T2Space X := e.isEmbedding.t2Space
  exact hnd (hc X e.toHomotopyEquiv)

/-- Hence the YamabeFamily statement implies the SmoothPoincare statement (universe 0). -/
theorem family_refutes_smoothPoincare (h : FamilyStatement) : ¬ SmoothConjectureFor.{0} 4 := by
  obtain ⟨_, _, X, iT, iC, _, _, _, hX, _⟩ := h
  exact @exotic_refutes_smoothPoincare (X 0) (iT 0) (iC 0) (hX 0).1

/-! ## 4. YamabeBounds: consistency and non-degeneracy -/

section Bounds

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord4 X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X]

/-- The two Yamabe bounds force `c ≤ 8√2π`. -/
theorem c_le_of_bounds {c : ℝ} (h : YamabeBounds X c) : c ≤ 8 * Real.sqrt 2 * Real.pi := by
  have h1 : (((-8 * Real.sqrt 2 * Real.pi : ℝ)) : EReal) ≤ ((-c : ℝ) : EReal) := h.2.1.trans h.2.2
  have h2 : (-8 * Real.sqrt 2 * Real.pi : ℝ) ≤ -c := EReal.coe_le_coe_iff.mp h1
  linarith

/-- Under the bounds the Yamabe invariant is a finite extended real. -/
theorem yamabeInvariant_finite {c : ℝ} (h : YamabeBounds X c) :
    yamabeInvariant X ≠ ⊥ ∧ yamabeInvariant X ≠ ⊤ :=
  ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h.2.1, ne_top_of_le_ne_top (EReal.coe_ne_top _) h.2.2⟩

/-- The chosen `vol` satisfies the volume characterisation once a volume exists. -/
theorem vol_isVolume (g : SmoothMetric X) (h : ∃! μ, g.IsVolume μ) : g.IsVolume g.vol :=
  Classical.epsilon_spec h.exists

/-- The infimum defining the Yamabe constant ranges over a nonempty set (`u = 1`). -/
theorem yamabeConstant_le_one (g : SmoothMetric X) :
    g.yamabeConstant ≤ (g.yamabeQuotient (fun _ ↦ 1) : EReal) :=
  iInf_le_of_le (fun _ ↦ (1 : ℝ)) (iInf_le_of_le contMDiff_const
    (iInf_le_of_le (fun _ ↦ one_pos) le_rfl))

/-- The curvature gap cannot hold through a junk value: for every metric the integrand
`(R⁻)²` is integrable with positive integral, and the scalar curvature is negative
somewhere. -/
theorem negNorm_gap_nondegenerate {c : ℝ} (hc : 0 < c) (h : YamabeBounds X c)
    (g : SmoothMetric X) :
    Integrable (fun x ↦ (max (-g.scalarCurvature x) 0) ^ 2) g.vol ∧
      0 < ∫ x, (max (-g.scalarCurvature x) 0) ^ 2 ∂g.vol ∧
      ∃ x, g.scalarCurvature x < 0 := by
  have hg := (h.1 g).2
  unfold SmoothMetric.negNorm at hg
  have hI : 0 < ∫ x, (max (-g.scalarCurvature x) 0) ^ 2 ∂g.vol := by
    by_contra hle
    push_neg at hle
    rw [Real.sqrt_eq_zero'.mpr hle] at hg
    linarith
  refine ⟨Integrable.of_integral_ne_zero hI.ne', hI, ?_⟩
  by_contra hne
  push_neg at hne
  have hz : (fun x ↦ (max (-g.scalarCurvature x) 0) ^ 2) = fun _ ↦ (0 : ℝ) := by
    funext x
    rw [max_eq_right (by linarith [hne x])]
    norm_num
  rw [hz] at hI
  simp at hI

/-- The upper Yamabe bound cannot hold through a junk value: for every metric there is a
smooth positive `u` whose Yamabe numerator is a genuinely negative (hence integrable)
integral and whose `∫ u⁴` is positive. -/
theorem yamabe_upper_nondegenerate {c : ℝ} (hc : 0 < c) (h : YamabeBounds X c)
    (g : SmoothMetric X) :
    ∃ u : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ x, 0 < u x) ∧
      Integrable (fun x ↦ 6 * g.gradSq u x + g.scalarCurvature x * (u x) ^ 2) g.vol ∧
      (∫ x, 6 * g.gradSq u x + g.scalarCurvature x * (u x) ^ 2 ∂g.vol) < 0 ∧
      0 < ∫ x, (u x) ^ 4 ∂g.vol := by
  have hle : g.yamabeConstant ≤ ((-c : ℝ) : EReal) :=
    (le_iSup (fun g : SmoothMetric X ↦ g.yamabeConstant) g).trans h.2.2
  have hlt : g.yamabeConstant < ((0 : ℝ) : EReal) :=
    hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  unfold SmoothMetric.yamabeConstant at hlt
  obtain ⟨u, hu⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hs, hu⟩ := iInf_lt_iff.mp hu
  obtain ⟨hp, hu⟩ := iInf_lt_iff.mp hu
  have hq : g.yamabeQuotient u < 0 := EReal.coe_lt_coe_iff.mp hu
  unfold SmoothMetric.yamabeQuotient at hq
  rcases div_neg_iff.mp hq with ⟨_, hneg⟩ | ⟨hnum, hden⟩
  · exact absurd hneg (not_lt.mpr (Real.sqrt_nonneg _))
  · exact ⟨u, hs, hp, Integrable.of_integral_ne_zero hnum.ne, hnum, Real.sqrt_pos.mp hden⟩

end Bounds

#print axioms diffeo_notation_is_Cinfty
#print axioms exotic_unfold
#print axioms R6Probe.SmoothPoincare.sphere4_eq_macro
#print axioms sphere4_not_exotic
#print axioms exotic_refutes_smoothPoincare
#print axioms family_refutes_smoothPoincare
#print axioms c_le_of_bounds
#print axioms yamabeInvariant_finite
#print axioms vol_isVolume
#print axioms yamabeConstant_le_one
#print axioms negNorm_gap_nondegenerate
#print axioms yamabe_upper_nondegenerate

end R6Probe.Yamabe
