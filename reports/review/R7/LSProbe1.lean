import Mathlib

/-!
R7 review probe 1 for ComparatorChallenges/LocalSmoothing.lean (family 079).
Definitions copied verbatim from the challenge (namespace renamed). Mathlib only.
Checks: sphere measure is the nonzero finite surface measure concentrated on the
sphere; IsKakeyaSet is satisfiable (closed unit ball, full dimension) and not trivial
(empty set fails); tubes have positive finite volume and the Kakeya maximal function
is genuinely >= 1 on the indicator of a tube; Bochner-Riesz symbol is the right
multiplier; exponent arithmetic matches the paper's thresholds.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace R7LSProbe1

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

namespace Implications

/-- Surface measure on the unit sphere, viewed as a measure on ambient space. -/
def sphereMeasure (n : ℕ) : Measure (Space n) :=
  (volume : Measure (Space n)).toSphere.map Subtype.val

def conjugateExponent (a : ℝ≥0∞) : ℝ :=
  if a = ∞ then 1 else a.toReal / (a.toReal - 1)

def bochnerRieszSymbol {n : ℕ} (δ R : ℝ) (ξ : Space n) : ℝ :=
  (max (1 - (‖ξ‖ / R) ^ 2) 0) ^ δ

def unitSegment {n : ℕ} (ω x : Space n) : Set (Space n) :=
  {y | ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y = x + t • ω}

/-- Open radius-`δ` neighbourhood of the unit segment in direction `ω`. -/
def tube {n : ℕ} (δ : ℝ) (ω x : Space n) : Set (Space n) :=
  ⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ

def kakeyaMaximal {n : ℕ} (δ : ℝ) (f : Space n → ℂ) (ω : Space n) : ℝ≥0∞ :=
  ⨆ x : Space n,
    (∫⁻ y in tube δ ω x, ‖f y‖ₑ) / volume (tube δ ω x)

def IsKakeyaSet {n : ℕ} (F : Set (Space n)) : Prop :=
  ∀ ω : Space n, ‖ω‖ = 1 → ∃ x, unitSegment ω x ⊆ F

end Implications

open Implications

/-! ### Sphere measure -/

theorem sphereMeasure_univ (n : ℕ) :
    sphereMeasure n Set.univ = n * volume (Metric.ball (0 : Space n) 1) := by
  unfold sphereMeasure
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  simp

theorem sphereMeasure_univ_pos_finite {n : ℕ} (hn : 1 ≤ n) :
    0 < sphereMeasure n Set.univ ∧ sphereMeasure n Set.univ < ∞ := by
  rw [sphereMeasure_univ]
  refine ⟨?_, ?_⟩
  · apply ENNReal.mul_pos
    · exact_mod_cast (show n ≠ 0 by omega)
    · exact (Metric.measure_ball_pos volume _ one_pos).ne'
  · exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) measure_ball_lt_top

theorem sphereMeasure_compl_sphere (n : ℕ) :
    sphereMeasure n (Metric.sphere (0 : Space n) 1)ᶜ = 0 := by
  unfold sphereMeasure
  rw [Measure.map_apply measurable_subtype_coe Metric.isClosed_sphere.measurableSet.compl]
  have : (Subtype.val ⁻¹' (Metric.sphere (0 : Space n) 1)ᶜ :
      Set (Metric.sphere (0 : Space n) 1)) = ∅ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
      not_not]
    exact hx
  rw [this, measure_empty]

/-! ### Kakeya sets -/

theorem closedBall_isKakeya (n : ℕ) : IsKakeyaSet (Metric.closedBall (0 : Space n) 1) := by
  intro ω hω
  refine ⟨0, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, zero_add, norm_smul, hω, mul_one,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ht.1, ht.2]

theorem dimH_closedBall (n : ℕ) : dimH (Metric.closedBall (0 : Space n) 1) = n := by
  rw [Real.dimH_of_nonempty_interior, finrank_euclideanSpace_fin]
  exact ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 one_pos)⟩

/-- The hypothesis of `kakeya` is satisfiable and the conclusion holds for the ball. -/
theorem kakeya_hyp_and_concl_for_ball (n : ℕ) :
    IsKakeyaSet (Metric.closedBall (0 : Space n) 1) ∧
      dimH (Metric.closedBall (0 : Space n) 1) = n :=
  ⟨closedBall_isKakeya n, dimH_closedBall n⟩

/-- The predicate is not trivially true. -/
theorem empty_not_kakeya {n : ℕ} (hn : 1 ≤ n) : ¬ IsKakeyaSet (∅ : Set (Space n)) := by
  intro h
  obtain ⟨x, hx⟩ := h (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) (by simp)
  have hmem : x ∈ unitSegment (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) x :=
    ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
  exact hx hmem

/-! ### Tubes and the Kakeya maximal function -/

theorem tube_isOpen {n : ℕ} (δ : ℝ) (ω x : Space n) : IsOpen (tube δ ω x) :=
  isOpen_biUnion (fun _ _ => Metric.isOpen_ball)

theorem ball_subset_tube {n : ℕ} {δ : ℝ} (ω x : Space n) :
    Metric.ball x δ ⊆ tube δ ω x := by
  intro y hy
  simp only [tube, Set.mem_iUnion]
  exact ⟨0, ⟨by norm_num, by norm_num⟩, by simpa using hy⟩

theorem tube_subset_ball {n : ℕ} {δ : ℝ} {ω : Space n} (hω : ‖ω‖ = 1) (x : Space n) :
    tube δ ω x ⊆ Metric.ball x (1 / 2 + δ) := by
  intro y hy
  simp only [tube, Set.mem_iUnion] at hy
  obtain ⟨t, ht, hy⟩ := hy
  rw [Metric.mem_ball] at hy ⊢
  have h2 : dist (x + t • ω) x ≤ 1 / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hω, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  calc dist y x ≤ dist y (x + t • ω) + dist (x + t • ω) x := dist_triangle _ _ _
    _ < 1 / 2 + δ := by linarith

theorem tube_volume_pos_finite {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {ω : Space n} (hω : ‖ω‖ = 1)
    (x : Space n) : volume (tube δ ω x) ≠ 0 ∧ volume (tube δ ω x) ≠ ∞ := by
  constructor
  · exact (lt_of_lt_of_le (Metric.measure_ball_pos volume x hδ)
      (measure_mono (ball_subset_tube ω x))).ne'
  · exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (tube_subset_ball hω x))

/-- The Kakeya maximal function of the indicator of a tube in direction `ω` is at least `1`
at `ω`: the operator is not a junk constant. -/
theorem kakeyaMaximal_indicator_tube_ge_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {ω : Space n}
    (hω : ‖ω‖ = 1) :
    1 ≤ kakeyaMaximal δ ((tube δ ω 0).indicator (fun _ => (1 : ℂ))) ω := by
  unfold kakeyaMaximal
  refine le_trans ?_ (le_iSup _ (0 : Space n))
  have hT := tube_volume_pos_finite hδ hω 0
  have h1 : ∀ᵐ y ∂(volume.restrict (tube δ ω 0)),
      ‖(tube δ ω 0).indicator (fun _ => (1 : ℂ)) y‖ₑ = 1 := by
    filter_upwards [ae_restrict_mem (tube_isOpen δ ω 0).measurableSet] with y hy
    simp [Set.indicator_of_mem hy]
  rw [lintegral_congr_ae h1]
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [ENNReal.div_self hT.1 hT.2]

/-! ### Bochner–Riesz symbol -/

theorem brSymbol_zero {n : ℕ} (δ R : ℝ) : bochnerRieszSymbol δ R (0 : Space n) = 1 := by
  simp [bochnerRieszSymbol]

theorem brSymbol_outside {n : ℕ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {ξ : Space n}
    (h : R ≤ ‖ξ‖) : bochnerRieszSymbol δ R ξ = 0 := by
  unfold bochnerRieszSymbol
  have h1 : 1 ≤ ‖ξ‖ / R := (one_le_div hR).2 h
  have h2 : 1 - (‖ξ‖ / R) ^ 2 ≤ 0 := by nlinarith
  rw [max_eq_right h2, Real.zero_rpow hδ.ne']

theorem brSymbol_inside {n : ℕ} (δ : ℝ) {R : ℝ} (hR : 0 < R) {ξ : Space n}
    (h : ‖ξ‖ < R) : bochnerRieszSymbol δ R ξ = (1 - ‖ξ‖ ^ 2 / R ^ 2) ^ δ := by
  unfold bochnerRieszSymbol
  have h1 : ‖ξ‖ / R < 1 := (div_lt_one hR).2 h
  have h0 : 0 ≤ ‖ξ‖ / R := div_nonneg (norm_nonneg _) hR.le
  have h2 : 0 ≤ 1 - (‖ξ‖ / R) ^ 2 := by nlinarith
  rw [max_eq_left h2, div_pow]

/-! ### Conjugate exponent and exponent arithmetic -/

theorem conj_two : conjugateExponent 2 = 2 := by
  simp [conjugateExponent]
  norm_num

theorem conj_top : conjugateExponent ∞ = 1 := by
  simp [conjugateExponent]

/-- At `a = ∞` the mixed condition is implied by `b > 2n/(n-1)`: the `a = ∞` case of
`spherical_restriction` is exactly the classical extension conjecture range. -/
theorem restriction_top_condition {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hb : 2 * (n : ℝ) / (n - 1) < b) :
    ((n : ℝ) + 1) / ((n : ℝ) - 1) * conjugateExponent ∞ < b := by
  rw [conj_top, mul_one]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  refine lt_of_le_of_lt ?_ hb
  rw [div_le_div_iff_of_pos_right hpos]
  linarith

/-- Local smoothing order equals `(n-1)(1/2-1/p) - 1/p` (fixed-time order minus `1/p`). -/
theorem ls_order (n p : ℝ) : (n - 1) / 2 - n / p = (n - 1) * (1 / 2 - 1 / p) - 1 / p := by
  ring

/-- The `1 / 2` literals in `stein_square` elaborate in `ℝ`; the threshold equals
`1/2 + s_+(p)` with `s_+(p) = max 0 ((n-1)/2 - n/p)`. -/
theorem stein_threshold (n : ℕ) (p : ℝ) :
    max (1 / 2) ((n : ℝ) * (1 / 2 - 1 / p)) =
      (0.5 : ℝ) + max 0 (((n : ℝ) - 1) / 2 - n / p) := by
  rw [← max_add_add_left]
  congr 1
  · norm_num
  · ring

/-- Bochner–Riesz threshold at `p = ∞` and `p = 1` is `(n-1)/2`, at `p = 2` it is `0`. -/
theorem br_threshold_top (n : ℕ) (hn : 1 ≤ n) :
    max ((n : ℝ) * |((∞ : ℝ≥0∞)⁻¹).toReal - 1 / 2| - 1 / 2) 0 = ((n : ℝ) - 1) / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_sub, abs_neg]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), max_eq_left (by linarith)]
  ring

theorem br_threshold_one (n : ℕ) (hn : 1 ≤ n) :
    max ((n : ℝ) * |((1 : ℝ≥0∞)⁻¹).toReal - 1 / 2| - 1 / 2) 0 = ((n : ℝ) - 1) / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [inv_one, ENNReal.toReal_one]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    max_eq_left (by linarith)]
  ring

theorem br_threshold_two (n : ℕ) :
    max ((n : ℝ) * |((2 : ℝ≥0∞)⁻¹).toReal - 1 / 2| - 1 / 2) 0 = 0 := by
  have : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by simp
  rw [this, sub_self, abs_zero, mul_zero]
  norm_num

/-- Critical exponent `2n/(n-1)` at `n = 3` is `3`, and the local smoothing order there is
`0` (so `euclidean_local_smoothing` at `n = 3, p = 3` is the critical `ε`-loss estimate). -/
theorem crit_n3 : 2 * ((3 : ℕ) : ℝ) / ((3 : ℕ) - 1) = 3 ∧
    max 0 ((((3 : ℕ) : ℝ) - 1) / 2 - ((3 : ℕ) : ℝ) / 3) = 0 := by
  norm_num

end R7LSProbe1

#print axioms R7LSProbe1.sphereMeasure_univ_pos_finite
#print axioms R7LSProbe1.sphereMeasure_compl_sphere
#print axioms R7LSProbe1.kakeya_hyp_and_concl_for_ball
#print axioms R7LSProbe1.empty_not_kakeya
#print axioms R7LSProbe1.kakeyaMaximal_indicator_tube_ge_one
#print axioms R7LSProbe1.brSymbol_zero
#print axioms R7LSProbe1.brSymbol_outside
#print axioms R7LSProbe1.brSymbol_inside
#print axioms R7LSProbe1.conj_two
#print axioms R7LSProbe1.restriction_top_condition
#print axioms R7LSProbe1.stein_threshold
#print axioms R7LSProbe1.br_threshold_top
#print axioms R7LSProbe1.br_threshold_one
#print axioms R7LSProbe1.br_threshold_two
#print axioms R7LSProbe1.crit_n3
