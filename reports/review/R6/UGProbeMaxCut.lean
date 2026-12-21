import Mathlib

/-! R6 statement-fidelity probe for `OAI.OptimalMaxCut.main` (family 102).
Definitions below are copied verbatim from `ComparatorChallenges/OptimalMaxCut.lean`
(lines 91-93 and 101-114); nothing from OAI is imported. No sorry / axiom / native_decide. -/

namespace R6Probe.MaxCut

open scoped BigOperators

/-- The exact Goemans–Williamson ratio, as an infimum over -1 ≤ ρ < 1. -/
noncomputable def alphaGW : ℝ :=
  sInf ((fun ρ : ℝ => 2 * Real.arccos ρ / (Real.pi * (1 - ρ))) ''
    Set.Ico (-1 : ℝ) 1)

/-- A finite simple unweighted graph with its full Boolean adjacency table. -/
structure Graph where
  vertices : ℕ
  adj : Fin vertices → Fin vertices → Bool
  symmetric : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Each unordered distinct edge crossing the cut is counted exactly once. -/
def Graph.cutSize (G : Graph) (cut : Fin G.vertices → Bool) : ℕ :=
  ∑ u : Fin G.vertices, ∑ v : Fin G.vertices,
    if u < v ∧ G.adj u v = true ∧ cut u ≠ cut v then 1 else 0

/-- The maximum over all Boolean cuts of the finite vertex set. -/
def Graph.maxCut (G : Graph) : ℕ :=
  (Finset.univ.image G.cutSize).sup id

/-! ## (P1) The GW constant: the set is bounded below, so `sInf` is a true infimum,
and `3/4 ≤ alphaGW ≤ 3/(2+√2) < 0.8787`. -/

/-- Every value of the GW ratio on `[-1,1)` is at least `3/4`. -/
theorem ratio_ge (ρ : ℝ) (h1 : -1 ≤ ρ) (h2 : ρ < 1) :
    (3 / 4 : ℝ) ≤ 2 * Real.arccos ρ / (Real.pi * (1 - ρ)) := by
  have hpi3 := Real.pi_gt_three
  have hpi315 := Real.pi_lt_d2
  have hden : 0 < Real.pi * (1 - ρ) := mul_pos Real.pi_pos (by linarith)
  rw [le_div_iff₀ hden]
  have hθ0 : 0 ≤ Real.arccos ρ := Real.arccos_nonneg ρ
  have hθπ : Real.arccos ρ ≤ Real.pi := Real.arccos_le_pi ρ
  have hcos : Real.cos (Real.arccos ρ) = ρ := Real.cos_arccos h1 h2.le
  set θ := Real.arccos ρ with hθ
  rcases le_total θ (Real.pi / 2) with hle | hge
  · have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
    rw [hcos] at hc
    have h1' : 1 - ρ ≤ θ ^ 2 / 2 := by linarith
    have hπθ : Real.pi * θ ≤ Real.pi * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    have hπ2 : Real.pi * (Real.pi / 2) < 5 := by nlinarith
    have hkey : 0 ≤ θ * (16 - 3 * (Real.pi * θ)) := mul_nonneg hθ0 (by linarith)
    have hA : Real.pi * (1 - ρ) ≤ Real.pi * (θ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left h1' (by linarith)
    nlinarith [hA, hkey]
  · have hs := Real.sin_le (x := θ - Real.pi / 2) (by linarith)
    have hcc : Real.cos θ = - Real.sin (θ - Real.pi / 2) := by
      have := Real.cos_add_pi_div_two (θ - Real.pi / 2)
      rw [sub_add_cancel] at this
      exact this
    rw [hcos] at hcc
    have h1' : 1 - ρ ≤ 1 + (θ - Real.pi / 2) := by linarith
    have hB : Real.pi * (1 - ρ) ≤ Real.pi * (1 + (θ - Real.pi / 2)) :=
      mul_le_mul_of_nonneg_left h1' (by linarith)
    have hC : 0 ≤ (3 * Real.pi - 8) * (Real.pi - θ) := mul_nonneg (by linarith) (by linarith)
    have hD : 0 ≤ Real.pi * (10 - 3 * Real.pi) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hB, hC, hD]

theorem gw_set_bddBelow :
    BddBelow ((fun ρ : ℝ => 2 * Real.arccos ρ / (Real.pi * (1 - ρ))) '' Set.Ico (-1 : ℝ) 1) :=
  ⟨3 / 4, by rintro x ⟨ρ, ⟨h1, h2⟩, rfl⟩; exact ratio_ge ρ h1 h2⟩

theorem alphaGW_ge : (3 / 4 : ℝ) ≤ alphaGW := by
  apply le_csInf
  · exact ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  · rintro x ⟨ρ, ⟨h1, h2⟩, rfl⟩
    exact ratio_ge ρ h1 h2

/-- At `ρ = cos(3π/4) = -√2/2` the ratio equals `3/(2+√2) ≈ 0.87868`. -/
theorem ratio_at :
    (fun ρ : ℝ => 2 * Real.arccos ρ / (Real.pi * (1 - ρ))) (-(√2 / 2)) = 3 / (2 + √2) := by
  have harc : Real.arccos (√2 / 2) = Real.pi / 4 := by
    rw [← Real.cos_pi_div_four]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hs : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hpi := Real.pi_pos
  simp only [Real.arccos_neg, harc]
  have h2 : (2 + √2) ≠ 0 := by positivity
  have h3 : Real.pi * (1 - -(√2 / 2)) ≠ 0 := by
    have : 0 < 1 - -(√2 / 2) := by linarith
    exact (mul_pos hpi this).ne'
  rw [div_eq_div_iff h3 h2]
  ring

theorem alphaGW_le : alphaGW ≤ 3 / (2 + √2) := by
  rw [← ratio_at]
  apply csInf_le gw_set_bddBelow
  have hs : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨-(√2 / 2), ⟨?_, ?_⟩, rfl⟩
  · nlinarith
  · linarith

theorem three_div_lt : 3 / (2 + √2) < (0.8787 : ℝ) := by
  have hs : (1.4142 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem alphaGW_bounds : (3 / 4 : ℝ) ≤ alphaGW ∧ alphaGW < 0.8787 :=
  ⟨alphaGW_ge, lt_of_le_of_lt alphaGW_le three_div_lt⟩

/-- The range `alphaGW < α ≤ 1` quantified in `MainStatement` is nonempty and contains
`0.8787`, which lies below the classical `16/17` bound (Håstad + TSSW). -/
theorem range_nonempty : alphaGW < (0.8787 : ℝ) ∧ (0.8787 : ℝ) ≤ 1 ∧ (0.8787 : ℝ) < 16 / 17 :=
  ⟨alphaGW_bounds.2, by norm_num, by norm_num⟩

/-! ## (P2) The YES/NO promise sets of `GapReduction α` are disjoint when `α ≤ 1`,
and an `α`-approximate cut decides the gap (this is the content of NP-hardness). -/

theorem promise_disjoint (α : ℝ) (y n : ℚ) (hα : α ≤ 1) (hy : 0 < y)
    (hgap : (n : ℝ) < α * (y : ℝ)) (x : ℝ) : ¬ ((y : ℝ) ≤ x ∧ x ≤ (n : ℝ)) := by
  rintro ⟨h1, h2⟩
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have : α * (y : ℝ) ≤ 1 * y := mul_le_mul_of_nonneg_right hα hy'.le
  linarith

/-- YES side: any cut of value `c ≥ α·maxCut` has `c/Q > noBound`. -/
theorem approx_decides_yes (α M c Q y n : ℝ) (hQ : 0 < Q) (hα0 : 0 ≤ α)
    (hc : α * M ≤ c) (hgap : n < α * y) (hy : y ≤ M / Q) : n < c / Q := by
  have h1 : α * y ≤ α * (M / Q) := mul_le_mul_of_nonneg_left hy hα0
  have h2 : α * M / Q ≤ c / Q := by gcongr
  rw [mul_div_assoc] at h2
  linarith

/-- NO side: any cut of value `c ≤ maxCut` has `c/Q ≤ noBound`. -/
theorem approx_decides_no (M c Q n : ℝ) (hQ : 0 < Q) (hc : c ≤ M) (hn : M / Q ≤ n) :
    c / Q ≤ n := by
  have : c / Q ≤ M / Q := by gcongr
  linarith

/-! ## (P3) `maxCut` is the usual maximum cut: the triangle has maximum cut 2. -/

def triangle : Graph where
  vertices := 3
  adj u v := decide (u ≠ v)
  symmetric u v := by simp [eq_comm]
  loopless u := by simp

theorem triangle_maxCut : triangle.maxCut = 2 := by decide

end R6Probe.MaxCut

#print axioms R6Probe.MaxCut.alphaGW_bounds
#print axioms R6Probe.MaxCut.range_nonempty
#print axioms R6Probe.MaxCut.promise_disjoint
#print axioms R6Probe.MaxCut.approx_decides_yes
#print axioms R6Probe.MaxCut.approx_decides_no
#print axioms R6Probe.MaxCut.triangle_maxCut
