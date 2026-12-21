import Mathlib

/-! Probe 1 for challenge HoneycombBridgeMassSupport (family 237).
Definitions copied verbatim from ComparatorChallenges/HoneycombBridgeMassSupport.lean
(lines 8-69; `Port` omitted as unused), in a fresh namespace. Mathlib only.
Checks: kappa is the critical fugacity 1/sqrt(2+sqrt 2); the graph is the honeycomb
lattice (3 neighbours, all at distance 1/sqrt 3, symmetric); the start and end ports
of a strict bridge are unique; bridgeMass h > 0 for every h; the estimate forces
bridgeMass h -> 0. -/

namespace HoneycombProbe
open scoped ENNReal

abbrev Center := ℤ × ℤ × Bool

def up (i j : ℤ) : Center := (i, j, true)
def down (i j : ℤ) : Center := (i, j, false)

/-- Adjacency across a full triangular edge. -/
def Adj (v w : Center) : Prop :=
  if v.2.2 then
    w.2.2 = false ∧ ((w.1 = v.1 ∧ w.2.1 = v.2.1) ∨
      (w.1 = v.1 ∧ w.2.1 = v.2.1 - 1) ∨
      (w.1 = v.1 - 1 ∧ w.2.1 = v.2.1))
  else
    w.2.2 = true ∧ ((w.1 = v.1 ∧ w.2.1 = v.2.1) ∨
      (w.1 = v.1 ∧ w.2.1 = v.2.1 + 1) ∨
      (w.1 = v.1 + 1 ∧ w.2.1 = v.2.1))

noncomputable def rowSpacing : ℝ := Real.sqrt 3 / 2

/-- The fixed Euclidean embedding in the unit triangular tiling. -/
noncomputable def centerPosition (v : Center) : ℝ × ℝ :=
  if v.2.2 then
    ((v.1 : ℝ) + (v.2.1 : ℝ) / 2 + 1 / 2,
      rowSpacing * ((v.2.1 : ℝ) + 1 / 3))
  else
    ((v.1 : ℝ) + (v.2.1 : ℝ) / 2 + 1,
      rowSpacing * ((v.2.1 : ℝ) + 2 / 3))

/-- A simple center trace, with no premature boundary exit. -/
def IsTrace (D : Set Center) (p : List Center) : Prop :=
  p.Nodup ∧ p.IsChain Adj ∧ ∀ v ∈ p, v ∈ D

noncomputable def kappa : ℝ := (2 + Real.sqrt 2) ^ (-(1 : ℝ) / 2)

/-- Length counts centers; the port half-edges contribute no factors. -/
noncomputable def weight (p : List Center) : ℝ≥0∞ :=
  ENNReal.ofReal (kappa ^ p.length)

/-- The source's strip and tilt-compatible terminal support. -/
def strip (h : ℕ) : Set Center := {v | 0 ≤ v.2.1 ∧ v.2.1 < (h : ℤ)}
def StrictBridge (h : ℕ) :=
  {p : List Center // IsTrace (strip h) p ∧ p.head? = some (up 0 0) ∧
    ∃ i : ℤ, p.getLast? = some (down i ((h : ℤ) - 1))}
noncomputable def bridgeMass (h : ℕ) : ℝ≥0∞ :=
  if h = 0 then 1 else ∑' p : StrictBridge h, weight p.val

/-- Necessary estimate c:finite(1), inputs.tex:13, on the actual path sum. -/
def FiniteBridgeMassEstimate : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h : ℕ,
    ENNReal.ofReal (c * (1 + (h : ℝ)) ^ (-(1 : ℝ) / 4)) ≤ bridgeMass h ∧
    bridgeMass h ≤ ENNReal.ofReal (C * (1 + (h : ℝ)) ^ (-(1 : ℝ) / 4))

/-! ## A. kappa is the critical fugacity -/

theorem kappa_eq : kappa = 1 / Real.sqrt (2 + Real.sqrt 2) := by
  have h : (0:ℝ) ≤ 2 + Real.sqrt 2 := by positivity
  rw [kappa, show (-(1:ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h,
    Real.sqrt_eq_rpow (2 + Real.sqrt 2)]
  exact (one_div _).symm

theorem kappa_pos : 0 < kappa := by
  rw [kappa_eq]; positivity

theorem kappa_sq : kappa ^ 2 = 1 / (2 + Real.sqrt 2) := by
  rw [kappa_eq, div_pow, one_pow, Real.sq_sqrt (by positivity)]

theorem kappa_lt_one : kappa < 1 := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hk : kappa ^ 2 < 1 := by
    rw [kappa_sq, div_lt_one (by positivity)]; linarith
  by_contra hc
  push_neg at hc
  nlinarith [kappa_pos]

/-- Duminil-Copin--Smirnov criticality: `2 kappa cos(pi/8) = 1`. -/
theorem kappa_critical : 2 * kappa * Real.cos (Real.pi / 8) = 1 := by
  rw [kappa_eq, Real.cos_pi_div_eight]
  have hs : Real.sqrt (2 + Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-! ## B. The adjacency graph is the honeycomb lattice of triangle centres -/

theorem adj_up_iff (i j : ℤ) (w : Center) :
    Adj (up i j) w ↔ w = down i j ∨ w = down i (j - 1) ∨ w = down (i - 1) j := by
  obtain ⟨a, b, c⟩ := w
  cases c <;> simp [Adj, up, down] <;> omega

theorem adj_down_iff (i j : ℤ) (w : Center) :
    Adj (down i j) w ↔ w = up i j ∨ w = up i (j + 1) ∨ w = up (i + 1) j := by
  obtain ⟨a, b, c⟩ := w
  cases c <;> simp [Adj, up, down] <;> omega

theorem adj_symm (v w : Center) (h : Adj v w) : Adj w v := by
  obtain ⟨a, b, c⟩ := v
  obtain ⟨a', b', c'⟩ := w
  cases c <;> cases c' <;> simp [Adj] at h ⊢ <;> omega

noncomputable def dist2 (v w : Center) : ℝ :=
  ((centerPosition v).1 - (centerPosition w).1) ^ 2 +
    ((centerPosition v).2 - (centerPosition w).2) ^ 2

theorem pos_up (i j : ℤ) : centerPosition (up i j) =
    ((i : ℝ) + (j : ℝ) / 2 + 1 / 2, rowSpacing * ((j : ℝ) + 1 / 3)) := by
  simp [centerPosition, up]

theorem pos_down (i j : ℤ) : centerPosition (down i j) =
    ((i : ℝ) + (j : ℝ) / 2 + 1, rowSpacing * ((j : ℝ) + 2 / 3)) := by
  simp [centerPosition, down]

theorem dist_up_down_same (i j : ℤ) : dist2 (up i j) (down i j) = 1 / 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist2, pos_up, pos_down, rowSpacing]
  dsimp only
  linear_combination (1 / 36 : ℝ) * h3

theorem dist_up_down_below (i j : ℤ) : dist2 (up i j) (down i (j - 1)) = 1 / 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist2, pos_up, pos_down, rowSpacing]
  dsimp only
  push_cast
  linear_combination (1 / 9 : ℝ) * h3

theorem dist_up_down_left (i j : ℤ) : dist2 (up i j) (down (i - 1) j) = 1 / 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist2, pos_up, pos_down, rowSpacing]
  dsimp only
  push_cast
  linear_combination (1 / 36 : ℝ) * h3

/-! ## C. Ports: exactly one bottom port at `up 0 0`, exactly one top port per terminal -/

theorem start_port_unique (h : ℕ) (hh : 1 ≤ h) (w : Center) :
    (Adj (up 0 0) w ∧ w ∉ strip h) ↔ w = down 0 (-1) := by
  rw [adj_up_iff]
  constructor
  · rintro ⟨hw | hw | hw, hout⟩
    · subst hw; exfalso; apply hout
      simp only [strip, down, Set.mem_setOf_eq]; omega
    · simpa using hw
    · subst hw; exfalso; apply hout
      simp only [strip, down, Set.mem_setOf_eq]; omega
  · rintro rfl
    refine ⟨Or.inr (Or.inl (by simp)), ?_⟩
    intro hm
    simp only [strip, down, Set.mem_setOf_eq] at hm
    omega

theorem end_port_unique (h : ℕ) (hh : 1 ≤ h) (i : ℤ) (w : Center) :
    (Adj (down i ((h : ℤ) - 1)) w ∧ w ∉ strip h) ↔ w = up i h := by
  rw [adj_down_iff]
  constructor
  · rintro ⟨hw | hw | hw, hout⟩
    · subst hw; exfalso; apply hout
      simp only [strip, up, Set.mem_setOf_eq]; omega
    · rw [hw, sub_add_cancel]
    · subst hw; exfalso; apply hout
      simp only [strip, up, Set.mem_setOf_eq]; omega
  · rintro rfl
    refine ⟨Or.inr (Or.inl (by rw [sub_add_cancel])), ?_⟩
    intro hm
    simp only [strip, up, Set.mem_setOf_eq] at hm
    omega

/-! ## D. Positivity: a vertical bridge exists at every height -/

def vert : ℕ → List Center
  | 0 => [up 0 0, down 0 0]
  | n + 1 => vert n ++ [up 0 (n + 1), down 0 (n + 1)]

theorem vert_rows (n : ℕ) {v : Center} (hv : v ∈ vert n) :
    0 ≤ v.2.1 ∧ v.2.1 ≤ (n : ℤ) := by
  induction n with
  | zero =>
    simp only [vert, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [up, down]
  | succ n ih =>
    simp only [vert, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hv | rfl | rfl
    · have := ih hv; constructor <;> omega
    · simp only [up]; constructor <;> omega
    · simp only [down]; constructor <;> omega

theorem vert_nodup (n : ℕ) : (vert n).Nodup := by
  induction n with
  | zero => simp [vert, up, down]
  | succ n ih =>
    rw [vert, List.nodup_append]
    refine ⟨ih, by simp [up, down], ?_⟩
    intro a ha b hb hab
    subst hab
    have h := vert_rows n ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp only [up, down] at h <;> omega

theorem vert_last (n : ℕ) : (vert n).getLast? = some (down 0 n) := by
  cases n with
  | zero => simp [vert]
  | succ n => simp [vert]

theorem vert_head (n : ℕ) : (vert n).head? = some (up 0 0) := by
  induction n with
  | zero => simp [vert]
  | succ n ih => simp [vert, List.head?_append, ih]

theorem vert_chain (n : ℕ) : (vert n).IsChain Adj := by
  induction n with
  | zero => simp [vert, Adj, up, down]
  | succ n ih =>
    rw [vert, List.isChain_append]
    refine ⟨ih, by simp [Adj, up, down], ?_⟩
    intro x hx y hy
    simp only [vert_last, Option.mem_some_iff] at hx
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst x; subst y
    simp [Adj, up, down]

noncomputable def vertBridge (n : ℕ) : StrictBridge (n + 1) :=
  ⟨vert n, ⟨vert_nodup n, vert_chain n, fun v hv => by
      have h := vert_rows n hv
      exact ⟨h.1, by push_cast; omega⟩⟩,
    vert_head n, 0, by simpa using vert_last n⟩

theorem bridgeMass_pos (h : ℕ) : 0 < bridgeMass h := by
  cases h with
  | zero => simp [bridgeMass]
  | succ n =>
    have hw : 0 < weight (vertBridge n).val := ENNReal.ofReal_pos.mpr (pow_pos kappa_pos _)
    rw [bridgeMass, if_neg (Nat.succ_ne_zero n)]
    exact hw.trans_le
      (ENNReal.le_tsum (f := fun p : StrictBridge (n + 1) => weight p.val) (vertBridge n))

/-! ## E. The estimate is a genuine decay statement: it forces bridgeMass h -> 0 -/

theorem estimate_forces_decay (hE : FiniteBridgeMassEstimate) :
    Filter.Tendsto bridgeMass Filter.atTop (nhds 0) := by
  obtain ⟨c, C, hc, hC, hb⟩ := hE
  have h1 : Filter.Tendsto (fun h : ℕ => (1 + (h : ℝ))) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun h : ℕ => C * (1 + (h : ℝ)) ^ (-(1 : ℝ) / 4))
      Filter.atTop (nhds 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 4)).comp h1).const_mul C
    simpa [neg_div, Function.comp_def] using this
  have h3 : Filter.Tendsto (fun h : ℕ => ENNReal.ofReal (C * (1 + (h : ℝ)) ^ (-(1 : ℝ) / 4)))
      Filter.atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun _ => zero_le) (fun h => (hb h).2)

end HoneycombProbe

#print axioms HoneycombProbe.kappa_eq
#print axioms HoneycombProbe.kappa_lt_one
#print axioms HoneycombProbe.kappa_critical
#print axioms HoneycombProbe.adj_up_iff
#print axioms HoneycombProbe.adj_down_iff
#print axioms HoneycombProbe.adj_symm
#print axioms HoneycombProbe.dist_up_down_same
#print axioms HoneycombProbe.dist_up_down_below
#print axioms HoneycombProbe.dist_up_down_left
#print axioms HoneycombProbe.start_port_unique
#print axioms HoneycombProbe.end_port_unique
#print axioms HoneycombProbe.bridgeMass_pos
#print axioms HoneycombProbe.estimate_forces_decay
