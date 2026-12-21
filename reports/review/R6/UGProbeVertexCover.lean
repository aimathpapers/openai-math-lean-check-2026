import Mathlib

/-! R6 statement-fidelity probe for `OAI.VertexCover.explicit_cover_gap` and
`OAI.VertexCover.every_fixed_factor_below_two` (family 102).
Definitions copied verbatim from `ComparatorChallenges/VertexCover.lean`
(lines 36-38, 47, 87-108); nothing from OAI is imported. No sorry / axiom / native_decide. -/

namespace R6Probe.VC

def frame : List Bool → List Bool
  | [] => [false]
  | b :: bits => true :: b :: frame bits

def nameBits (name : Nat) : List Bool := frame name.bits

structure ExplicitGraph where
  n : ℕ
  edges : List (Fin n × Fin n)
  increasing : ∀ e ∈ edges, e.1 < e.2
  nodup : edges.Nodup

namespace ExplicitGraph

def Cover (G : ExplicitGraph) (S : Finset (Fin G.n)) : Prop :=
  ∀ e ∈ G.edges, e.1 ∈ S ∨ e.2 ∈ S

instance (G : ExplicitGraph) (S : Finset (Fin G.n)) : Decidable (G.Cover S) :=
  inferInstanceAs (Decidable (∀ e ∈ G.edges, e.1 ∈ S ∨ e.2 ∈ S))

noncomputable def coverNumber (G : ExplicitGraph) : ℕ :=
  Nat.find (show ∃ k : ℕ, ∃ S : Finset (Fin G.n), G.Cover S ∧ S.card = k from
    ⟨G.n, Finset.univ, by simp [Cover], by simp⟩)

def bits (G : ExplicitGraph) : List Bool :=
  let names := [G.n] ++ List.range G.n ++ [G.edges.length] ++
    G.edges.flatMap (fun e => [e.1.val, e.2.val])
  names.flatMap nameBits

end ExplicitGraph

/-! ## (P1) For `m ≥ 4` the YES region `τ < (1/2+1/m)n` and NO region `τ > (1-1/m)n`
are disjoint (at `m = 4` they touch at `3n/4` but stay strictly separated). -/

theorem gap_disjoint (m : ℕ) (hm : 4 ≤ m) (n c : ℝ) (hn : 0 ≤ n) :
    ¬ (c < (1 / 2 + 1 / (m : ℝ)) * n ∧ (1 - 1 / (m : ℝ)) * n < c) := by
  rintro ⟨h1, h2⟩
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have h2m : 2 / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hmpos]; linarith
  have hle : 1 / 2 + 1 / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) := by ring
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hle hn]

/-- The ratio of the two thresholds is `2 - 6/(m+2)` (paper, conclusion eq. (gap-ratio)). -/
theorem threshold_ratio (m : ℕ) (hm : 1 ≤ m) :
    (1 - 1 / (m : ℝ)) / (1 / 2 + 1 / (m : ℝ)) = 2 - 6 / ((m : ℝ) + 2) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 / 2 + 1 / (m : ℝ)) ≠ 0 := by positivity
  have h2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  rw [div_eq_iff h1]
  field_simp
  ring

/-! ## (P2) The output encoding lists every vertex index, so `n` is at most the output
length (no succinct vertex count). -/

theorem one_le_nameBits_length (x : ℕ) : 1 ≤ (nameBits x).length := by
  unfold nameBits
  cases x.bits with
  | nil => simp [frame]
  | cons b bs => simp [frame]

theorem length_le_flatMap (L : List ℕ) : L.length ≤ (L.flatMap nameBits).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := one_le_nameBits_length x
    omega

theorem n_le_bits_length (G : ExplicitGraph) : G.n ≤ G.bits.length := by
  show G.n ≤ (([G.n] ++ List.range G.n ++ [G.edges.length] ++
    G.edges.flatMap (fun e => [e.1.val, e.2.val])).flatMap nameBits).length
  refine le_trans ?_ (length_le_flatMap _)
  simp only [List.length_append, List.length_range, List.length_singleton]
  omega

/-! ## (P3) Both promise regions are inhabited at `m = 4`: one edge (τ = 1 < 3/2) is a YES-type
graph; `K₅` (τ = 4 > 15/4) is a NO-type graph. -/

abbrev oneEdge : ExplicitGraph where
  n := 2
  edges := [(0, 1)]
  increasing := by decide
  nodup := by decide

abbrev K5 : ExplicitGraph where
  n := 5
  edges := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
  increasing := by decide
  nodup := by decide

theorem oneEdge_cover : oneEdge.coverNumber = 1 := by
  unfold ExplicitGraph.coverNumber
  rw [Nat.find_eq_iff]
  refine ⟨⟨({0} : Finset (Fin oneEdge.n)), by decide, by decide⟩, ?_⟩
  rintro k hk ⟨S, hS, hcard⟩
  have hall : ∀ S : Finset (Fin oneEdge.n), oneEdge.Cover S → 1 ≤ S.card := by decide
  have := hall S hS
  omega

theorem K5_cover : K5.coverNumber = 4 := by
  unfold ExplicitGraph.coverNumber
  rw [Nat.find_eq_iff]
  refine ⟨⟨({1, 2, 3, 4} : Finset (Fin K5.n)), by decide, by decide⟩, ?_⟩
  rintro k hk ⟨S, hS, hcard⟩
  have hall : ∀ S : Finset (Fin K5.n), K5.Cover S → 4 ≤ S.card := by decide
  have := hall S hS
  omega

theorem oneEdge_yes_at_4 :
    (oneEdge.coverNumber : ℝ) < (1 / 2 + 1 / ((4 : ℕ) : ℝ)) * oneEdge.n := by
  rw [oneEdge_cover]; simp [oneEdge]; norm_num

theorem K5_no_at_4 :
    (1 - 1 / ((4 : ℕ) : ℝ)) * K5.n < (K5.coverNumber : ℝ) := by
  rw [K5_cover]; simp [K5]; norm_num

end R6Probe.VC

#print axioms R6Probe.VC.gap_disjoint
#print axioms R6Probe.VC.threshold_ratio
#print axioms R6Probe.VC.n_le_bits_length
#print axioms R6Probe.VC.oneEdge_yes_at_4
#print axioms R6Probe.VC.K5_no_at_4
