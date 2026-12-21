import Mathlib

/-! R6 statement-fidelity probe for `OAI.MinUncut.main` and `OAI.DirectedFeedback.main`
(family 102). Definitions copied verbatim from `ComparatorChallenges/MinUncut.lean`
(lines 65-83) and `ComparatorChallenges/DirectedFeedback.lean` (lines 36-61);
nothing from OAI is imported. No sorry / axiom / native_decide. -/

namespace R6Probe.MinUncut

structure Output where
  vertices : ℕ
  adjacent : Fin vertices → Fin vertices → Bool
  symmetric : ∀ u v, adjacent u v = adjacent v u
  loopless : ∀ u, adjacent u u = false
  threshold : ℕ
  threshold_pos : 1 ≤ threshold

def Output.uncut (G : Output) (cut : Fin G.vertices → Bool) : ℕ :=
  (Finset.univ.filter fun uv : Fin G.vertices × Fin G.vertices =>
    uv.1 < uv.2 ∧ G.adjacent uv.1 uv.2 = true ∧ cut uv.1 = cut uv.2).card

noncomputable def Output.opt (G : Output) : ℕ :=
  (Finset.univ.image G.uncut).min' (by
    exact Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- (M1) YES (`opt ≤ k`) and NO (`K·k < opt`) are disjoint for `K ≥ 2`, `k ≥ 1`. -/
theorem promise_disjoint (K k opt : ℕ) (hK : 2 ≤ K) (hk : 1 ≤ k) :
    ¬ (opt ≤ k ∧ K * k < opt) := by
  rintro ⟨h1, h2⟩
  nlinarith

/-- (M2) `opt` is the minimum number of uncut edges: the triangle has `opt = 1`,
a single edge has `opt = 0`. -/
abbrev triangle : Output where
  vertices := 3
  adjacent u v := decide (u ≠ v)
  symmetric u v := by simp [eq_comm]
  loopless u := by simp
  threshold := 1
  threshold_pos := le_rfl

abbrev edge : Output where
  vertices := 2
  adjacent u v := decide (u ≠ v)
  symmetric u v := by simp [eq_comm]
  loopless u := by simp
  threshold := 1
  threshold_pos := le_rfl

theorem triangle_opt : triangle.opt = 1 := by decide

theorem edge_opt : edge.opt = 0 := by decide

end R6Probe.MinUncut

namespace R6Probe.DirectedFeedback

structure Digraph where
  n : ℕ
  arcs : List (Fin n × Fin n)
  loopless : ∀ e ∈ arcs, e.1 ≠ e.2
  nodup : arcs.Nodup

namespace Digraph

def IsCycle (G : Digraph) {r : ℕ} (c : Fin (r + 1) → Fin G.n) : Prop :=
  Function.Injective c ∧ ∀ i, (c i, c (i + 1)) ∈ G.arcs

def Feedback (G : Digraph) (F : Finset (Fin G.n)) : Prop :=
  ∀ (r : ℕ) (c : Fin (r + 1) → Fin G.n), G.IsCycle c → ∃ i, c i ∈ F

noncomputable def dfvs (G : Digraph) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, ∃ F : Finset (Fin G.n), G.Feedback F ∧ F.card = k from
    ⟨G.n, Finset.univ, by
      intro r c _
      exact ⟨0, Finset.mem_univ _⟩, by simp⟩)

end Digraph

/-- (D1) YES (`dfvs ≤ k`) and NO (`A·k < dfvs`) are disjoint for `A ≥ 1`, `k > 0`. -/
theorem promise_disjoint (A : ℝ) (hA : 1 ≤ A) (k d : ℕ) (hk : 0 < k) :
    ¬ (d ≤ k ∧ A * (k : ℝ) < (d : ℝ)) := by
  rintro ⟨h1, h2⟩
  have h1' : (d : ℝ) ≤ k := by exact_mod_cast h1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith

/-- (D2) Length-one "cycles" are excluded by looplessness: `IsCycle` with `r = 0` never holds,
so the cycles in `Feedback` are genuine simple directed cycles of length ≥ 2. -/
theorem no_one_cycle (G : Digraph) (c : Fin (0 + 1) → Fin G.n) : ¬ G.IsCycle c := by
  rintro ⟨-, h⟩
  exact G.loopless _ (h 0) (congrArg c (by decide))

/-- The directed 2-cycle `0 → 1 → 0`. -/
abbrev twoCycle : Digraph where
  n := 2
  arcs := [(0, 1), (1, 0)]
  loopless := by decide
  nodup := by decide

/-- A single arc `0 → 1` (acyclic). -/
abbrev oneArc : Digraph where
  n := 2
  arcs := [(0, 1)]
  loopless := by decide
  nodup := by decide

/-- (D3) `dfvs` of the directed 2-cycle is 1 (the 2-cycle is a genuine cycle). -/
theorem twoCycle_dfvs : twoCycle.dfvs = 1 := by
  classical
  unfold Digraph.dfvs
  rw [Nat.find_eq_iff]
  refine ⟨⟨({0} : Finset (Fin twoCycle.n)), ?_, by decide⟩, ?_⟩
  · intro r c hc
    have h := hc.2 0
    simp only [twoCycle, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at h
    rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨0, Finset.mem_singleton.2 h1⟩
    · exact ⟨0 + 1, Finset.mem_singleton.2 h2⟩
  · rintro k hk ⟨F, hF, hcard⟩
    have hk0 : k = 0 := by omega
    subst hk0
    have hFe : F = ∅ := Finset.card_eq_zero.1 hcard
    subst hFe
    have hcyc : twoCycle.IsCycle (r := 1) (![0, 1] : Fin 2 → Fin 2) := by
      refine ⟨by decide, by decide⟩
    obtain ⟨i, hi⟩ := hF 1 _ hcyc
    simp at hi

/-- (D4) `dfvs` of a single arc is 0 (acyclic digraphs need no deletions). -/
theorem oneArc_dfvs : oneArc.dfvs = 0 := by
  classical
  unfold Digraph.dfvs
  rw [Nat.find_eq_iff]
  refine ⟨⟨(∅ : Finset (Fin oneArc.n)), ?_, by decide⟩, by simp⟩
  intro r c hc
  exfalso
  have h0 := hc.2 0
  have h1 := hc.2 (0 + 1)
  simp only [oneArc, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at h0 h1
  rw [h0.2] at h1
  exact absurd h1.1 (by decide)

end R6Probe.DirectedFeedback

#print axioms R6Probe.MinUncut.promise_disjoint
#print axioms R6Probe.MinUncut.triangle_opt
#print axioms R6Probe.MinUncut.edge_opt
#print axioms R6Probe.DirectedFeedback.promise_disjoint
#print axioms R6Probe.DirectedFeedback.no_one_cycle
#print axioms R6Probe.DirectedFeedback.twoCycle_dfvs
#print axioms R6Probe.DirectedFeedback.oneArc_dfvs
