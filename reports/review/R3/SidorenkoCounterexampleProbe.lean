import ComparatorChallenges.SidorenkoCounterexample

/-! Statement-fidelity probes for `OAI.SidorenkoCounterexample.main`. No `sorry`. -/

namespace R3Probe.SidorenkoCounterexample

open OAI.SidorenkoCounterexample

/-- (P1) Each of the 22 faces is a 3-element set of points. -/
theorem faces_card : ∀ i, (faces i).card = 3 := by decide

/-- (P2) The 22 faces are pairwise distinct. -/
theorem faces_injective : Function.Injective faces := by decide

/-- (P3) Total number of incidences is 66 (= the exponent used in `main`). -/
theorem faces_sum : ∑ i, (faces i).card = 66 := by decide

/-- (P4) `H` is bipartite (2-colourable): points vs faces. -/
theorem H_bipartite : H.Colorable 2 :=
  ⟨SimpleGraph.Coloring.mk (fun v => Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) v) (by
    rintro (a | a) (b | b) h <;> simp_all [H, incidence])⟩

instance : DecidableRel H.Adj := fun a b =>
  match a, b with
  | .inl p, .inr f => inferInstanceAs (Decidable (p ∈ faces f))
  | .inr f, .inl p => inferInstanceAs (Decidable (p ∈ faces f))
  | .inl _, .inl _ => isFalse (by simp [H, incidence])
  | .inr _, .inr _ => isFalse (by simp [H, incidence])

/-- (P5) `H` has exactly 35 vertices and 66 edges, so `t(H,G) < t(K₂,G)^66` is exactly a
violation of Sidorenko's inequality `t(H,G) ≥ t(K₂,G)^{e(H)}`. -/
theorem H_vertices : Nat.card PatternVertex = 35 := by
  simp [Nat.card_eq_fintype_card]

theorem H_degree_sum : ∑ v, H.degree v = 132 := by decide +kernel

theorem H_edges : Nat.card H.edgeSet = 66 := by
  have h := H.sum_degrees_eq_twice_card_edges
  rw [H_degree_sum] at h
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  omega

/-- (P6) `edgeDensity` is `2|E|/n²`, i.e. `t(K₂,G)`: for `K₂` itself it is `1/2`. -/
example : edgeDensity (⊤ : SimpleGraph (Fin 2)) = 1 / 2 := by
  have : Nat.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    simp
  unfold edgeDensity
  rw [this]
  simp
  norm_num

end R3Probe.SidorenkoCounterexample
