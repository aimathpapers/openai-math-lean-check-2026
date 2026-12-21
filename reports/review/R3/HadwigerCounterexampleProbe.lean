import ComparatorChallenges.HadwigerCounterexample

/-! Statement-fidelity probes for `OAI.HadwigerCounterexample.exists_counterexamples` and
`OAI.HadwigerCounterexample.not_hadwiger_conjecture`. No `sorry`. -/

namespace R3Probe.HadwigerCounterexample

open OAI.LinearListHadwiger OAI.HadwigerMatching

/-- Induced subgraph on a singleton is connected. -/
theorem induce_singleton_connected {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  haveI : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  refine ⟨fun a b => ?_⟩
  have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
    (Set.mem_singleton_iff.mp b.2).symm)
  subst hab
  exact SimpleGraph.Reachable.refl _

/-- (P1) `K_m` has a `K_m` minor (singleton branch sets). -/
theorem top_hasCliqueMinor (m : ℕ) : HasCliqueMinor (⊤ : SimpleGraph (Fin m)) m :=
  ⟨fun i => {i}, fun i => induce_singleton_connected _ i,
    fun _ _ hij => Set.disjoint_singleton.mpr hij,
    fun i j hij => ⟨i, rfl, j, rfl, hij⟩⟩

/-- (P2) Branch sets are nonempty (via `Connected`) and disjoint, so a `K_t` minor in a graph on
`Fin m` forces `t ≤ m`: the `sSup` defining `hadwigerNumber` is over a bounded set. -/
theorem hasCliqueMinor_le {m t : ℕ} (G : SimpleGraph (Fin m)) (h : HasCliqueMinor G t) :
    t ≤ m := by
  obtain ⟨B, hconn, hdisj, -⟩ := h
  have hne : ∀ i, (B i).Nonempty := fun i => by
    obtain ⟨⟨v, hv⟩⟩ := (hconn i).nonempty
    exact ⟨v, hv⟩
  choose f hf using hne
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne'
    have hj : f i ∈ B j := by rw [hij]; exact hf j
    exact Set.disjoint_left.mp (hdisj i j hne') (hf i) hj
  simpa using Fintype.card_le_of_injective f hinj

theorem bddAbove_minors {m : ℕ} (G : SimpleGraph (Fin m)) :
    BddAbove {t : ℕ | HasCliqueMinor G t} :=
  ⟨m, fun _ ht => hasCliqueMinor_le G ht⟩

/-- (P3) `hadwigerNumber K_m = m`. -/
theorem hadwigerNumber_top (m : ℕ) : hadwigerNumber (⊤ : SimpleGraph (Fin m)) = m :=
  le_antisymm (csSup_le ⟨m, top_hasCliqueMinor m⟩ fun _ ht => hasCliqueMinor_le _ ht)
    (le_csSup (bddAbove_minors _) (top_hasCliqueMinor m))

/-- (P4) Hadwiger's inequality `χ ≤ h` holds (with equality) for complete graphs, in the exact
form quantified in `not_hadwiger_conjecture`. -/
theorem hadwiger_holds_top (m : ℕ) :
    (⊤ : SimpleGraph (Fin m)).chromaticNumber ≤ ↑(hadwigerNumber (⊤ : SimpleGraph (Fin m))) := by
  rw [SimpleGraph.chromaticNumber_top, hadwigerNumber_top, Fintype.card_fin]

/-- (P5) The edgeless graph has no `K_2` minor: the minor notion is not all-encompassing
(branch sets must be joined by actual edges). -/
theorem bot_no_K2 (m : ℕ) : ¬ HasCliqueMinor (⊥ : SimpleGraph (Fin m)) 2 := by
  rintro ⟨B, -, -, hadj⟩
  obtain ⟨v, -, w, -, h⟩ := hadj 0 1 (by decide)
  exact h

/-- (P6) The data asserted by `exists_counterexamples` does refute the conjecture in the exact
form of `not_hadwiger_conjecture` (consistency of the two statements). -/
theorem counterexample_data_refutes
    (h : ∃ m : ℕ, ∃ G : SimpleGraph (Fin m), hadwigerNumber G < G.chromaticNumber.toNat ∧
      G.chromaticNumber = ↑(G.chromaticNumber.toNat)) :
    ¬ (∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.chromaticNumber ≤ ↑(hadwigerNumber G)) := by
  intro hall
  obtain ⟨m, G, hlt, heq⟩ := h
  have hle := hall m G
  rw [heq] at hle
  have : G.chromaticNumber.toNat ≤ hadwigerNumber G := by exact_mod_cast hle
  omega

end R3Probe.HadwigerCounterexample
