import Mathlib

/-!
R4 probe for `ComparatorChallenges/CriticalPercolation.lean`.
The challenge definitions are copied verbatim under the namespace `R4Probe` (Mathlib only).
Checks: the law is the genuine product measure (probability, marginals, independence),
`percolates` is measurable under the challenge hypotheses (so no outer-measure effect),
`law 0` / `law 1` values, and the order-theoretic meaning of `criticalProbability`.
-/

namespace R4Probe

open Set MeasureTheory ProbabilityTheory

namespace CriticalPercolation

/-- An undirected graph with labelled bonds, including loops and parallel bonds. -/
structure BondGraph (V E : Type*) where
  ends : E → Sym2 V

namespace BondGraph
variable {V E : Type*} (G : BondGraph V E)

def openGraph (ω : Set E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (G.ends '' ω)

def fullGraph : SimpleGraph V := G.openGraph Set.univ

def LocallyFinite : Prop := ∀ v : V, {e : E | v ∈ G.ends e}.Finite

structure Aut where
  vertex : V ≃ V
  edge : E ≃ E
  preserves : ∀ e, G.ends (edge e) = Sym2.map vertex (G.ends e)

def QuasiTransitive : Prop :=
  ∃ S : Set V, S.Finite ∧ ∀ v : V, ∃ s ∈ S, ∃ φ : G.Aut, φ.vertex s = v

def cluster (ω : Set E) (v : V) : Set V := {w | (G.openGraph ω).Reachable v w}

def percolates : Set (Set E) := {ω | ∃ v : V, (G.cluster ω v).Infinite}

noncomputable def law (_G : BondGraph V E) (p : unitInterval) : Measure (Set E) :=
  ProbabilityTheory.setBernoulli Set.univ p

noncomputable def criticalProbability : unitInterval :=
  sInf {p : unitInterval | 0 < G.law p G.percolates}

/-! ### 1. The law -/

instance law_isProb (p : unitInterval) : IsProbabilityMeasure (G.law p) := by
  unfold law; infer_instance

/-- One-bond marginal is `Ber(True, False, p)`; no countability assumption on `E`. -/
theorem law_map_mem (p : unitInterval) (e : E) :
    (G.law p).map (fun ω : Set E => e ∈ ω) = bernoulliMeasure True False p := by
  rw [law, setBernoulli_eq_map, Measure.map_map (measurable_set_mem e) measurable_setOfPred]
  have h : ((fun ω : Set E => e ∈ ω) ∘ fun f : E → Prop => {i | f i}) = fun f => f e := rfl
  rw [h, Measure.infinitePi_map_eval]
  simp

theorem law_mem (p : unitInterval) (e : E) :
    G.law p {ω | e ∈ ω} = (unitInterval.toNNReal p : ENNReal) := by
  have h := congrArg (fun μ : Measure Prop => μ {True}) (G.law_map_mem p e)
  rw [Measure.map_apply (measurable_set_mem e) (measurableSet_singleton True)] at h
  have hpre : (fun ω : Set E => e ∈ ω) ⁻¹' {True} = {ω | e ∈ ω} := by
    ext ω; simp
  rw [hpre] at h
  rw [h, bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton True) rfl (by simp)]

/-- The bond indicators are mutually independent under `law p` (any index type `E`). -/
theorem law_iIndep (p : unitInterval) :
    iIndepFun (fun (e : E) (ω : Set E) => e ∈ ω) (G.law p) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun e => measurable_set_mem e)]
  have h2 : (fun e : E => (G.law p).map (fun ω : Set E => e ∈ ω)) =
      fun _ => bernoulliMeasure True False p := funext fun e => G.law_map_mem p e
  rw [h2, law, setBernoulli_eq_map, Measure.map_map
    (show Measurable (fun (ω : Set E) (e : E) => e ∈ ω) from
      measurable_pi_iff.2 fun e => measurable_set_mem e) measurable_setOfPred]
  have h : ((fun (ω : Set E) (e : E) => e ∈ ω) ∘ fun f : E → Prop => {i | f i}) = id := rfl
  rw [h, Measure.map_id]
  simp

/-! ### 2. Countability under the hypotheses and measurability of `percolates` -/

lemma finite_neighbors (hlocal : G.LocallyFinite) (v : V) :
    (G.fullGraph.neighborSet v).Finite := by
  classical
  have hf : (⋃ e ∈ {e : E | v ∈ G.ends e}, (↑(G.ends e).toFinset : Set V)).Finite :=
    (hlocal v).biUnion fun e _ => (G.ends e).toFinset.finite_toSet
  apply hf.subset
  intro w hw
  simp only [fullGraph, openGraph, SimpleGraph.mem_neighborSet, SimpleGraph.fromEdgeSet_adj,
    Set.mem_image, Set.mem_univ, true_and] at hw
  obtain ⟨⟨e, he⟩, _⟩ := hw
  apply Set.mem_iUnion₂.mpr
  refine ⟨e, ?_, ?_⟩ <;> simp [he]

def ball (o : V) : ℕ → Set V
  | 0 => {o}
  | n + 1 => ball o n ∪ ⋃ v ∈ ball o n, G.fullGraph.neighborSet v

lemma ball_finite (hlocal : G.LocallyFinite) (o : V) (n : ℕ) : (G.ball o n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton o
  | succ n ih => exact ih.union (ih.biUnion fun v _ => G.finite_neighbors hlocal v)

lemma mem_ball_of_reachable {o v : V} (h : G.fullGraph.Reachable o v) : ∃ n, v ∈ G.ball o n := by
  have hr := (G.fullGraph.reachable_iff_reflTransGen o v).mp h
  clear h
  induction hr with
  | refl => exact ⟨0, rfl⟩
  | @tail u w _ huv ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr (Set.mem_iUnion₂.mpr ⟨u, hn, huv⟩)⟩

theorem countable_V (hconnected : G.fullGraph.Connected) (hlocal : G.LocallyFinite) :
    Countable V := by
  obtain ⟨o⟩ := hconnected.nonempty
  have hc : (⋃ n : ℕ, G.ball o n).Countable :=
    Set.countable_iUnion fun n => (G.ball_finite hlocal o n).countable
  have heq : (⋃ n : ℕ, G.ball o n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨n, hn⟩ := G.mem_ball_of_reachable (hconnected.preconnected o v)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  rw [heq] at hc
  exact Set.countable_univ_iff.mp hc

/-- Every bond (loops included) is incident to a vertex, so `E` is countable too. -/
theorem countable_E (hconnected : G.fullGraph.Connected) (hlocal : G.LocallyFinite) :
    Countable E := by
  have := G.countable_V hconnected hlocal
  have hc : (⋃ v : V, {e : E | v ∈ G.ends e}).Countable :=
    Set.countable_iUnion fun v => (hlocal v).countable
  have heq : (⋃ v : V, {e : E | v ∈ G.ends e}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro e
    exact Set.mem_iUnion.mpr ⟨(G.ends e).out.1, Sym2.out_fst_mem _⟩
  rw [heq] at hc
  exact Set.countable_univ_iff.mp hc

def reachN (H : SimpleGraph V) : ℕ → V → V → Prop
  | 0, v, w => v = w
  | n + 1, v, w => ∃ u, reachN H n v u ∧ H.Adj u w

lemma reachable_iff_reachN (H : SimpleGraph V) (v w : V) :
    H.Reachable v w ↔ ∃ n, reachN H n v w := by
  rw [H.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail u w _ huw ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, u, hn, huw⟩
  · rintro ⟨n, hn⟩
    induction n generalizing w with
    | zero => exact hn ▸ Relation.ReflTransGen.refl
    | succ n ih =>
        obtain ⟨u, hu, huw⟩ := hn
        exact (ih u hu).tail huw

lemma measurable_adj [Countable E] (v w : V) :
    Measurable (fun ω : Set E => (G.openGraph ω).Adj v w) := by
  simp only [openGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_image]
  exact (Measurable.exists fun e => (measurable_set_mem e).and measurable_const).and
    measurable_const

lemma measurable_reachN [Countable V] [Countable E] (n : ℕ) (v w : V) :
    Measurable (fun ω : Set E => reachN (G.openGraph ω) n v w) := by
  induction n generalizing w with
  | zero => exact measurable_const
  | succ n ih => exact Measurable.exists fun u => (ih u).and (G.measurable_adj u w)

lemma measurable_cluster [Countable V] [Countable E] (v : V) :
    Measurable (fun ω : Set E => G.cluster ω v) := by
  refine measurable_set_iff.2 fun w => ?_
  change Measurable (fun ω : Set E => (G.openGraph ω).Reachable v w)
  simp_rw [reachable_iff_reachN]
  exact Measurable.exists fun n => G.measurable_reachN n v w

theorem measurableSet_percolates_of_countable [Countable V] [Countable E] :
    MeasurableSet G.percolates := by
  have heq : G.percolates = ⋃ v, (fun ω => G.cluster ω v) ⁻¹' {s : Set V | s.Infinite} := by
    ext ω; simp [percolates]
  rw [heq]
  exact MeasurableSet.iUnion fun v => G.measurable_cluster v MeasurableSet.setOfPred_infinite

/-- Under the challenge hypotheses `percolates` is a genuine measurable event. -/
theorem measurableSet_percolates (hconnected : G.fullGraph.Connected)
    (hlocal : G.LocallyFinite) : MeasurableSet G.percolates := by
  have := G.countable_V hconnected hlocal
  have := G.countable_E hconnected hlocal
  exact G.measurableSet_percolates_of_countable

/-! ### 3. Endpoints and the critical probability -/

theorem law_zero (hconnected : G.fullGraph.Connected) (hlocal : G.LocallyFinite) :
    G.law 0 G.percolates = 0 := by
  rw [law, setBernoulli_zero, Measure.dirac_apply' _ (G.measurableSet_percolates hconnected hlocal)]
  have : (∅ : Set E) ∉ G.percolates := by
    rintro ⟨v, hv⟩
    apply hv
    have : G.cluster ∅ v = {v} := by
      ext w
      simp [cluster, openGraph, SimpleGraph.reachable_bot, eq_comm]
    rw [this]; exact Set.finite_singleton v
  simp [this]

theorem law_one [Infinite V] (hconnected : G.fullGraph.Connected) (hlocal : G.LocallyFinite) :
    G.law 1 G.percolates = 1 := by
  rw [law, setBernoulli_one, Measure.dirac_apply' _ (G.measurableSet_percolates hconnected hlocal)]
  obtain ⟨o⟩ := hconnected.nonempty
  have : (Set.univ : Set E) ∈ G.percolates := by
    refine ⟨o, ?_⟩
    have : G.cluster Set.univ o = Set.univ :=
      Set.eq_univ_of_forall fun w => hconnected.preconnected o w
    rw [this]; exact Set.infinite_univ
  simp [this]

/-- `criticalProbability` is the greatest lower bound of the positive-probability parameters. -/
theorem criticalProbability_isGLB :
    IsGLB {p : unitInterval | 0 < G.law p G.percolates} G.criticalProbability :=
  isGLB_sInf _

/-- The empty-set convention: `sInf ∅ = 1` in `unitInterval`. -/
example : sInf (∅ : Set unitInterval) = 1 := by
  rw [sInf_empty]; rfl

/-- Under the hypotheses the defining set is nonempty (it contains `1`), so the empty case
never occurs, and `criticalProbability` coerces to the real infimum. -/
theorem criticalProbability_coe [Infinite V] (hconnected : G.fullGraph.Connected)
    (hlocal : G.LocallyFinite) :
    (G.criticalProbability : ℝ) =
      sInf (Subtype.val '' {p : unitInterval | 0 < G.law p G.percolates}) := by
  have hne : ({p : unitInterval | 0 < G.law p G.percolates}).Nonempty :=
    ⟨1, by simp [G.law_one hconnected hlocal]⟩
  exact Set.Icc.coe_sInf zero_le_one hne

/-- With `p_c = 0` the conclusion would be trivial; this shows the conclusion at `p = 0` is
indeed `law 0 percolates = 0` (so non-triviality needs `p_c > 0`, classical for bounded degree). -/
example (hconnected : G.fullGraph.Connected) (hlocal : G.LocallyFinite)
    (h0 : G.criticalProbability = 0) : G.law G.criticalProbability G.percolates = 0 := by
  rw [h0]; exact G.law_zero hconnected hlocal

end BondGraph
end CriticalPercolation
end R4Probe
