import Mathlib

/-!
R4 probe for `ComparatorChallenges/CriticalPercolation.lean`, graph side.
Challenge definitions copied verbatim under `R4GraphProbe` (Mathlib only).
* Every simple graph embeds as a `BondGraph` (bonds = edges) with the same connectivity graph,
  and every graph automorphism lifts to `Aut`, so the hypotheses transfer: the challenge
  contains the simple-graph Benjamini–Schramm statement.
* The nearest-neighbour square lattice ℤ² satisfies `[Infinite V]`, connectedness,
  local finiteness and quasi-transitivity (the structural hypotheses are jointly satisfiable).
-/

namespace R4GraphProbe

open Set MeasureTheory ProbabilityTheory

namespace CriticalPercolation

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

end BondGraph

/-! ### Simple graphs embed -/

section Simple
variable {V : Type*} (H : SimpleGraph V)

def ofSimple : BondGraph V H.edgeSet := ⟨Subtype.val⟩

theorem ofSimple_fullGraph : (ofSimple H).fullGraph = H := by
  simp [BondGraph.fullGraph, BondGraph.openGraph, ofSimple, Set.image_univ,
    Subtype.range_coe_subtype, SimpleGraph.fromEdgeSet_edgeSet]

/-- The open graph is the spanning subgraph whose edges are the retained edges. -/
theorem ofSimple_openGraph (ω : Set H.edgeSet) :
    ((ofSimple H).openGraph ω).edgeSet = Subtype.val '' ω := by
  simp only [BondGraph.openGraph, ofSimple, SimpleGraph.edgeSet_fromEdgeSet]
  ext z
  constructor
  · exact fun h => h.1
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he, rfl⟩, H.not_isDiag_of_mem_edgeSet e.2⟩

def liftAut (φ : H ≃g H) : (ofSimple H).Aut where
  vertex := φ.toEquiv
  edge := φ.mapEdgeSet
  preserves := fun _ => rfl

theorem ofSimple_quasi (hq : ∃ S : Set V, S.Finite ∧ ∀ v, ∃ s ∈ S, ∃ φ : H ≃g H, φ s = v) :
    (ofSimple H).QuasiTransitive := by
  obtain ⟨S, hS, h⟩ := hq
  exact ⟨S, hS, fun v => by
    obtain ⟨s, hs, φ, rfl⟩ := h v
    exact ⟨s, hs, liftAut H φ, rfl⟩⟩

theorem ofSimple_locallyFinite (hl : ∀ v, (H.neighborSet v).Finite) :
    (ofSimple H).LocallyFinite := by
  classical
  intro v
  have : Finite (H.incidenceSet v) := by
    have := (hl v).to_subtype
    exact Finite.of_equiv _ (H.incidenceSetEquivNeighborSet v).symm
  have hinc : (H.incidenceSet v).Finite := Set.toFinite _
  refine (hinc.preimage Subtype.val_injective.injOn).subset ?_
  intro e he
  exact ⟨e.2, he⟩

theorem ofSimple_connected (hc : H.Connected) : (ofSimple H).fullGraph.Connected := by
  rw [ofSimple_fullGraph]; exact hc

end Simple

/-! ### The square lattice -/

def δ : Bool → ℤ × ℤ
  | true => (1, 0)
  | false => (0, 1)

/-- Nearest-neighbour ℤ²: bond `(x, b)` joins `x` and `x + δ b`. -/
def Z2 : BondGraph (ℤ × ℤ) ((ℤ × ℤ) × Bool) := ⟨fun e => s(e.1, e.1 + δ e.2)⟩

theorem Z2_locallyFinite : Z2.LocallyFinite := by
  intro v
  apply Set.Finite.subset (Set.toFinite ({(v, true), (v, false), (v - δ true, true),
    (v - δ false, false)} : Set ((ℤ × ℤ) × Bool)))
  rintro ⟨x, b⟩ hx
  simp only [Set.mem_ofPred_eq, Z2, Sym2.mem_iff] at hx
  rcases hx with rfl | h
  · cases b <;> simp
  · subst h; cases b <;> simp

def transl (a : ℤ × ℤ) : Z2.Aut where
  vertex := Equiv.addLeft a
  edge := Equiv.prodCongr (Equiv.addLeft a) (Equiv.refl Bool)
  preserves := by
    rintro ⟨x, b⟩
    simp [Z2, add_assoc]

theorem Z2_quasi : Z2.QuasiTransitive :=
  ⟨{0}, Set.finite_singleton 0, fun v => ⟨0, rfl, transl v, by simp [transl]⟩⟩

lemma Z2_adj (x : ℤ × ℤ) (b : Bool) : Z2.fullGraph.Adj x (x + δ b) := by
  simp only [BondGraph.fullGraph, BondGraph.openGraph, SimpleGraph.fromEdgeSet_adj,
    Set.mem_image, Set.mem_univ, true_and]
  refine ⟨⟨(x, b), rfl⟩, ?_⟩
  cases b <;> intro h <;> simp [δ, Prod.ext_iff] at h

lemma Z2_reach (x : ℤ × ℤ) (b : Bool) (n : ℤ) : Z2.fullGraph.Reachable x (x + n • δ b) := by
  induction n using Int.induction_on with
  | zero => rw [zero_smul, add_zero]
  | succ k ih =>
      have hadj := Z2_adj (x + (k : ℤ) • δ b) b
      have heq : x + (k : ℤ) • δ b + δ b = x + ((k : ℤ) + 1) • δ b := by
        rw [add_assoc, add_smul, one_smul]
      rw [heq] at hadj
      exact ih.trans hadj.reachable
  | pred k ih =>
      have hadj := Z2_adj (x + (-(k : ℤ) - 1) • δ b) b
      have heq : x + (-(k : ℤ) - 1) • δ b + δ b = x + (-(k : ℤ)) • δ b := by
        rw [add_assoc, sub_smul, one_smul, sub_add_cancel]
      rw [heq] at hadj
      exact ih.trans hadj.reachable.symm

theorem Z2_connected : Z2.fullGraph.Connected := by
  have h0 : ∀ v : ℤ × ℤ, Z2.fullGraph.Reachable 0 v := by
    rintro ⟨a, c⟩
    have h1 := Z2_reach 0 true a
    have h2 := Z2_reach ((0 : ℤ × ℤ) + a • δ true) false c
    have heq : (0 : ℤ × ℤ) + a • δ true + c • δ false = (a, c) := by
      simp [δ]
    rw [heq] at h2
    exact h1.trans h2
  exact { preconnected := fun u v => (h0 u).symm.trans (h0 v), nonempty := ⟨0⟩ }

/-- ℤ² meets every structural hypothesis of the challenge (only `hpc` is not checked here;
`p_c(ℤ²) = 1/2` is classical). -/
theorem Z2_structural :
    Infinite (ℤ × ℤ) ∧ Z2.fullGraph.Connected ∧ Z2.LocallyFinite ∧ Z2.QuasiTransitive :=
  ⟨inferInstance, Z2_connected, Z2_locallyFinite, Z2_quasi⟩

end CriticalPercolation
end R4GraphProbe
