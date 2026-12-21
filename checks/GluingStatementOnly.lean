import Mathlib

/-!
# The finite joint-connection ("multiplicative gluing") inequality: an independent phrasing

Statement only (imports nothing but Mathlib); written by the checking session, not taken from the
repository under test. It is the finite ingredient of OpenAI's `CriticalZ3` proof
(`OAI.HyperedgeComparison.joint_comparison`). OpenAI's paper says that taking `T` a singleton gives
the multiplicative gluing inequality of Kozma and Nitzan (arXiv:2401.12397, Conjecture 1) — that
identification is CITED from the paper, not checked here.

Setting: finitely many nodes `V` and hyperedges `E`; hyperedge `e` is the node set `H e` and is open
independently with probability `p e`; an open hyperedge joins all its nodes. For a node `o` and node
sets `A`, `T`: if every `a ∈ A` reaches `T` with probability at least `b`, then
`b · P(o ↔ A) ≤ P(o ↔ A and o ↔ T)`.
Bond percolation on a finite multigraph is the case where every `H e` has at most two nodes.
-/

open MeasureTheory ProbabilityTheory

namespace G9GluingStmt

/-- Some open hyperedge contains both `x` and `y`. -/
def OpenAdj {V E : Type} (H : E → Set V) (ω : E → Bool) (x y : V) : Prop :=
  ∃ e, ω e = true ∧ x ∈ H e ∧ y ∈ H e

/-- `x` is joined to some node of `T` by a chain of open hyperedges (or lies in `T`). -/
def Reaches {V E : Type} (H : E → Set V) (ω : E → Bool) (x : V) (T : Set V) : Prop :=
  ∃ y ∈ T, Relation.ReflTransGen (OpenAdj H ω) x y

/-- Independent bits: bit `e` is `true` with probability `p e`. -/
noncomputable def bits {E : Type} [Fintype E] (p : E → unitInterval) : Measure (E → Bool) :=
  Measure.pi fun e => bernoulliMeasure true false (p e)

/-- The joint-connection inequality for all finite hypergraphs with independent, possibly
non-uniform hyperedges. -/
def Statement : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (H : E → Set V) (p : E → unitInterval) (o : V)
    (A T : Set V) (b : ℝ),
    (∀ a ∈ A, b ≤ (bits p).real {ω | Reaches H ω a T}) →
    b * (bits p).real {ω | Reaches H ω o A} ≤
      (bits p).real {ω | Reaches H ω o A ∧ Reaches H ω o T}

/-- Sanity: bit `e` is `true` with probability exactly `p e` (so `true` = open has mass `p`). -/
theorem bernoulli_true {p : unitInterval} :
    (bernoulliMeasure true false p).real {true} = p :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

/-- Sanity: a node in `T` reaches `T` surely. -/
theorem reaches_of_mem {V E : Type} (H : E → Set V) (ω : E → Bool) {x : V} {T : Set V}
    (hx : x ∈ T) : Reaches H ω x T :=
  ⟨x, hx, .refl⟩

end G9GluingStmt
