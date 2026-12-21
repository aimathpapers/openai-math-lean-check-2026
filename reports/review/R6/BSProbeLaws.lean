import Mathlib

/-!
R6 probe (coupling and critical-law encodings) for `ComparatorChallenges/BenjaminiSchramm.lean`.
Mathlib only. Definitions copied verbatim from BenjaminiSchramm.lean lines 12, 35–54, 75–79,
115–116 and 163–167.
Checks:
* the uniform-label coupling used in the simultaneous-nonuniqueness clause has the right
  marginals: pushing `labelLaw` forward by `openEdges · p` gives exactly `law p`, for every `p`
  and every edge type; and `openEdges` is monotone in `p`;
* the real `tsum` in `susceptibility` cannot make `SusceptibilityLaw` hold vacuously: the law
  forces the two-point function to be summable near `pc` (from below).
-/

namespace R6ProbeL

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Percolation
universe u v
variable {V : Type u} {E : Type v}

abbrev BondGraph (V : Type u) (E : Type v) := E → Sym2 V

def Conn (G : BondGraph V E) (ω : Set E) (x y : V) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ e ∈ ω, G e = s(a, b)) x y

def cluster (G : BondGraph V E) (ω : Set E) (x : V) : Set V :=
  {y | Conn G ω x y}

def infiniteClusters (G : BondGraph V E) (ω : Set E) : Set (Set V) :=
  {C | C.Infinite ∧ ∃ x, C = cluster G ω x}

noncomputable def law (p : unitInterval) : Measure (Set E) :=
  setBernoulli Set.univ p

noncomputable def pc (G : BondGraph V E) : unitInterval :=
  sInf {p | 0 < law p {ω | (infiniteClusters G ω).Nonempty}}

noncomputable def pu (G : BondGraph V E) : unitInterval :=
  sInf {p | law p {ω | ∃! C, C ∈ infiniteClusters G ω} = 1}

noncomputable def twoPoint (G : BondGraph V E) (p : unitInterval) (x y : V) : ℝ :=
  (law p {ω | Conn G ω x y}).toReal

noncomputable def labelLaw : Measure (E → unitInterval) :=
  Measure.infinitePi (fun _ => (volume : Measure unitInterval))

def openEdges (labels : E → unitInterval) (p : unitInterval) : Set E :=
  {e | labels e ≤ p}

end Percolation

namespace Percolation
universe u v
variable {V : Type u} {E : Type v}
attribute [local instance] Classical.propDecidable Classical.decEq

noncomputable def susceptibility (G : BondGraph V E) (p : unitInterval) (x : V) : ℝ :=
  ∑' y, twoPoint G p x y

end Percolation

namespace Percolation.BenjaminiSchramm
universe u v
variable {V : Type u} {E : Type v}
attribute [local instance] Classical.decEq

def SusceptibilityLaw (G : BondGraph V E) : Prop :=
  ∀ x, ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ p : unitInterval, p < pc G → (pc G : ℝ) - p < δ →
      c / ((pc G : ℝ) - p) ≤ susceptibility G p x ∧
      susceptibility G p x ≤ C / ((pc G : ℝ) - p)

end Percolation.BenjaminiSchramm

/-! ### Facts -/

namespace Percolation
universe u v
variable {V : Type u} {E : Type v}

lemma measurable_le_p (p : unitInterval) : Measurable (fun x : unitInterval => x ≤ p) :=
  measurableSet_setOfPred.1 measurableSet_Iic

/-- One uniform label, thresholded at `p`, is a `Ber(p)` bit. -/
lemma map_le_eq_bernoulli (p : unitInterval) :
    (volume : Measure unitInterval).map (fun x => x ≤ p) = bernoulliMeasure True False p := by
  have hmeas := measurable_le_p p
  have hT : (volume : Measure unitInterval).map (fun x => x ≤ p) {True} =
      bernoulliMeasure True False p {True} := by
    rw [Measure.map_apply hmeas (measurableSet_singleton True)]
    have hpre : (fun x : unitInterval => x ≤ p) ⁻¹' {True} = Set.Iic p := by
      ext x; simp
    rw [hpre, unitInterval.volume_Iic,
      bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton True) rfl (by simp)]
    rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
  apply Measure.ext_of_singleton
  intro a
  by_cases ha : a
  · rw [eq_true ha]; exact hT
  · rw [eq_false ha]
    have hc : ({False} : Set Prop) = {True}ᶜ := by ext b; simp
    rw [hc, prob_compl_eq_one_sub (measurableSet_singleton True),
      prob_compl_eq_one_sub (measurableSet_singleton True), hT]

/-- The coupling has the right one-parameter marginals: for every `p`, the open-edge set
`{e | labels e ≤ p}` under `labelLaw` has law exactly `law p`. -/
theorem labelLaw_map_openEdges (p : unitInterval) :
    (labelLaw : Measure (E → unitInterval)).map (fun l => openEdges l p) =
      (law p : Measure (Set E)) := by
  have hmeas := measurable_le_p p
  have hpi : Measurable (fun (l : E → unitInterval) (e : E) => l e ≤ p) :=
    measurable_pi_iff.2 fun e => hmeas.comp (measurable_pi_apply e)
  have hcomp : (fun l : E → unitInterval => openEdges l p) =
      (fun q : E → Prop => {i | q i}) ∘ (fun (l : E → unitInterval) (e : E) => l e ≤ p) := rfl
  have h := Measure.infinitePi_map_pi (μ := fun _ : E => (volume : Measure unitInterval))
    (f := fun _ (x : unitInterval) => x ≤ p) (fun _ => hmeas)
  beta_reduce at h
  rw [hcomp, ← Measure.map_map measurable_setOfPred hpi, labelLaw, h, law,
    setBernoulli_eq_map]
  have hfun : (fun _ : E => (volume : Measure unitInterval).map (fun x => x ≤ p)) =
      fun i : E => bernoulliMeasure (i ∈ Set.univ) False p := by
    funext i
    rw [map_le_eq_bernoulli]
    simp
  rw [hfun]

theorem openEdges_mono (labels : E → unitInterval) {p q : unitInterval} (hpq : p ≤ q) :
    openEdges labels p ⊆ openEdges labels q :=
  fun _ he => le_trans he hpq

/-- `SusceptibilityLaw` cannot be met through the `tsum = 0` convention: it forces summability
of `y ↦ T_p(x, y)` for `p` just below `pc`. -/
theorem summable_of_susceptibilityLaw (G : BondGraph V E)
    (h : BenjaminiSchramm.SusceptibilityLaw G) (x : V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : unitInterval, p < pc G → (pc G : ℝ) - p < δ →
      Summable (fun y => twoPoint G p x y) := by
  obtain ⟨c, C, δ, hc, _, hδ, hb⟩ := h x
  refine ⟨δ, hδ, fun p hp hpδ => ?_⟩
  by_contra hns
  have h1 := (hb p hp hpδ).1
  rw [susceptibility, tsum_eq_zero_of_not_summable hns] at h1
  have hpos : 0 < (pc G : ℝ) - p := sub_pos.2 (Subtype.coe_lt_coe.2 hp)
  have : 0 < c / ((pc G : ℝ) - p) := div_pos hc hpos
  linarith

end Percolation

end R6ProbeL

#print axioms R6ProbeL.Percolation.map_le_eq_bernoulli
#print axioms R6ProbeL.Percolation.labelLaw_map_openEdges
#print axioms R6ProbeL.Percolation.openEdges_mono
#print axioms R6ProbeL.Percolation.summable_of_susceptibilityLaw
