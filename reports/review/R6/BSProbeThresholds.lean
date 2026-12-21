import Mathlib

/-!
R6 probe (thresholds and operators) for `ComparatorChallenges/BenjaminiSchramm.lean`
(the same text appears in `CayleyPercolation.lean` lines 14–55). Mathlib only.

Definitions copied verbatim: BenjaminiSchramm.lean lines 12–89, 99–104, 131–139
(the `run_elab` cache resets are omitted; they declare nothing).
Checks:
* under `Connected` + `LocallyFinite`, `V` and `E` are countable, so the connection, existence and
  uniqueness events are measurable (no outer-measure effect in `pc`, `pu`, `twoPoint`);
* endpoint values; `pc` and `pu` are infima of nonempty sets (`1` is in both), `pc ≤ pu`;
* `T_0` is the identity (so `0` is in the `ptwo` and `pexp` sets) and every operator with kernel
  `T_0` has norm `≥ 1`; hence `MainConclusion G` forces `0 < pc G`;
* `T_1` is not bounded on an infinite connected graph (`1` is not in the `ptwo` set).
-/

namespace R6ProbeT

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Percolation
universe u v
variable {V : Type u} {E : Type v}

abbrev BondGraph (V : Type u) (E : Type v) := E → Sym2 V

def Adj (G : BondGraph V E) (x y : V) : Prop := ∃ e, G e = s(x, y)

def LocallyFinite (G : BondGraph V E) : Prop := ∀ x, {e | x ∈ G e}.Finite

def Connected (G : BondGraph V E) : Prop :=
  ∀ x y, Relation.ReflTransGen (Adj G) x y

def IsAut (G : BondGraph V E) (a : V ≃ V) (b : E ≃ E) : Prop :=
  ∀ e, G (b e) = (G e).map a

def QuasiTransitive (G : BondGraph V E) : Prop :=
  ∃ representatives : Finset V, ∀ x, ∃ o ∈ representatives,
    ∃ a : V ≃ V, ∃ b : E ≃ E, IsAut G a b ∧ a o = x

def vertexBoundary (G : BondGraph V E) (A : Finset V) : Set V :=
  {y | y ∉ A ∧ ∃ x ∈ A, Adj G x y}

noncomputable def hV (G : BondGraph V E) : ℝ :=
  sInf {r | ∃ A : Finset V, A.Nonempty ∧
    r = (vertexBoundary G A).ncard / (A.card : ℝ)}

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

noncomputable abbrev Hilbert (V : Type u) := lp (fun _ : V => ℂ) 2

noncomputable def HasKernel [DecidableEq V]
    (G : BondGraph V E) (p : unitInterval)
    (A : Hilbert V →L[ℂ] Hilbert V) : Prop :=
  ∀ x y, (A (lp.single 2 y (1 : ℂ))) x = (twoPoint G p x y : ℂ)

noncomputable def OperatorBounded (G : BondGraph V E) (p : unitInterval) : Prop := by
  classical
  exact ∃ A : Hilbert V →L[ℂ] Hilbert V, HasKernel G p A

noncomputable def operatorNorm (G : BondGraph V E) (p : unitInterval) : ℝ≥0∞ := by
  classical
  exact sInf {r | ∃ A : Hilbert V →L[ℂ] Hilbert V,
    HasKernel G p A ∧ r = ENNReal.ofReal ‖A‖}

noncomputable def ptwo (G : BondGraph V E) : unitInterval :=
  sSup {p | OperatorBounded G p}

noncomputable def labelLaw : Measure (E → unitInterval) :=
  Measure.infinitePi (fun _ => (volume : Measure unitInterval))

def openEdges (labels : E → unitInterval) (p : unitInterval) : Set E :=
  {e | labels e ≤ p}

def MainConclusion (G : BondGraph V E) : Prop :=
  (sSup {r | ∃ p : unitInterval, p < pc G ∧ r = operatorNorm G p} =
    operatorNorm G (pc G)) ∧
  operatorNorm G (pc G) < ⊤ ∧
  pc G < ptwo G ∧ ptwo G ≤ pu G ∧
  ∃ p₁ p₂ : unitInterval, pc G < p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧
    ∀ᵐ labels ∂(labelLaw : Measure (E → unitInterval)),
      ∀ p ∈ Set.Icc p₁ p₂, (infiniteClusters G (openEdges labels p)).Infinite

end Percolation

namespace Percolation
universe u v
variable {V : Type u} {E : Type v}
attribute [local instance] Classical.propDecidable

def openSimpleGraph (G : BondGraph V E) (ω : Set E) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e ∈ ω, G e = s(x,y)
  symm := ⟨by
    rintro x y ⟨hxy, e, he, h⟩
    exact ⟨hxy.symm, e, he, h.trans (Sym2.eq_swap ..)⟩⟩
  loopless := ⟨by simp⟩

end Percolation

namespace Percolation.BenjaminiSchramm
universe u v
variable {V : Type u} {E : Type v}
attribute [local instance] Classical.decEq

noncomputable def graphDistance (G : BondGraph V E) (x y : V) : ℕ :=
  (openSimpleGraph G Set.univ).dist x y

def ExponentialDecay (G : BondGraph V E) (p : unitInterval) : Prop :=
  ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ x y,
    twoPoint G p x y ≤ A * Real.exp (-a * graphDistance G x y)

noncomputable def pexp (G : BondGraph V E) : unitInterval :=
  sSup {p | ExponentialDecay G p}

end Percolation.BenjaminiSchramm

/-! ### Facts -/

namespace Percolation
universe u v
variable {V : Type u} {E : Type v}

instance law_isProb (p : unitInterval) : IsProbabilityMeasure (law p : Measure (Set E)) := by
  unfold law; infer_instance

lemma conn_univ_of_connected (G : BondGraph V E) (hc : Connected G) (x y : V) :
    Conn G Set.univ x y := by
  have h := hc x y
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
      obtain ⟨e, he⟩ := hbc
      exact ih.tail ⟨e, Set.mem_univ e, he⟩

lemma conn_empty_iff (G : BondGraph V E) (x y : V) : Conn G ∅ x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hbc _ => obtain ⟨e, he, _⟩ := hbc; simp at he
  · rintro rfl; exact Relation.ReflTransGen.refl

lemma cluster_univ (G : BondGraph V E) (hc : Connected G) (x : V) :
    cluster G Set.univ x = Set.univ :=
  Set.eq_univ_of_forall fun y => conn_univ_of_connected G hc x y

lemma cluster_empty (G : BondGraph V E) (x : V) : cluster G ∅ x = {x} := by
  ext y
  simp only [cluster, Set.mem_setOf_eq, conn_empty_iff, Set.mem_singleton_iff]
  exact eq_comm

lemma conn_symm (G : BondGraph V E) (ω : Set E) {x y : V} (h : Conn G ω x y) : Conn G ω y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
      obtain ⟨e, he, h⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e, he, h.trans Sym2.eq_swap⟩ ih

lemma cluster_eq_iff (G : BondGraph V E) (ω : Set E) (x y : V) :
    cluster G ω x = cluster G ω y ↔ Conn G ω x y := by
  constructor
  · intro h
    have hy : y ∈ cluster G ω y := Relation.ReflTransGen.refl
    rw [← h] at hy
    exact hy
  · intro h
    ext z
    simp only [cluster, Set.mem_setOf_eq]
    exact ⟨fun hxz => (conn_symm G ω h).trans hxz, fun hyz => h.trans hyz⟩

/-! #### Endpoint values (no measurability needed for `law 1`) -/

theorem law_one_unique [Infinite V] (G : BondGraph V E) (hc : Connected G) :
    law 1 {ω : Set E | ∃! C, C ∈ infiniteClusters G ω} = 1 := by
  rw [law, setBernoulli_one]
  apply Measure.dirac_apply_of_mem
  obtain ⟨o⟩ := (inferInstance : Nonempty V)
  refine ⟨Set.univ, ⟨Set.infinite_univ, o, (cluster_univ G hc o).symm⟩, ?_⟩
  rintro C ⟨_, x, rfl⟩
  exact cluster_univ G hc x

theorem law_one_exists [Infinite V] (G : BondGraph V E) (hc : Connected G) :
    law 1 {ω : Set E | (infiniteClusters G ω).Nonempty} = 1 := by
  rw [law, setBernoulli_one]
  apply Measure.dirac_apply_of_mem
  obtain ⟨o⟩ := (inferInstance : Nonempty V)
  exact ⟨Set.univ, Set.infinite_univ, o, (cluster_univ G hc o).symm⟩

/-- The uniqueness set is contained in the existence set, so `pc ≤ pu` always. -/
theorem pc_le_pu (G : BondGraph V E) : pc G ≤ pu G := by
  apply sInf_le_sInf
  intro p hp
  simp only [Set.mem_setOf_eq] at hp ⊢
  have : law p {ω : Set E | ∃! C, C ∈ infiniteClusters G ω} ≤
      law p {ω : Set E | (infiniteClusters G ω).Nonempty} :=
    measure_mono (fun ω ⟨C, hC, _⟩ => ⟨C, hC⟩)
  rw [hp] at this
  exact lt_of_lt_of_le zero_lt_one this

/-- `pc` and `pu` are the greatest lower bounds of nonempty sets (no `sInf ∅ = 1` effect). -/
theorem pc_pu_honest [Infinite V] (G : BondGraph V E) (hc : Connected G) :
    IsGLB {p : unitInterval | 0 < law p {ω : Set E | (infiniteClusters G ω).Nonempty}} (pc G) ∧
    (1 : unitInterval) ∈ {p : unitInterval | 0 < law p {ω : Set E | (infiniteClusters G ω).Nonempty}} ∧
    IsGLB {p : unitInterval | law p {ω : Set E | ∃! C, C ∈ infiniteClusters G ω} = 1} (pu G) ∧
    (1 : unitInterval) ∈ {p : unitInterval | law p {ω : Set E | ∃! C, C ∈ infiniteClusters G ω} = 1} :=
  ⟨isGLB_sInf _, by simp [law_one_exists G hc], isGLB_sInf _, law_one_unique G hc⟩

/-! #### Countability -/

lemma finite_adj (G : BondGraph V E) (hl : LocallyFinite G) (x : V) : {y | Adj G x y}.Finite := by
  classical
  have hf : (⋃ e ∈ {e : E | x ∈ G e}, (↑(G e).toFinset : Set V)).Finite :=
    (hl x).biUnion fun e _ => (G e).toFinset.finite_toSet
  apply hf.subset
  rintro y ⟨e, he⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨e, ?_, ?_⟩ <;> simp [he]

def ball (G : BondGraph V E) (o : V) : ℕ → Set V
  | 0 => {o}
  | n + 1 => ball G o n ∪ ⋃ v ∈ ball G o n, {y | Adj G v y}

lemma ball_finite (G : BondGraph V E) (hl : LocallyFinite G) (o : V) (n : ℕ) :
    (ball G o n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton o
  | succ n ih => exact ih.union (ih.biUnion fun v _ => finite_adj G hl v)

lemma mem_ball (G : BondGraph V E) {o v : V} (h : Relation.ReflTransGen (Adj G) o v) :
    ∃ n, v ∈ ball G o n := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail u w _ huv ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr (Set.mem_iUnion₂.mpr ⟨u, hn, huv⟩)⟩

theorem countable_V (G : BondGraph V E) (hc : Connected G) (hl : LocallyFinite G) :
    Countable V := by
  rcases isEmpty_or_nonempty V with h | ⟨⟨o⟩⟩
  · infer_instance
  · have hcount : (⋃ n : ℕ, ball G o n).Countable :=
      Set.countable_iUnion fun n => (ball_finite G hl o n).countable
    have heq : (⋃ n : ℕ, ball G o n) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro v
      obtain ⟨n, hn⟩ := mem_ball G (hc o v)
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    rw [heq] at hcount
    exact Set.countable_univ_iff.mp hcount

theorem countable_E (G : BondGraph V E) (hc : Connected G) (hl : LocallyFinite G) :
    Countable E := by
  have := countable_V G hc hl
  have hcount : (⋃ v : V, {e : E | v ∈ G e}).Countable :=
    Set.countable_iUnion fun v => (hl v).countable
  have heq : (⋃ v : V, {e : E | v ∈ G e}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro e
    exact Set.mem_iUnion.mpr ⟨(G e).out.1, Sym2.out_fst_mem _⟩
  rw [heq] at hcount
  exact Set.countable_univ_iff.mp hcount

/-! #### Measurability for countable `V`, `E` -/

def reachN (r : V → V → Prop) : ℕ → V → V → Prop
  | 0, v, w => v = w
  | n + 1, v, w => ∃ u, reachN r n v u ∧ r u w

lemma rtg_iff_reachN (r : V → V → Prop) (v w : V) :
    Relation.ReflTransGen r v w ↔ ∃ n, reachN r n v w := by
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

lemma measurable_step [Countable E] (G : BondGraph V E) (a b : V) :
    Measurable (fun ω : Set E => ∃ e ∈ ω, G e = s(a, b)) :=
  Measurable.exists fun e => (measurable_set_mem e).and measurable_const

lemma measurable_reachN [Countable V] [Countable E] (G : BondGraph V E) (n : ℕ) (v w : V) :
    Measurable (fun ω : Set E => reachN (fun a b => ∃ e ∈ ω, G e = s(a, b)) n v w) := by
  induction n generalizing w with
  | zero => exact measurable_const
  | succ n ih => exact Measurable.exists fun u => (ih u).and (measurable_step G u w)

lemma measurable_conn [Countable V] [Countable E] (G : BondGraph V E) (v w : V) :
    Measurable (fun ω : Set E => Conn G ω v w) := by
  unfold Conn
  simp_rw [rtg_iff_reachN]
  exact Measurable.exists fun n => measurable_reachN G n v w

lemma measurableSet_conn [Countable V] [Countable E] (G : BondGraph V E) (v w : V) :
    MeasurableSet {ω : Set E | Conn G ω v w} :=
  measurableSet_setOf.2 (measurable_conn G v w)

lemma measurable_cluster [Countable V] [Countable E] (G : BondGraph V E) (v : V) :
    Measurable (fun ω : Set E => cluster G ω v) := by
  refine measurable_set_iff.2 fun w => ?_
  exact measurable_conn G v w

lemma measurableSet_clusterInfinite [Countable V] [Countable E] (G : BondGraph V E) (v : V) :
    MeasurableSet {ω : Set E | (cluster G ω v).Infinite} :=
  measurable_cluster G v MeasurableSet.setOfPred_infinite

lemma exists_event_eq (G : BondGraph V E) :
    {ω : Set E | (infiniteClusters G ω).Nonempty} = ⋃ v, {ω | (cluster G ω v).Infinite} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨C, hC, v, rfl⟩; exact ⟨v, hC⟩
  · rintro ⟨v, hv⟩; exact ⟨_, hv, v, rfl⟩

theorem measurableSet_exists [Countable V] [Countable E] (G : BondGraph V E) :
    MeasurableSet {ω : Set E | (infiniteClusters G ω).Nonempty} := by
  rw [exists_event_eq]
  exact MeasurableSet.iUnion fun v => measurableSet_clusterInfinite G v

lemma unique_event_eq (G : BondGraph V E) :
    {ω : Set E | ∃! C, C ∈ infiniteClusters G ω} =
      (⋃ v, {ω | (cluster G ω v).Infinite}) ∩
        ⋂ v, ⋂ w, ({ω | (cluster G ω v).Infinite}ᶜ ∪ {ω | (cluster G ω w).Infinite}ᶜ ∪
          {ω | Conn G ω v w}) := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
    Set.mem_union, Set.mem_compl_iff]
  constructor
  · rintro ⟨C, ⟨hCinf, v, rfl⟩, huniq⟩
    refine ⟨⟨v, hCinf⟩, fun a b => ?_⟩
    by_cases ha : (cluster G ω a).Infinite
    · by_cases hb : (cluster G ω b).Infinite
      · right
        have h1 := huniq _ ⟨ha, a, rfl⟩
        have h2 := huniq _ ⟨hb, b, rfl⟩
        exact (cluster_eq_iff G ω a b).1 (h1.trans h2.symm)
      · left; right; exact hb
    · left; left; exact ha
  · rintro ⟨⟨v, hv⟩, hall⟩
    refine ⟨cluster G ω v, ⟨hv, v, rfl⟩, ?_⟩
    rintro C ⟨hC, w, rfl⟩
    rcases hall w v with (h | h) | h
    · exact absurd hC h
    · exact absurd hv h
    · exact (cluster_eq_iff G ω w v).2 h

/-- The uniqueness event in `pu` is a genuine measurable event. -/
theorem measurableSet_unique [Countable V] [Countable E] (G : BondGraph V E) :
    MeasurableSet {ω : Set E | ∃! C, C ∈ infiniteClusters G ω} := by
  rw [unique_event_eq]
  refine (MeasurableSet.iUnion fun v => measurableSet_clusterInfinite G v).inter ?_
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun w =>
    ((measurableSet_clusterInfinite G v).compl.union
      (measurableSet_clusterInfinite G w).compl).union (measurableSet_conn G v w)

/-- Under the challenge hypotheses all three events are measurable. -/
theorem events_measurable (G : BondGraph V E) (hc : Connected G) (hl : LocallyFinite G) :
    MeasurableSet {ω : Set E | (infiniteClusters G ω).Nonempty} ∧
    MeasurableSet {ω : Set E | ∃! C, C ∈ infiniteClusters G ω} ∧
    ∀ x y, MeasurableSet {ω : Set E | Conn G ω x y} := by
  have := countable_V G hc hl
  have := countable_E G hc hl
  exact ⟨measurableSet_exists G, measurableSet_unique G, measurableSet_conn G⟩

theorem law_zero_exists [Countable V] [Countable E] (G : BondGraph V E) :
    law 0 {ω : Set E | (infiniteClusters G ω).Nonempty} = 0 := by
  rw [law, setBernoulli_zero, Measure.dirac_apply' _ (measurableSet_exists G)]
  have : (∅ : Set E) ∉ {ω : Set E | (infiniteClusters G ω).Nonempty} := by
    rintro ⟨C, hC, v, rfl⟩
    rw [cluster_empty] at hC
    exact hC (Set.finite_singleton v)
  simp [this]

/-! #### The two-point function at `p = 0` and `p = 1`; operator thresholds -/

theorem twoPoint_zero [Countable V] [Countable E] [DecidableEq V] (G : BondGraph V E) (x y : V) :
    twoPoint G 0 x y = if x = y then 1 else 0 := by
  unfold twoPoint law
  rw [setBernoulli_zero, Measure.dirac_apply' _ (measurableSet_conn G x y)]
  by_cases h : x = y
  · subst h
    rw [Set.indicator_of_mem (show (∅ : Set E) ∈ {ω : Set E | Conn G ω x x} from
      Relation.ReflTransGen.refl)]
    simp
  · have : (∅ : Set E) ∉ {ω : Set E | Conn G ω x y} := fun h' => h ((conn_empty_iff G x y).1 h')
    simp [h, this]

theorem twoPoint_one (G : BondGraph V E) (hc : Connected G) (x y : V) :
    twoPoint G 1 x y = 1 := by
  unfold twoPoint law
  have hmem : (Set.univ : Set E) ∈ {ω : Set E | Conn G ω x y} := conn_univ_of_connected G hc x y
  rw [setBernoulli_one, Measure.dirac_apply_of_mem hmem]
  simp

theorem hasKernel_zero_id [Countable V] [Countable E] {inst : DecidableEq V} (G : BondGraph V E) :
    HasKernel G 0 (ContinuousLinearMap.id ℂ (Hilbert V)) := by
  intro x y
  rw [ContinuousLinearMap.id_apply, lp.single_apply, twoPoint_zero]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Pi.single_apply]

theorem operatorBounded_zero [Countable V] [Countable E] (G : BondGraph V E) :
    OperatorBounded G 0 := by
  unfold OperatorBounded
  exact ⟨_, hasKernel_zero_id G⟩

theorem one_le_norm_of_hasKernel_zero [Countable V] [Countable E] {inst : DecidableEq V}
    (G : BondGraph V E) (y : V) (A : Hilbert V →L[ℂ] Hilbert V) (hA : HasKernel G 0 A) :
    1 ≤ ‖A‖ := by
  have he : A (lp.single (E := fun _ : V => ℂ) 2 y 1) = lp.single (E := fun _ : V => ℂ) 2 y 1 := by
    apply lp.ext
    funext x
    rw [hA x y, twoPoint_zero, lp.single_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Pi.single_apply]
  have hn : ‖lp.single (E := fun _ : V => ℂ) 2 y 1‖ = 1 := by
    rw [lp.norm_single (by norm_num)]; simp
  have := A.le_opNorm (lp.single (E := fun _ : V => ℂ) 2 y 1)
  rw [he, hn, mul_one] at this
  exact this

theorem one_le_operatorNorm_zero [Countable V] [Countable E] [Nonempty V] (G : BondGraph V E) :
    1 ≤ operatorNorm G 0 := by
  unfold operatorNorm
  apply le_sInf
  rintro r ⟨A, hA, rfl⟩
  obtain ⟨y⟩ := ‹Nonempty V›
  have := one_le_norm_of_hasKernel_zero G y A hA
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal this

/-- `MainConclusion` is not satisfiable with `pc = 0`: its first conjunct then reads
`sSup ∅ = ‖T_0‖`, i.e. `0 = 1`. -/
theorem pc_pos_of_mainConclusion (G : BondGraph V E) [Infinite V] (hc : Connected G)
    (hl : LocallyFinite G) (h : MainConclusion G) : 0 < pc G := by
  have := countable_V G hc hl
  have := countable_E G hc hl
  by_contra hle
  have h0 : pc G = 0 := le_antisymm (not_lt.1 hle) unitInterval.nonneg'
  have h1 := h.1
  rw [h0] at h1
  have hempty : {r | ∃ p : unitInterval, p < 0 ∧ r = operatorNorm G p} = ∅ := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p hp
    exact absurd hp (not_lt.2 unitInterval.nonneg')
  rw [hempty, sSup_empty] at h1
  have h2 := one_le_operatorNorm_zero (E := E) G
  rw [← h1] at h2
  simp at h2

/-- `T_1 ≡ 1` is not bounded on `ℓ²` of an infinite connected graph. -/
theorem not_operatorBounded_one [Infinite V] (G : BondGraph V E) (hc : Connected G) :
    ¬ OperatorBounded G 1 := by
  classical
  unfold OperatorBounded
  rintro ⟨A, hA⟩
  obtain ⟨y⟩ := (inferInstance : Nonempty V)
  have hf : ∀ x, (A (lp.single (E := fun _ : V => ℂ) 2 y 1)) x = 1 := fun x => by
    rw [hA x y, twoPoint_one G hc]; simp
  have hs := (lp.memℓp (A (lp.single (E := fun _ : V => ℂ) 2 y 1))).summable
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simp only [hf, norm_one, Real.one_rpow] at hs
  have := Finite.of_summable_const one_pos hs
  exact not_finite V

theorem exponentialDecay_zero [Countable V] [Countable E] (G : BondGraph V E) :
    BenjaminiSchramm.ExponentialDecay G 0 := by
  classical
  refine ⟨1, 1, one_pos, one_pos, fun x y => ?_⟩
  rw [twoPoint_zero]
  by_cases h : x = y
  · subst h; simp [BenjaminiSchramm.graphDistance]
  · simp only [h, if_false]; positivity

/-- Summary: under the challenge hypotheses the `ptwo` and `pexp` sets contain `0`, the `ptwo` set
omits `1`, and the `pc`, `pu` sets contain `1`. -/
theorem thresholds_well_defined [Infinite V] (G : BondGraph V E) (hc : Connected G)
    (hl : LocallyFinite G) :
    (0 : unitInterval) ∈ {p | OperatorBounded G p} ∧ (1 : unitInterval) ∉ {p | OperatorBounded G p} ∧
    (0 : unitInterval) ∈ {p | BenjaminiSchramm.ExponentialDecay G p} ∧
    IsLUB {p | OperatorBounded G p} (ptwo G) ∧ pc G ≤ pu G := by
  have := countable_V G hc hl
  have := countable_E G hc hl
  exact ⟨operatorBounded_zero G, not_operatorBounded_one G hc, exponentialDecay_zero G,
    isLUB_sSup _, pc_le_pu G⟩

end Percolation

end R6ProbeT

#print axioms R6ProbeT.Percolation.pc_pu_honest
#print axioms R6ProbeT.Percolation.events_measurable
#print axioms R6ProbeT.Percolation.law_zero_exists
#print axioms R6ProbeT.Percolation.pc_pos_of_mainConclusion
#print axioms R6ProbeT.Percolation.thresholds_well_defined
