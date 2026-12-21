import Mathlib

/-!
R5 probe for `ComparatorChallenges/CriticalZ3.lean` (Mathlib only): point 4.
The challenge definitions are copied verbatim under the namespace `R5Translation.CriticalZ3`.
Translation invariance of `bondLaw p` / `siteLaw p` for the infinite-cluster events, hence
`(∀ᵐ ω ∂law p, ∀ x, cluster ω x finite) ↔ law p (infiniteAt 0) = 0` for every `p`;
in particular the challenge's conclusion is exactly `θ_bond(p_c) = 0 ∧ θ_site(p_c) = 0`.
-/

namespace R5Translation

open MeasureTheory ProbabilityTheory

namespace CriticalZ3

abbrev Vertex := Fin 3 → ℤ
abbrev Bond := Vertex × Fin 3
abbrev BondConfig := Bond → Bool
abbrev SiteConfig := Vertex → Bool

def step (x : Vertex) (i : Fin 3) : Vertex := fun j => x j + if i = j then 1 else 0

def NearestNeighbor (x y : Vertex) : Prop :=
  ∃ i : Fin 3, y = step x i ∨ x = step y i

def BondOpen (ω : BondConfig) (x y : Vertex) : Prop :=
  (∃ i : Fin 3, y = step x i ∧ ω (x, i) = true) ∨
  (∃ i : Fin 3, x = step y i ∧ ω (y, i) = true)

def SiteOpen (ω : SiteConfig) (x y : Vertex) : Prop :=
  NearestNeighbor x y ∧ ω x = true ∧ ω y = true

def BondConnected (ω : BondConfig) (x y : Vertex) : Prop :=
  Relation.ReflTransGen (BondOpen ω) x y

def SiteConnected (ω : SiteConfig) (x y : Vertex) : Prop :=
  ω x = true ∧ Relation.ReflTransGen (SiteOpen ω) x y

def bondCluster (ω : BondConfig) (x : Vertex) : Set Vertex :=
  {y | BondConnected ω x y}

def siteCluster (ω : SiteConfig) (x : Vertex) : Set Vertex :=
  {y | SiteConnected ω x y}

def bondInfiniteAt (x : Vertex) : Set BondConfig := {ω | (bondCluster ω x).Infinite}
def siteInfiniteAt (x : Vertex) : Set SiteConfig := {ω | (siteCluster ω x).Infinite}

noncomputable def parameter (p : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 p), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

noncomputable def bondLaw (p : ℝ) : Measure BondConfig :=
  Measure.infinitePi (fun _ : Bond => bernoulliMeasure true false (parameter p))

noncomputable def siteLaw (p : ℝ) : Measure SiteConfig :=
  Measure.infinitePi (fun _ : Vertex => bernoulliMeasure true false (parameter p))

noncomputable def bondCritical : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < bondLaw p (bondInfiniteAt 0)}

noncomputable def siteCritical : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < siteLaw p (siteInfiniteAt 0)}

/-! ### Reindexing an i.i.d. product -/

theorem map_reindex {E : Type} [Countable E] (e : E ≃ E) (ν : Measure Bool) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : E => ν)).map (fun ω i => ω (e i)) =
      Measure.infinitePi (fun _ : E => ν) := by
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : E => ν) e.symm
  have he : ((MeasurableEquiv.piCongrLeft (fun _ : E => Bool) e.symm) : (E → Bool) → E → Bool) =
      fun ω i => ω (e i) := by
    funext ω i
    change Equiv.piCongrLeft (fun _ : E => Bool) e.symm ω i = _
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  simpa only [he] using h

theorem reindex_prob {E : Type} [Countable E] (e : E ≃ E) (ν : Measure Bool) [IsProbabilityMeasure ν]
    (A : Set (E → Bool)) (hA : MeasurableSet A) :
    Measure.infinitePi (fun _ : E => ν) ((fun ω i => ω (e i)) ⁻¹' A) =
      Measure.infinitePi (fun _ : E => ν) A := by
  have hm : Measurable (fun (ω : E → Bool) (i : E) => ω (e i)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i))
  rw [← Measure.map_apply hm hA, map_reindex]

/-! ### Measurability (as in the main probe) -/

def PathLength {V : Type} (r : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, PathLength r n x z ∧ r z y

theorem rtg_iff {V : Type} {r : V → V → Prop} {x y : V} :
    Relation.ReflTransGen r x y ↔ ∃ n, PathLength r n x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail y z _ hy ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, y, hn, hy⟩
  · rintro ⟨n, hn⟩
    induction n generalizing y with
    | zero => cases hn; exact .refl
    | succ n ih =>
      obtain ⟨z, hz, hy⟩ := hn
      exact (ih hz).tail hy

theorem measurable_rtg {Ω : Type} [MeasurableSpace Ω] (r : Ω → Vertex → Vertex → Prop)
    (hr : ∀ x y, Measurable fun ω => r ω x y) (x y : Vertex) :
    Measurable fun ω => Relation.ReflTransGen (r ω) x y := by
  have hpath (n : ℕ) : ∀ y, Measurable fun ω => PathLength (r ω) n x y := by
    induction n with
    | zero => intro y; exact measurable_const
    | succ n ih => intro y; exact Measurable.exists fun z => (ih z).and (hr z y)
  simp_rw [rtg_iff]
  exact Measurable.exists fun n => hpath n y

theorem measurable_bondOpen (x y : Vertex) : Measurable fun ω : BondConfig => BondOpen ω x y := by
  unfold BondOpen
  refine Measurable.or ?_ ?_
  · exact Measurable.exists fun i => measurable_const.and
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply (x, i)) measurable_const))
  · exact Measurable.exists fun i => measurable_const.and
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply (y, i)) measurable_const))

theorem measurable_siteOpen (x y : Vertex) : Measurable fun ω : SiteConfig => SiteOpen ω x y :=
  measurable_const.and
    ((measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply x) measurable_const)).and
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply y) measurable_const)))

theorem measurableSet_bondInfiniteAt (x : Vertex) : MeasurableSet (bondInfiniteAt x) := by
  have hc : Measurable fun ω => bondCluster ω x :=
    measurable_set_iff.2 fun y => measurable_rtg BondOpen measurable_bondOpen x y
  exact hc MeasurableSet.setOfPred_infinite

theorem measurableSet_siteInfiniteAt (x : Vertex) : MeasurableSet (siteInfiniteAt x) := by
  have hc : Measurable fun ω => siteCluster ω x :=
    measurable_set_iff.2 fun y =>
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply x) measurable_const)).and
        (measurable_rtg SiteOpen measurable_siteOpen x y)
  exact hc MeasurableSet.setOfPred_infinite

/-! ### Translations -/

def shiftB (x : Vertex) : Bond ≃ Bond := Equiv.prodCongr (Equiv.addRight x) (Equiv.refl _)

theorem step_add (u x : Vertex) (i : Fin 3) : step (u + x) i = step u i + x := by
  funext j; simp only [step, Pi.add_apply]; ring

theorem step_add_iff (u v x : Vertex) (i : Fin 3) : v + x = step (u + x) i ↔ v = step u i := by
  rw [step_add]; exact add_left_inj x

theorem bondOpen_shift (ω : BondConfig) (x u v : Vertex) :
    BondOpen (fun b => ω (shiftB x b)) u v ↔ BondOpen ω (u + x) (v + x) := by
  simp only [BondOpen, shiftB, Equiv.prodCongr_apply, Equiv.coe_addRight, Equiv.refl_apply,
    Prod.map, step_add_iff]

theorem nn_shift (x u v : Vertex) : NearestNeighbor u v ↔ NearestNeighbor (u + x) (v + x) := by
  simp only [NearestNeighbor, step_add_iff]

theorem siteOpen_shift (ω : SiteConfig) (x u v : Vertex) :
    SiteOpen (fun y => ω (Equiv.addRight x y)) u v ↔ SiteOpen ω (u + x) (v + x) := by
  simp only [SiteOpen, Equiv.coe_addRight, ← nn_shift]

theorem rtg_shift {r s : Vertex → Vertex → Prop} (x : Vertex)
    (h : ∀ u v, r u v ↔ s (u + x) (v + x)) (v : Vertex) :
    Relation.ReflTransGen r 0 v ↔ Relation.ReflTransGen s x (v + x) := by
  constructor
  · intro hr
    have := hr.lift (fun u => u + x) (fun a b hab => (h a b).mp hab)
    simp only [Function.onFun, zero_add] at this
    exact this
  · intro hs
    have := hs.lift (fun u => u - x) (fun a b hab => (h (a - x) (b - x)).mpr (by simpa using hab))
    simp only [Function.onFun, sub_self, add_sub_cancel_right] at this
    exact this

theorem infinite_shift {S S' : Set Vertex} (x : Vertex) (h : S = (· + x) ⁻¹' S') :
    S.Infinite ↔ S'.Infinite := by
  subst h
  constructor
  · intro hi hf
    exact hi (hf.preimage (fun a _ b _ hab => add_right_cancel hab))
  · intro hi
    exact hi.preimage (fun y _ => ⟨y - x, by simp⟩)

theorem bond_shift_mem (ω : BondConfig) (x : Vertex) :
    (fun b => ω (shiftB x b)) ∈ bondInfiniteAt 0 ↔ ω ∈ bondInfiniteAt x := by
  apply infinite_shift x
  ext v
  exact rtg_shift x (bondOpen_shift ω x) v

theorem site_shift_mem (ω : SiteConfig) (x : Vertex) :
    (fun y => ω (Equiv.addRight x y)) ∈ siteInfiniteAt 0 ↔ ω ∈ siteInfiniteAt x := by
  apply infinite_shift x
  ext v
  simp only [siteCluster, SiteConnected, Set.mem_ofPred_eq, Set.mem_preimage, Equiv.coe_addRight,
    zero_add]
  exact and_congr_right fun _ => rtg_shift x (siteOpen_shift ω x) v

theorem bond_translation (p : ℝ) (x : Vertex) :
    bondLaw p (bondInfiniteAt x) = bondLaw p (bondInfiniteAt 0) := by
  have he : (fun (ω : BondConfig) b => ω (shiftB x b)) ⁻¹' bondInfiniteAt 0 = bondInfiniteAt x := by
    ext ω; exact bond_shift_mem ω x
  rw [← he]
  exact reindex_prob (shiftB x) _ _ (measurableSet_bondInfiniteAt 0)

theorem site_translation (p : ℝ) (x : Vertex) :
    siteLaw p (siteInfiniteAt x) = siteLaw p (siteInfiniteAt 0) := by
  have he : (fun (ω : SiteConfig) y => ω (Equiv.addRight x y)) ⁻¹' siteInfiniteAt 0 =
      siteInfiniteAt x := by
    ext ω; exact site_shift_mem ω x
  rw [← he]
  exact reindex_prob (Equiv.addRight x) _ _ (measurableSet_siteInfiniteAt 0)

/-! ### Point 4: the conclusion is equivalent to `θ(p) = 0` (at any `p`, so at `p_c`) -/

theorem bond_conclusion_iff (p : ℝ) :
    (∀ᵐ ω ∂bondLaw p, ∀ x : Vertex, (bondCluster ω x).Finite) ↔
      bondLaw p (bondInfiniteAt 0) = 0 := by
  rw [ae_all_iff]
  constructor
  · intro h
    have h0 := h 0
    rw [ae_iff] at h0
    exact h0
  · intro h x
    rw [ae_iff]
    exact (bond_translation p x).trans h

theorem site_conclusion_iff (p : ℝ) :
    (∀ᵐ ω ∂siteLaw p, ∀ x : Vertex, (siteCluster ω x).Finite) ↔
      siteLaw p (siteInfiniteAt 0) = 0 := by
  rw [ae_all_iff]
  constructor
  · intro h
    have h0 := h 0
    rw [ae_iff] at h0
    exact h0
  · intro h x
    rw [ae_iff]
    exact (site_translation p x).trans h

/-- The challenge conclusion, restated: it is exactly `θ_bond(p_c^bond) = 0 ∧ θ_site(p_c^site) = 0`. -/
theorem challenge_iff :
    ((∀ᵐ ω ∂bondLaw bondCritical, ∀ x : Vertex, (bondCluster ω x).Finite) ∧
      (∀ᵐ ω ∂siteLaw siteCritical, ∀ x : Vertex, (siteCluster ω x).Finite)) ↔
    (bondLaw bondCritical (bondInfiniteAt 0) = 0 ∧ siteLaw siteCritical (siteInfiniteAt 0) = 0) :=
  and_congr (bond_conclusion_iff _) (site_conclusion_iff _)

end CriticalZ3

end R5Translation

#print axioms R5Translation.CriticalZ3.challenge_iff
