import Mathlib

/-!
R5 probe for `ComparatorChallenges/CriticalZ3.lean` (Mathlib only).
The challenge definitions are copied verbatim under the namespace `R5Probe.CriticalZ3`.
Checks:
1. `bernoulliMeasure true false q` gives mass `q` to `true` (so `true` = open, `P(open) = p`);
   the one-coordinate marginals of `bondLaw p` / `siteLaw p` are that Bernoulli law;
   the coordinates are mutually independent; `parameter` is the identity on `[0,1]`.
2. Bond encoding: `(x,i) ↦ s(x, step x i)` is a bijection from `Bond` onto the nearest-neighbour
   edges of ℤ³, and `BondOpen ω x y ↔ ∃ b, ends b = s(x,y) ∧ ω b = true`.
3. Site encoding edge cases; measurability of the infinite-cluster events;
   the defining sets contain `1`; the critical values lie in `[0,1]` and are true infima.
4. The conclusion for `x = 0` is `θ(p_c) = 0`.
-/

namespace R5Probe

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

/-! ### 1. Which outcome has mass `p`; marginals; independence; `parameter` -/

/-- `true` receives mass `q`. -/
theorem bernoulli_true (q : Set.Icc (0 : ℝ) 1) :
    (bernoulliMeasure true false q).real {true} = q := by
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)]

theorem bernoulli_false (q : Set.Icc (0 : ℝ) 1) :
    (bernoulliMeasure true false q).real {false} = 1 - q := by
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl]

theorem parameter_coe {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : (parameter p : ℝ) = p := by
  simp [parameter, min_eq_right hp.2, max_eq_right hp.1]

theorem bondLaw_isProb (p : ℝ) : IsProbabilityMeasure (bondLaw p) := by
  unfold bondLaw; infer_instance

theorem siteLaw_isProb (p : ℝ) : IsProbabilityMeasure (siteLaw p) := by
  unfold siteLaw; infer_instance

theorem bondLaw_map_eval (p : ℝ) (b : Bond) :
    (bondLaw p).map (fun ω => ω b) = bernoulliMeasure true false (parameter p) := by
  rw [bondLaw, Measure.infinitePi_map_eval]

theorem siteLaw_map_eval (p : ℝ) (x : Vertex) :
    (siteLaw p).map (fun ω => ω x) = bernoulliMeasure true false (parameter p) := by
  rw [siteLaw, Measure.infinitePi_map_eval]

/-- `P_p(bond b open) = p` for `p ∈ [0,1]`. -/
theorem bond_open_prob {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Bond) :
    (bondLaw p).real {ω | ω b = true} = p := by
  have h := congrArg (fun μ : Measure Bool => μ.real {true}) (bondLaw_map_eval p b)
  rw [map_measureReal_apply (measurable_pi_apply b) (measurableSet_singleton true)] at h
  have hpre : (fun ω : BondConfig => ω b) ⁻¹' {true} = {ω | ω b = true} := by ext; simp
  rw [hpre] at h
  rw [h, bernoulli_true, parameter_coe hp]

theorem site_open_prob {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : Vertex) :
    (siteLaw p).real {ω | ω x = true} = p := by
  have h := congrArg (fun μ : Measure Bool => μ.real {true}) (siteLaw_map_eval p x)
  rw [map_measureReal_apply (measurable_pi_apply x) (measurableSet_singleton true)] at h
  have hpre : (fun ω : SiteConfig => ω x) ⁻¹' {true} = {ω | ω x = true} := by ext; simp
  rw [hpre] at h
  rw [h, bernoulli_true, parameter_coe hp]

/-- Bond states are mutually independent under `bondLaw p`. -/
theorem bondLaw_iIndep (p : ℝ) :
    iIndepFun (fun (b : Bond) (ω : BondConfig) => ω b) (bondLaw p) := by
  have := bondLaw_isProb p
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun b => measurable_pi_apply b)]
  have h2 : (fun b : Bond => (bondLaw p).map (fun ω : BondConfig => ω b)) =
      fun _ => bernoulliMeasure true false (parameter p) := funext fun b => bondLaw_map_eval p b
  rw [h2]
  have h : (fun (ω : BondConfig) (b : Bond) => ω b) = id := rfl
  rw [h, Measure.map_id]
  rfl

theorem siteLaw_iIndep (p : ℝ) :
    iIndepFun (fun (x : Vertex) (ω : SiteConfig) => ω x) (siteLaw p) := by
  have := siteLaw_isProb p
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun x => measurable_pi_apply x)]
  have h2 : (fun x : Vertex => (siteLaw p).map (fun ω : SiteConfig => ω x)) =
      fun _ => bernoulliMeasure true false (parameter p) := funext fun x => siteLaw_map_eval p x
  rw [h2]
  have h : (fun (ω : SiteConfig) (x : Vertex) => ω x) = id := rfl
  rw [h, Measure.map_id]
  rfl

/-- `parameter` clamps: below 0 it is 0, above 1 it is 1. -/
example : (parameter (-3) : ℝ) = 0 := by norm_num [parameter]
example : (parameter 7 : ℝ) = 1 := by norm_num [parameter]

/-! ### 2. Bond encoding: each nearest-neighbour edge exactly once -/

/-- The unordered edge carried by a bond. -/
def ends (b : Bond) : Sym2 Vertex := s(b.1, step b.1 b.2)

theorem step_ne (x : Vertex) (i : Fin 3) : step x i ≠ x := by
  intro h
  have := congrFun h i
  simp [step] at this

theorem step_step_ne (x y : Vertex) (i j : Fin 3) : ¬ (y = step x i ∧ x = step y j) := by
  rintro ⟨h1, h2⟩
  have := congrFun h2 i
  rw [h1] at this
  simp only [step] at this
  split_ifs at this <;> omega

theorem step_inj (x : Vertex) {i j : Fin 3} (h : step x i = step x j) : i = j := by
  by_contra hij
  have := congrFun h i
  simp [step] at this
  exact hij this.symm

theorem ends_injective : Function.Injective ends := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  simp only [ends, Sym2.eq_iff] at h
  rcases h with ⟨hxy, hs⟩ | ⟨h1, h2⟩
  · subst hxy
    rw [step_inj x hs]
  · exact absurd ⟨h2.symm, h1⟩ (step_step_ne x y i j)

/-- The range of `ends` is exactly the set of nearest-neighbour pairs. -/
theorem mem_range_ends (x y : Vertex) : s(x, y) ∈ Set.range ends ↔ NearestNeighbor x y := by
  constructor
  · rintro ⟨⟨z, i⟩, h⟩
    simp only [ends, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨(x, i), by simp [ends, h]⟩
    · exact ⟨(y, i), by simp [ends, h, Sym2.eq_swap]⟩

/-- `BondOpen ω x y` holds iff the (unique) bond carrying the edge `{x,y}` is open. -/
theorem bondOpen_iff (ω : BondConfig) (x y : Vertex) :
    BondOpen ω x y ↔ ∃ b : Bond, ends b = s(x, y) ∧ ω b = true := by
  constructor
  · rintro (⟨i, rfl, h⟩ | ⟨i, rfl, h⟩)
    · exact ⟨(x, i), rfl, h⟩
    · exact ⟨(y, i), Sym2.eq_swap, h⟩
  · rintro ⟨⟨z, i⟩, he, h⟩
    simp only [ends, Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨i, rfl, h⟩
    · exact Or.inr ⟨i, rfl, h⟩

/-- No loops. -/
theorem not_bondOpen_self (ω : BondConfig) (x : Vertex) : ¬ BondOpen ω x x := by
  rintro (⟨i, h, _⟩ | ⟨i, h, _⟩) <;> exact step_ne x i h.symm

/-! ### 3. Site encoding, measurability, the critical values -/

theorem siteCluster_closed_origin (ω : SiteConfig) (x : Vertex) (h : ω x = false) :
    siteCluster ω x = ∅ := by
  ext y; simp [siteCluster, SiteConnected, h]

theorem mem_siteCluster_self (ω : SiteConfig) (x : Vertex) (h : ω x = true) :
    x ∈ siteCluster ω x := ⟨h, .refl⟩

/-- Every vertex of a site cluster is open (standard site percolation). -/
theorem siteCluster_open (ω : SiteConfig) (x y : Vertex) (h : y ∈ siteCluster ω x) :
    ω y = true := by
  obtain ⟨hx, hr⟩ := h
  induction hr with
  | refl => exact hx
  | tail _ hab _ => exact hab.2.2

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

theorem bondLaw_one : bondLaw 1 = Measure.dirac (fun _ => true) := by
  have h : parameter 1 = 1 := Subtype.ext (by simp [parameter])
  simp only [bondLaw, h]
  simp

theorem siteLaw_one : siteLaw 1 = Measure.dirac (fun _ => true) := by
  have h : parameter 1 = 1 := Subtype.ext (by simp [parameter])
  simp only [siteLaw, h]
  simp

def ray (n : ℕ) : Vertex := fun j => if j = 0 then (n : ℤ) else 0

theorem ray_succ (n : ℕ) : ray (n + 1) = step (ray n) 0 := by
  funext j; by_cases hj : j = 0
  · subst hj; simp [ray, step]
  · simp [ray, step, hj, Ne.symm hj]

theorem ray_injective : Function.Injective ray := by
  intro n m h
  have := congrFun h 0
  simpa [ray] using this

theorem bondLaw_one_infinite : bondLaw 1 (bondInfiniteAt 0) = 1 := by
  rw [bondLaw_one, Measure.dirac_apply' _ (measurableSet_bondInfiniteAt 0)]
  have hmem : (fun _ => true : BondConfig) ∈ bondInfiniteAt 0 := by
    apply (Set.infinite_range_of_injective ray_injective).mono
    rintro y ⟨n, rfl⟩
    induction n with
    | zero => have : ray 0 = 0 := by funext j; simp [ray]
              rw [this]; exact .refl
    | succ n ih => exact Relation.ReflTransGen.tail ih (Or.inl ⟨0, ray_succ n, rfl⟩)
  simp [Set.indicator_of_mem hmem]

theorem siteLaw_one_infinite : siteLaw 1 (siteInfiniteAt 0) = 1 := by
  rw [siteLaw_one, Measure.dirac_apply' _ (measurableSet_siteInfiniteAt 0)]
  have hmem : (fun _ => true : SiteConfig) ∈ siteInfiniteAt 0 := by
    apply (Set.infinite_range_of_injective ray_injective).mono
    rintro y ⟨n, rfl⟩
    refine ⟨rfl, ?_⟩
    induction n with
    | zero => have : ray 0 = 0 := by funext j; simp [ray]
              rw [this]
    | succ n ih => exact Relation.ReflTransGen.tail ih ⟨⟨0, Or.inl (ray_succ n)⟩, rfl, rfl⟩
  simp [Set.indicator_of_mem hmem]

/-- `1` is in the bond defining set, so it is nonempty (the `sInf ∅ = 0` case cannot occur). -/
theorem one_mem_bond : (1 : ℝ) ∈ {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < bondLaw p (bondInfiniteAt 0)} :=
  ⟨⟨zero_le_one, le_rfl⟩, by rw [bondLaw_one_infinite]; exact one_pos⟩

theorem one_mem_site : (1 : ℝ) ∈ {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < siteLaw p (siteInfiniteAt 0)} :=
  ⟨⟨zero_le_one, le_rfl⟩, by rw [siteLaw_one_infinite]; exact one_pos⟩

/-- `bondCritical` is the genuine greatest lower bound of the defining set, and lies in `[0,1]`. -/
theorem bondCritical_isGLB :
    IsGLB {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < bondLaw p (bondInfiniteAt 0)} bondCritical :=
  isGLB_csInf ⟨1, one_mem_bond⟩ ⟨0, fun _ h => h.1.1⟩

theorem siteCritical_isGLB :
    IsGLB {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < siteLaw p (siteInfiniteAt 0)} siteCritical :=
  isGLB_csInf ⟨1, one_mem_site⟩ ⟨0, fun _ h => h.1.1⟩

theorem bondCritical_mem : bondCritical ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bondCritical_isGLB.2 fun _ h => h.1.1, bondCritical_isGLB.1 one_mem_bond⟩

theorem siteCritical_mem : siteCritical ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨siteCritical_isGLB.2 fun _ h => h.1.1, siteCritical_isGLB.1 one_mem_site⟩

/-- At the critical point the clamp in `parameter` is inert. -/
theorem parameter_bondCritical : (parameter bondCritical : ℝ) = bondCritical :=
  parameter_coe bondCritical_mem

theorem parameter_siteCritical : (parameter siteCritical : ℝ) = siteCritical :=
  parameter_coe siteCritical_mem

/-- Below the critical value the origin a.s. lies in a finite cluster (infimum property). -/
theorem bond_below {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h : p < bondCritical) :
    bondLaw p (bondInfiniteAt 0) = 0 := by
  by_contra hne
  exact absurd (bondCritical_isGLB.1 ⟨hp, pos_iff_ne_zero.mpr hne⟩) (not_le.mpr h)

/-! ### 4. The conclusion specialises to `θ(p_c) = 0` -/

theorem conclusion_gives_theta_bond
    (h : ∀ᵐ ω ∂bondLaw bondCritical, ∀ x : Vertex, (bondCluster ω x).Finite) :
    bondLaw bondCritical (bondInfiniteAt 0) = 0 := by
  rw [ae_iff] at h
  apply measure_mono_null _ h
  intro ω hω hall
  exact hω (hall 0)

theorem conclusion_gives_theta_site
    (h : ∀ᵐ ω ∂siteLaw siteCritical, ∀ x : Vertex, (siteCluster ω x).Finite) :
    siteLaw siteCritical (siteInfiniteAt 0) = 0 := by
  rw [ae_iff] at h
  apply measure_mono_null _ h
  intro ω hω hall
  exact hω (hall 0)

end CriticalZ3

end R5Probe

#print axioms R5Probe.CriticalZ3.bondLaw_iIndep
#print axioms R5Probe.CriticalZ3.bondOpen_iff
#print axioms R5Probe.CriticalZ3.bondCritical_mem
#print axioms R5Probe.CriticalZ3.siteCritical_isGLB
