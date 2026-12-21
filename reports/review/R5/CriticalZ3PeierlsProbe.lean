import Mathlib

/-!
R5 probe for `ComparatorChallenges/CriticalZ3.lean` (Mathlib only): non-degeneracy from below.
The challenge definitions are copied verbatim under the namespace `R5Peierls.CriticalZ3`.

Path-counting (Peierls) bound: if the origin's cluster is infinite then, for every `n`, some
self-avoiding nearest-neighbour path of length `n` from the origin is open (all its `n` bonds,
resp. its `n` sites after the origin, are open). There are at most `6^n` direction sequences,
and a self-avoiding one has `n` distinct bonds (resp. sites), so the probability is at most
`(6p)^n → 0` when `p < 1/6`. Hence `bondCritical ≥ 1/6` and `siteCritical ≥ 1/6`; in particular
neither critical value is `0`, so the challenge's conclusion is not trivial.
-/

namespace R5Peierls

open MeasureTheory ProbabilityTheory Filter Topology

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

/-! ### Lattice directions -/

def e (i : Fin 3) : Vertex := fun j => if i = j then 1 else 0

abbrev Dir := Fin 3 × Bool

def dir (d : Dir) : Vertex := if d.2 then e d.1 else -e d.1

theorem step_eq (x : Vertex) (i : Fin 3) : step x i = x + e i := by
  funext j; simp [step, e]

theorem dir_abs (d : Dir) (i : Fin 3) : |dir d i| ≤ 1 := by
  rcases d with ⟨j, b⟩
  cases b <;> by_cases h : j = i <;> simp [dir, e, h]

/-- The bond carrying the edge from `x` in direction `d`. -/
def bondOf (x : Vertex) (d : Dir) : Bond := if d.2 then (x, d.1) else (x - e d.1, d.1)

def ends (b : Bond) : Sym2 Vertex := s(b.1, step b.1 b.2)

theorem ends_bondOf (x : Vertex) (d : Dir) : ends (bondOf x d) = s(x, x + dir d) := by
  rcases d with ⟨i, b⟩
  cases b
  · simp only [bondOf, ends, dir, step_eq, sub_add_cancel, Bool.false_eq_true, ite_false]
    rw [Sym2.eq_swap, sub_eq_add_neg]
  · simp [bondOf, ends, dir, step_eq]

theorem bondOpen_dir {ω : BondConfig} {x y : Vertex} (h : BondOpen ω x y) :
    ∃ d : Dir, y = x + dir d ∧ ω (bondOf x d) = true := by
  rcases h with ⟨i, rfl, h⟩ | ⟨i, rfl, h⟩
  · exact ⟨(i, true), by simp [dir, step_eq], by simpa [bondOf] using h⟩
  · refine ⟨(i, false), ?_, ?_⟩
    · simp [dir, step_eq]
    · simpa [bondOf, step_eq] using h

theorem nn_dir {x y : Vertex} (h : NearestNeighbor x y) : ∃ d : Dir, y = x + dir d := by
  rcases h with ⟨i, rfl | rfl⟩
  · exact ⟨(i, true), by simp [dir, step_eq]⟩
  · exact ⟨(i, false), by simp [dir, step_eq]⟩

theorem step_ne (x : Vertex) (i : Fin 3) : step x i ≠ x := by
  intro h
  have := congrFun h i
  simp [step] at this

theorem not_bondOpen_self (ω : BondConfig) (x : Vertex) : ¬ BondOpen ω x x := by
  rintro (⟨i, h, _⟩ | ⟨i, h, _⟩) <;> exact step_ne x i h.symm

theorem not_nn_self (x : Vertex) : ¬ NearestNeighbor x x := by
  rintro ⟨i, h | h⟩ <;> exact step_ne x i h.symm

/-! ### Walks from direction sequences -/

def pos {n : ℕ} (ds : Fin n → Dir) : ℕ → Vertex
  | 0 => 0
  | k + 1 => pos ds k + if h : k < n then dir (ds ⟨k, h⟩) else 0

theorem pos_succ {n : ℕ} (ds : Fin n → Dir) (k : Fin n) :
    pos ds (k + 1) = pos ds k + dir (ds k) := by
  simp [pos, k.2]

def SAW {n : ℕ} (ds : Fin n → Dir) : Prop :=
  ∀ j k : ℕ, j ≤ n → k ≤ n → pos ds j = pos ds k → j = k

def bnd {n : ℕ} (ds : Fin n → Dir) (k : Fin n) : Bond := bondOf (pos ds k) (ds k)

theorem bnd_injective {n : ℕ} {ds : Fin n → Dir} (hs : SAW ds) : Function.Injective (bnd ds) := by
  intro j k h
  have he := congrArg ends h
  simp only [bnd, ends_bondOf, ← pos_succ, Sym2.eq_iff] at he
  rcases he with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (hs j k (by omega) (by omega) h1)
  · have a := hs j (k + 1) (by omega) (by omega) h1
    have b := hs (j + 1) k (by omega) (by omega) h2
    omega

theorem site_injective {n : ℕ} {ds : Fin n → Dir} (hs : SAW ds) :
    Function.Injective (fun k : Fin n => pos ds (k + 1)) := by
  intro j k h
  have := hs (j + 1) (k + 1) (by omega) (by omega) h
  exact Fin.ext (by omega)

def BE {n : ℕ} (ds : Fin n → Dir) : Set BondConfig :=
  {ω | SAW ds ∧ ∀ k : Fin n, ω (bnd ds k) = true}

def SE {n : ℕ} (ds : Fin n → Dir) : Set SiteConfig :=
  {ω | SAW ds ∧ ∀ k : Fin n, ω (pos ds (k + 1)) = true}

/-! ### Probability of a fixed self-avoiding path being open -/

theorem bern_true_real {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliMeasure true false (parameter p) {true}).toReal = p := by
  have h := bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) (parameter p)
    (measurableSet_singleton true) rfl (by simp)
  rw [Measure.real_def] at h
  rw [h]
  simp [parameter, min_eq_right hp.2, max_eq_right hp.1]

/-- Generic: an injective family of `n` coordinates being all `true` has probability `p^n`. -/
theorem allTrue_le {ι : Type} [Countable ι] [DecidableEq ι] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (f : Fin n → ι) (hf : Function.Injective f) (A : Set (ι → Bool))
    (hA : A ⊆ {ω | ∀ k, ω (f k) = true}) :
    (Measure.infinitePi (fun _ : ι => bernoulliMeasure true false (parameter p))).real A ≤ p ^ n := by
  set μ := Measure.infinitePi (fun _ : ι => bernoulliMeasure true false (parameter p))
  have hsub : A ⊆ Set.pi (↑(Finset.univ.image f)) (fun _ => {true}) := by
    intro ω hω i hi
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hi
    obtain ⟨k, rfl⟩ := hi
    exact hA hω k
  have hpi : μ (Set.pi (↑(Finset.univ.image f)) (fun _ => {true})) =
      ∏ _i ∈ Finset.univ.image f, bernoulliMeasure true false (parameter p) {true} :=
    Measure.infinitePi_pi (fun _ : ι => bernoulliMeasure true false (parameter p))
      (fun _ _ => measurableSet_singleton true)
  calc μ.real A ≤ μ.real (Set.pi (↑(Finset.univ.image f)) (fun _ => {true})) :=
        measureReal_mono hsub
    _ = p ^ n := by
        rw [Measure.real_def, hpi, ENNReal.toReal_prod, Finset.prod_const,
          Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin,
          bern_true_real hp]

theorem BE_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (ds : Fin n → Dir) :
    (bondLaw p).real (BE ds) ≤ p ^ n := by
  by_cases hs : SAW ds
  · exact allTrue_le hp (bnd ds) (bnd_injective hs) (BE ds) (fun ω hω => hω.2)
  · have : BE ds = ∅ := by ext ω; simp [BE, hs]
    rw [this, measureReal_empty]
    exact pow_nonneg hp.1 n

theorem SE_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (ds : Fin n → Dir) :
    (siteLaw p).real (SE ds) ≤ p ^ n := by
  by_cases hs : SAW ds
  · exact allTrue_le hp (fun k : Fin n => pos ds (k + 1)) (site_injective hs) (SE ds)
      (fun ω hω => hω.2)
  · have : SE ds = ∅ := by ext ω; simp [SE, hs]
    rw [this, measureReal_empty]
    exact pow_nonneg hp.1 n

/-! ### Combinatorics: an infinite cluster contains long self-avoiding open paths -/

theorem walk_length_bound (G : SimpleGraph Vertex)
    (hG : ∀ u w, G.Adj u w → ∃ d : Dir, w = u + dir d) {u v : Vertex} (P : G.Walk u v) (i : Fin 3) :
    |v i - u i| ≤ P.length := by
  induction P with
  | nil => simp
  | @cons a b c h q ih =>
    obtain ⟨d, rfl⟩ := hG a b h
    have hd := dir_abs d i
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, Pi.add_apply] at ih ⊢
    calc |c i - a i| = |(c i - (a i + dir d i)) + dir d i| := by ring_nf
      _ ≤ |c i - (a i + dir d i)| + |dir d i| := abs_add_le _ _
      _ ≤ q.length + 1 := add_le_add ih hd

theorem exists_ds (G : SimpleGraph Vertex) (Q : Vertex → Dir → Prop)
    (hG : ∀ u w, G.Adj u w → ∃ d : Dir, w = u + dir d ∧ Q u d)
    {y : Vertex} (P : G.Walk 0 y) (n : ℕ) (hn : n ≤ P.length) :
    ∃ ds : Fin n → Dir, (∀ k, k ≤ n → pos ds k = P.getVert k) ∧ ∀ k : Fin n, Q (pos ds k) (ds k) := by
  have hex : ∀ k : Fin n, ∃ d : Dir, P.getVert (k + 1) = P.getVert k + dir d ∧ Q (P.getVert k) d :=
    fun k => hG _ _ (P.adj_getVert_succ (by omega))
  choose ds hds using hex
  have hpos : ∀ k, k ≤ n → pos ds k = P.getVert k := by
    intro k
    induction k with
    | zero => intro _; simp [pos]
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      rw [pos_succ ds ⟨k, hk'⟩, ih (by omega)]
      exact ((hds ⟨k, hk'⟩).1).symm
  refine ⟨ds, hpos, fun k => ?_⟩
  rw [hpos k (by omega)]
  exact (hds k).2

def box (n : ℕ) : Finset Vertex := Fintype.piFinset (fun _ => Finset.Icc (-(n : ℤ)) n)

theorem far_of_not_mem_box {n : ℕ} {y : Vertex} (hy : y ∉ box n) : ∃ i, (n : ℤ) < |y i| := by
  by_contra h
  push Not at h
  apply hy
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  exact abs_le.mp (h i)

/-- Given a walk from `0` to a far vertex, a self-avoiding sub-path of length `≥ n`. -/
theorem long_path {n : ℕ} (G : SimpleGraph Vertex) (hG : ∀ u w, G.Adj u w → ∃ d : Dir, w = u + dir d)
    {y : Vertex} (hy : y ∉ box n) (W : G.Walk 0 y) :
    ∃ P : G.Walk 0 y, P.IsPath ∧ n ≤ P.length := by
  refine ⟨W.bypass, W.bypass_isPath, ?_⟩
  obtain ⟨i, hi⟩ := far_of_not_mem_box hy
  have := walk_length_bound G hG W.bypass i
  simp only [Pi.zero_apply, sub_zero] at this
  exact_mod_cast (hi.trans_le this).le

def bondGraph (ω : BondConfig) : SimpleGraph Vertex where
  Adj := BondOpen ω
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x => not_bondOpen_self ω x⟩

def siteGraph (ω : SiteConfig) : SimpleGraph Vertex where
  Adj := SiteOpen ω
  symm := ⟨fun _ _ h => ⟨let ⟨i, hi⟩ := h.1; ⟨i, hi.symm⟩, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => not_nn_self x h.1⟩

theorem bond_paths {ω : BondConfig} (hω : ω ∈ bondInfiniteAt 0) (n : ℕ) :
    ∃ ds : Fin n → Dir, ω ∈ BE ds := by
  obtain ⟨y, hyc, hyb⟩ := Set.Infinite.exists_notMem_finset hω (box n)
  have hr : (bondGraph ω).Reachable 0 y := ((bondGraph ω).reachable_iff_reflTransGen 0 y).mpr hyc
  obtain ⟨W⟩ := hr
  obtain ⟨P, hP, hlen⟩ := long_path (bondGraph ω)
    (fun u w h => let ⟨d, hd, _⟩ := bondOpen_dir h; ⟨d, hd⟩) hyb W
  obtain ⟨ds, hpos, hQ⟩ := exists_ds (bondGraph ω) (fun u d => ω (bondOf u d) = true)
    (fun u w h => bondOpen_dir h) P n hlen
  refine ⟨ds, fun j k hj hk hjk => ?_, hQ⟩
  rw [hpos j hj, hpos k hk] at hjk
  exact hP.getVert_injOn (by simp; omega) (by simp; omega) hjk

theorem site_paths {ω : SiteConfig} (hω : ω ∈ siteInfiniteAt 0) (n : ℕ) :
    ∃ ds : Fin n → Dir, ω ∈ SE ds := by
  obtain ⟨y, hyc, hyb⟩ := Set.Infinite.exists_notMem_finset hω (box n)
  have hr : (siteGraph ω).Reachable 0 y := ((siteGraph ω).reachable_iff_reflTransGen 0 y).mpr hyc.2
  obtain ⟨W⟩ := hr
  obtain ⟨P, hP, hlen⟩ := long_path (siteGraph ω) (fun u w h => nn_dir h.1) hyb W
  obtain ⟨ds, hpos, -⟩ := exists_ds (siteGraph ω) (fun _ _ => True)
    (fun u w h => let ⟨d, hd⟩ := nn_dir h.1; ⟨d, hd, trivial⟩) P n hlen
  refine ⟨ds, fun j k hj hk hjk => ?_, fun k => ?_⟩
  · rw [hpos j hj, hpos k hk] at hjk
    exact hP.getVert_injOn (by simp; omega) (by simp; omega) hjk
  · rw [hpos (k + 1) (by omega)]
    exact (P.adj_getVert_succ (i := k) (by omega)).2.2

/-! ### The Peierls bounds and the lower bounds on the critical values -/

theorem card_dirs (n : ℕ) : Fintype.card (Fin n → Dir) = 6 ^ n := by
  simp [Fintype.card_prod]

theorem bond_theta_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (bondLaw p).real (bondInfiniteAt 0) ≤ (6 * p) ^ n := by
  have hsub : bondInfiniteAt 0 ⊆ ⋃ ds : Fin n → Dir, BE ds := by
    intro ω hω
    obtain ⟨ds, h⟩ := bond_paths hω n
    exact Set.mem_iUnion.mpr ⟨ds, h⟩
  have : IsProbabilityMeasure (bondLaw p) := by unfold bondLaw; infer_instance
  calc (bondLaw p).real (bondInfiniteAt 0) ≤ (bondLaw p).real (⋃ ds : Fin n → Dir, BE ds) :=
        measureReal_mono hsub
    _ ≤ ∑ ds : Fin n → Dir, (bondLaw p).real (BE ds) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ds : Fin n → Dir, p ^ n := Finset.sum_le_sum fun ds _ => BE_le hp ds
    _ = (6 * p) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, card_dirs, nsmul_eq_mul, mul_pow]; norm_cast

theorem site_theta_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (siteLaw p).real (siteInfiniteAt 0) ≤ (6 * p) ^ n := by
  have hsub : siteInfiniteAt 0 ⊆ ⋃ ds : Fin n → Dir, SE ds := by
    intro ω hω
    obtain ⟨ds, h⟩ := site_paths hω n
    exact Set.mem_iUnion.mpr ⟨ds, h⟩
  have : IsProbabilityMeasure (siteLaw p) := by unfold siteLaw; infer_instance
  calc (siteLaw p).real (siteInfiniteAt 0) ≤ (siteLaw p).real (⋃ ds : Fin n → Dir, SE ds) :=
        measureReal_mono hsub
    _ ≤ ∑ ds : Fin n → Dir, (siteLaw p).real (SE ds) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ds : Fin n → Dir, p ^ n := Finset.sum_le_sum fun ds _ => SE_le hp ds
    _ = (6 * p) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, card_dirs, nsmul_eq_mul, mul_pow]; norm_cast

theorem bond_theta_zero {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h6 : p < 1 / 6) :
    bondLaw p (bondInfiniteAt 0) = 0 := by
  have : IsProbabilityMeasure (bondLaw p) := by unfold bondLaw; infer_instance
  have hlim : Tendsto (fun n : ℕ => (6 * p) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hp.1]) (by linarith)
  have hle : (bondLaw p).real (bondInfiniteAt 0) ≤ 0 := ge_of_tendsto' hlim (bond_theta_le hp)
  exact (measureReal_eq_zero_iff).mp (le_antisymm hle measureReal_nonneg)

theorem site_theta_zero {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h6 : p < 1 / 6) :
    siteLaw p (siteInfiniteAt 0) = 0 := by
  have : IsProbabilityMeasure (siteLaw p) := by unfold siteLaw; infer_instance
  have hlim : Tendsto (fun n : ℕ => (6 * p) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hp.1]) (by linarith)
  have hle : (siteLaw p).real (siteInfiniteAt 0) ≤ 0 := ge_of_tendsto' hlim (site_theta_le hp)
  exact (measureReal_eq_zero_iff).mp (le_antisymm hle measureReal_nonneg)

/-- Needed only to know the defining set is nonempty (`p = 1` percolates: the ray along axis 0). -/
def ray (n : ℕ) : Vertex := fun j => if j = 0 then (n : ℤ) else 0

theorem ray_succ (n : ℕ) : ray (n + 1) = step (ray n) 0 := by
  funext j; by_cases hj : j = 0
  · subst hj; simp [ray, step]
  · simp [ray, step, hj, Ne.symm hj]

theorem ray_injective : Function.Injective ray := by
  intro n m h
  have := congrFun h 0
  simpa [ray] using this

theorem ray_zero : ray 0 = 0 := by funext j; simp [ray]

theorem one_mem_bond : (1 : ℝ) ∈ {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < bondLaw p (bondInfiniteAt 0)} := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  have h1 : parameter 1 = 1 := Subtype.ext (by simp [parameter])
  have hmem : (fun _ => true : BondConfig) ∈ bondInfiniteAt 0 := by
    apply (Set.infinite_range_of_injective ray_injective).mono
    rintro y ⟨n, rfl⟩
    induction n with
    | zero => rw [ray_zero]; exact .refl
    | succ n ih => exact Relation.ReflTransGen.tail ih (Or.inl ⟨0, ray_succ n, rfl⟩)
  have hle : Measure.dirac (fun _ => true : BondConfig) {fun _ => true} ≤ bondLaw 1 (bondInfiniteAt 0) := by
    simp only [bondLaw, h1, bernoulliMeasure_one, Measure.infinitePi_dirac]
    exact measure_mono (Set.singleton_subset_iff.mpr hmem)
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hle
  exact one_pos.trans_le hle

theorem one_mem_site : (1 : ℝ) ∈ {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < siteLaw p (siteInfiniteAt 0)} := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  have h1 : parameter 1 = 1 := Subtype.ext (by simp [parameter])
  have hmem : (fun _ => true : SiteConfig) ∈ siteInfiniteAt 0 := by
    apply (Set.infinite_range_of_injective ray_injective).mono
    rintro y ⟨n, rfl⟩
    refine ⟨rfl, ?_⟩
    induction n with
    | zero => rw [ray_zero]
    | succ n ih => exact Relation.ReflTransGen.tail ih ⟨⟨0, Or.inl (ray_succ n)⟩, rfl, rfl⟩
  have hle : Measure.dirac (fun _ => true : SiteConfig) {fun _ => true} ≤ siteLaw 1 (siteInfiniteAt 0) := by
    simp only [siteLaw, h1, bernoulliMeasure_one, Measure.infinitePi_dirac]
    exact measure_mono (Set.singleton_subset_iff.mpr hmem)
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hle
  exact one_pos.trans_le hle

/-- **`bondCritical ≥ 1/6`**: in particular `bondCritical ≠ 0`. -/
theorem bondCritical_ge : (1 / 6 : ℝ) ≤ bondCritical := by
  apply le_csInf ⟨1, one_mem_bond⟩
  rintro p ⟨hp, hpos⟩
  by_contra h
  exact (ne_of_gt hpos) (bond_theta_zero hp (lt_of_not_ge h))

/-- **`siteCritical ≥ 1/6`**: in particular `siteCritical ≠ 0`. -/
theorem siteCritical_ge : (1 / 6 : ℝ) ≤ siteCritical := by
  apply le_csInf ⟨1, one_mem_site⟩
  rintro p ⟨hp, hpos⟩
  by_contra h
  exact (ne_of_gt hpos) (site_theta_zero hp (lt_of_not_ge h))

theorem bondCritical_pos : 0 < bondCritical := lt_of_lt_of_le (by norm_num) bondCritical_ge
theorem siteCritical_pos : 0 < siteCritical := lt_of_lt_of_le (by norm_num) siteCritical_ge

end CriticalZ3

end R5Peierls

#print axioms R5Peierls.CriticalZ3.bondCritical_ge
#print axioms R5Peierls.CriticalZ3.siteCritical_ge
