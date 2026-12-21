import Mathlib

/-!
R6 probe (non-vacuity) for `ComparatorChallenges/BenjaminiSchramm.lean` and
`ComparatorChallenges/CayleyPercolation.lean`. Mathlib only.

The graph-class and group-class definitions are copied verbatim (BenjaminiSchramm.lean lines
12–33 and 202–208; CayleyPercolation.lean lines 57–66, in a separate namespace `CP` because the
two files use the same names). We then show that the free group on two generators with
`S2 = {a, b, a⁻¹, b⁻¹}` meets every hypothesis of `full_main`, `critical_laws`, `cayley_main`
and `arbitrary_cayley` (in particular `1 ≤ hV`), that `0 < hV G` already forces `Infinite V`,
and that the two files' Cayley graphs have the same edge set.
-/

namespace R6Probe

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Verbatim copies -/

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

end Percolation

namespace Percolation.BenjaminiSchramm
universe u
variable {Λ : Type u} [Group Λ]
attribute [local instance] Classical.decEq

abbrev CayleyEdge (S : Finset Λ) := (SimpleGraph.mulCayley (S : Set Λ)).edgeSet

def cayleyBond (S : Finset Λ) : BondGraph Λ (CayleyEdge S) := Subtype.val

def FolnerAmenable (Λ : Type u) [Group Λ] : Prop :=
  ∀ K : Finset Λ, ∀ ε : ℝ, 0 < ε → ∃ A : Finset Λ, A.Nonempty ∧
    ∀ k ∈ K, (((A.image (fun x => x * k)) \ A).card : ℝ) < ε * A.card

end Percolation.BenjaminiSchramm

namespace CP
universe u

noncomputable def AmenableGroup (Λ : Type u) [Group Λ] : Prop := by
  classical
  exact ∀ K : Finset Λ, ∀ ε : ℝ, 0 < ε → ∃ A : Finset Λ, A.Nonempty ∧
    ∀ g ∈ K, (((A.image (fun x => x * g)) \ A).card : ℝ) < ε * A.card

def CayleyEdge {Λ : Type u} [Group Λ] (S : Finset Λ) :=
  {e : Sym2 Λ // ∃ x : Λ, ∃ s ∈ S, e = s(x, x * s)}

def cayleyGraph {Λ : Type u} [Group Λ] (S : Finset Λ) :
    Percolation.BondGraph Λ (CayleyEdge S) := Subtype.val

end CP

/-! ### General facts about the definitions -/

namespace Percolation
universe u v
variable {V : Type u} {E : Type v}

lemma hV_bddBelow (G : BondGraph V E) :
    BddBelow {r : ℝ | ∃ A : Finset V, A.Nonempty ∧
      r = (vertexBoundary G A).ncard / (A.card : ℝ)} :=
  ⟨0, by rintro r ⟨A, _, rfl⟩; positivity⟩

/-- `0 < hV G` already forces `V` to be infinite (so `[Infinite V]` in the challenge is redundant,
and the `sInf ∅ = 0` convention cannot make `hV` positive). -/
theorem infinite_of_hV_pos (G : BondGraph V E) (h : 0 < hV G) : Infinite V := by
  by_contra hinf
  have hfin : Finite V := not_infinite_iff_finite.mp hinf
  have : Fintype V := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hV0 | ⟨⟨v⟩⟩
  · have hempty : {r : ℝ | ∃ A : Finset V, A.Nonempty ∧
        r = (vertexBoundary G A).ncard / (A.card : ℝ)} = ∅ := by
      ext r
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A hA
      obtain ⟨a, _⟩ := hA
      exact (IsEmpty.false a).elim
    have : hV G = 0 := by rw [hV, hempty, Real.sInf_empty]
    linarith
  · have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ A : Finset V, A.Nonempty ∧
        r = (vertexBoundary G A).ncard / (A.card : ℝ)} := by
      refine ⟨Finset.univ, ⟨v, Finset.mem_univ v⟩, ?_⟩
      have : vertexBoundary G Finset.univ = ∅ := by
        ext y; simp [vertexBoundary]
      simp [this]
    have : hV G ≤ 0 := csInf_le (hV_bddBelow G) hmem
    linarith

lemma rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

lemma adj_symm (G : BondGraph V E) {x y : V} (h : Adj G x y) : Adj G y x := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.trans Sym2.eq_swap⟩

end Percolation

/-! ### Cayley graphs, general group -/

namespace Percolation.BenjaminiSchramm
universe u
variable {Λ : Type u} [Group Λ]

lemma adj_cayleyBond_iff (S : Finset Λ) (x y : Λ) :
    Adj (cayleyBond S) x y ↔ (SimpleGraph.mulCayley (S : Set Λ)).Adj x y := by
  constructor
  · rintro ⟨e, he⟩
    have hp := e.property
    change e.val = s(x, y) at he
    rw [he, SimpleGraph.mem_edgeSet] at hp
    exact hp
  · intro h
    exact ⟨⟨s(x, y), (SimpleGraph.mem_edgeSet _).2 h⟩, rfl⟩

lemma adj_cayleyBond_mul (S : Finset Λ) {g : Λ} (hg : g ∈ S) (hg1 : g ≠ 1) (x : Λ) :
    Adj (cayleyBond S) x (x * g) := by
  rw [adj_cayleyBond_iff, SimpleGraph.mulCayley_adj']
  refine ⟨fun h => hg1 ?_, g, by simpa using hg, Or.inl rfl⟩
  simpa using h.symm

theorem cayleyBond_connected (S : Finset Λ) (hgen : Subgroup.closure (S : Set Λ) = ⊤) :
    Connected (cayleyBond S) := by
  have key : ∀ g : Λ, ∀ x, Relation.ReflTransGen (Adj (cayleyBond S)) x (x * g) := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set Λ) := by rw [hgen]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
        intro x
        by_cases hg1 : g = 1
        · subst hg1; rw [mul_one]
        · exact Relation.ReflTransGen.single (adj_cayleyBond_mul S hg hg1 x)
    | one => intro x; rw [mul_one]
    | mul g h _ _ ihg ihh =>
        intro x
        exact (ihg x).trans (by simpa [mul_assoc] using ihh (x * g))
    | inv g _ ihg =>
        intro x
        have := ihg (x * g⁻¹)
        rw [inv_mul_cancel_right] at this
        exact rtg_symm (fun a b => adj_symm _) this
  intro x y
  simpa using key (x⁻¹ * y) x

theorem cayleyBond_locallyFinite (S : Finset Λ) : LocallyFinite (cayleyBond S) := by
  classical
  intro x
  let T : Finset (Sym2 Λ) :=
    ((S.image (fun g => x * g)) ∪ (S.image (fun g => x * g⁻¹))).image (fun y => s(x, y))
  have hT : ((Subtype.val : CayleyEdge S → Sym2 Λ) ⁻¹' (T : Set (Sym2 Λ))).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn T.finite_toSet
  refine hT.subset ?_
  rintro ⟨z, hz⟩ hxz
  change x ∈ z at hxz
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxz
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.mulCayley_adj'] at hz
  obtain ⟨_, g, hg, h | h⟩ := hz
  · simp only [Set.mem_preimage, Finset.coe_image, Finset.coe_union, T]
    exact ⟨y, Or.inl ⟨g, hg, h⟩, rfl⟩
  · simp only [Set.mem_preimage, Finset.coe_image, Finset.coe_union, T]
    refine ⟨y, Or.inr ⟨g, hg, ?_⟩, rfl⟩
    simp [h]

theorem cayleyBond_quasiTransitive (S : Finset Λ) : QuasiTransitive (cayleyBond S) := by
  refine ⟨{1}, fun x => ⟨1, Finset.mem_singleton_self 1, ?_⟩⟩
  let φ : SimpleGraph.mulCayley (S : Set Λ) ≃g SimpleGraph.mulCayley (S : Set Λ) :=
    { toEquiv := Equiv.mulLeft x
      map_rel_iff' := by
        intro a b
        simp only [Equiv.coe_mulLeft]
        exact SimpleGraph.mulCayley_adj_mul_iff_right }
  refine ⟨Equiv.mulLeft x, φ.mapEdgeSet, fun e => rfl, ?_⟩
  simp

/-- Over a symmetric generating set the vertex boundary is covered by the right-translate
differences used in `FolnerAmenable`. -/
lemma ncard_boundary_le_sum [DecidableEq Λ] (S : Finset Λ) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (A : Finset Λ) :
    (vertexBoundary (cayleyBond S) A).ncard ≤
      ∑ s ∈ S, ((A.image (fun x => x * s)) \ A).card := by
  have hsub : vertexBoundary (cayleyBond S) A ⊆
      ↑(S.biUnion (fun s => (A.image (fun x => x * s)) \ A)) := by
    rintro y ⟨hyA, x, hxA, hxy⟩
    rw [adj_cayleyBond_iff, SimpleGraph.mulCayley_adj'] at hxy
    obtain ⟨_, g, hg, h | h⟩ := hxy
    · simp only [Finset.coe_biUnion, Finset.coe_sdiff, Finset.coe_image, Set.mem_iUnion,
        Set.mem_diff, Set.mem_image, Finset.mem_coe]
      exact ⟨g, hg, ⟨x, hxA, h⟩, hyA⟩
    · simp only [Finset.coe_biUnion, Finset.coe_sdiff, Finset.coe_image, Set.mem_iUnion,
        Set.mem_diff, Set.mem_image, Finset.mem_coe]
      refine ⟨g⁻¹, hsym g hg, ⟨x, hxA, ?_⟩, hyA⟩
      rw [h, mul_inv_cancel_right]
  calc (vertexBoundary (cayleyBond S) A).ncard
      ≤ (↑(S.biUnion (fun s => (A.image (fun x => x * s)) \ A)) : Set Λ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (S.biUnion (fun s => (A.image (fun x => x * s)) \ A)).card := Set.ncard_coe_finset _
    _ ≤ ∑ s ∈ S, ((A.image (fun x => x * s)) \ A).card := Finset.card_biUnion_le

lemma folnerAmenable_iff [DecidableEq Λ] :
    FolnerAmenable Λ ↔ ∀ K : Finset Λ, ∀ ε : ℝ, 0 < ε → ∃ A : Finset Λ, A.Nonempty ∧
      ∀ k ∈ K, (((A.image (fun x => x * k)) \ A).card : ℝ) < ε * A.card := by
  unfold FolnerAmenable
  convert Iff.rfl

/-- The CayleyPercolation amenability predicate is the same as `FolnerAmenable`. -/
lemma cp_amenable_iff : CP.AmenableGroup Λ ↔ FolnerAmenable Λ := by
  classical
  rw [folnerAmenable_iff]
  unfold CP.AmenableGroup
  convert Iff.rfl

/-- Sanity: `FolnerAmenable` is not trivially false (every finite group satisfies it), so
`¬ FolnerAmenable Λ` is a real hypothesis. -/
theorem folnerAmenable_of_finite [Finite Λ] : FolnerAmenable Λ := by
  classical
  have := Fintype.ofFinite Λ
  rw [folnerAmenable_iff]
  intro K ε hε
  refine ⟨Finset.univ, Finset.univ_nonempty, fun k _ => ?_⟩
  have h0 : (Finset.univ.image (fun x => x * k)) \ Finset.univ = (∅ : Finset Λ) :=
    Finset.sdiff_eq_empty_iff_subset.2 (Finset.subset_univ _)
  rw [h0, Finset.card_empty, Nat.cast_zero]
  exact mul_pos hε (by exact_mod_cast (Finset.univ_nonempty (α := Λ)).card_pos)

/-- The two challenge files' Cayley graphs have the same edge set (given `1 ∉ S`). -/
theorem cp_edges_eq (S : Finset Λ) (h1 : (1 : Λ) ∉ S) :
    {e : Sym2 Λ | ∃ x : Λ, ∃ s ∈ S, e = s(x, x * s)} =
      (SimpleGraph.mulCayley (S : Set Λ)).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Set.mem_setOf_eq, SimpleGraph.mem_edgeSet, SimpleGraph.mulCayley_adj']
    constructor
    · rintro ⟨x, s, hs, h⟩
      have hs1 : s ≠ 1 := fun h' => h1 (h' ▸ hs)
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h' => hs1 (by simpa using h'.symm), s, by simpa using hs, Or.inl rfl⟩
      · exact ⟨fun h' => hs1 (by simpa using h'), s, by simpa using hs, Or.inr rfl⟩
    · rintro ⟨_, g, hg, h | h⟩
      · exact ⟨u, g, by simpa using hg, by rw [h]⟩
      · exact ⟨v, g, by simpa using hg, by rw [h, Sym2.eq_swap]⟩

end Percolation.BenjaminiSchramm

/-! ### The free group on two generators -/

namespace Percolation.BenjaminiSchramm

abbrev F2 := FreeGroup (Fin 2)

def letter (j : Fin 2) (b : Bool) : F2 := FreeGroup.mk [(j, b)]

def S2 : Finset F2 := {letter 0 true, letter 1 true, letter 0 false, letter 1 false}

lemma toWord_letter (j : Fin 2) (b : Bool) : (letter j b).toWord = [(j, b)] := by
  rw [letter, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]

lemma letter_mem (j : Fin 2) (b : Bool) : letter j b ∈ S2 := by
  fin_cases j <;> cases b <;> simp [S2]

lemma letter_ne_one (j : Fin 2) (b : Bool) : letter j b ≠ 1 := by
  intro h
  have := congrArg FreeGroup.toWord h
  rw [toWord_letter, FreeGroup.toWord_one] at this
  exact List.cons_ne_nil _ _ this

lemma letter_inv (j : Fin 2) (b : Bool) : (letter j b)⁻¹ = letter j (!b) := by
  rw [letter, letter, FreeGroup.inv_mk]
  simp [FreeGroup.invRev]

theorem S2_symm : ∀ s ∈ S2, s⁻¹ ∈ S2 := by
  intro s hs
  simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> rw [letter_inv] <;> exact letter_mem _ _

theorem one_not_mem_S2 : (1 : F2) ∉ S2 := by
  intro h
  simp only [S2, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h <;> exact letter_ne_one _ _ h.symm

theorem S2_generates : Subgroup.closure (S2 : Set F2) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← FreeGroup.closure_range_of (Fin 2)]
  apply Subgroup.closure_mono
  rintro _ ⟨j, rfl⟩
  exact letter_mem j true

/-- Parent: delete the last letter of the reduced word. -/
def par (w : F2) : F2 := FreeGroup.mk w.toWord.dropLast

/-- The sign of the last letter (default `true` at the identity). -/
def cb (w : F2) : Bool := ((w.toWord.getLast?).map Prod.snd).getD true

def child (w : F2) (j : Fin 2) : F2 := w * letter j (cb w)

lemma toWord_child (w : F2) (j : Fin 2) :
    (child w j).toWord = w.toWord.concat (j, cb w) := by
  rw [child, letter, FreeGroup.toWord_mul_mk_eq, if_neg]
  intro h
  rcases hl : w.toWord.getLast? with _ | ⟨i, b⟩
  · rw [hl] at h; simp at h
  · have hcb : cb w = b := by simp [cb, hl]
    rw [hl, hcb] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Bool.not_ne_self b h.2.symm

lemma par_child (w : F2) (j : Fin 2) : par (child w j) = w := by
  rw [par, toWord_child, List.concat_eq_append, List.dropLast_concat, FreeGroup.mk_toWord]

lemma child_inj {w w' : F2} {j j' : Fin 2} (h : child w j = child w' j') : w = w' ∧ j = j' := by
  have hw : w = w' := by rw [← par_child w j, h, par_child]
  subst hw
  refine ⟨rfl, ?_⟩
  have h2 : letter j (cb w) = letter j' (cb w) := mul_left_cancel h
  have := congrArg FreeGroup.toWord h2
  rw [toWord_letter, toWord_letter] at this
  simpa using this

lemma adj_child (w : F2) (j : Fin 2) : Adj (cayleyBond S2) w (child w j) :=
  adj_cayleyBond_mul S2 (letter_mem j (cb w)) (letter_ne_one j (cb w)) w

/-- Every nonempty finite `A ⊆ F₂` has at least `|A|` boundary vertices. -/
theorem card_le_ncard_boundary (A : Finset F2) :
    A.card ≤ (vertexBoundary (cayleyBond S2) A).ncard := by
  classical
  let B : Finset F2 := (A ×ˢ (Finset.univ : Finset (Fin 2))).image (fun p => child p.1 p.2)
  have hB : B.card = 2 * A.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      mul_comm]
    rintro ⟨w, j⟩ _ ⟨w', j'⟩ _ h
    obtain ⟨rfl, rfl⟩ := child_inj h
    rfl
  have hsub : ((B \ A : Finset F2) : Set F2) ⊆ vertexBoundary (cayleyBond S2) A := by
    intro y hy
    simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe, B, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, and_true] at hy
    obtain ⟨⟨⟨w, j⟩, hw, rfl⟩, hyA⟩ := hy
    exact ⟨hyA, w, hw, adj_child w j⟩
  have hfin : (vertexBoundary (cayleyBond S2) A).Finite := by
    refine (((A ×ˢ S2).image (fun p => p.1 * p.2) ∪
      (A ×ˢ S2).image (fun p => p.1 * p.2⁻¹)) : Finset F2).finite_toSet.subset ?_
    rintro y ⟨_, x, hx, hxy⟩
    rw [adj_cayleyBond_iff, SimpleGraph.mulCayley_adj'] at hxy
    obtain ⟨_, g, hg, h | h⟩ := hxy
    · simp only [Finset.coe_union, Finset.coe_image, Finset.coe_product, Set.mem_union,
        Set.mem_image, Set.mem_prod, Finset.mem_coe, Prod.exists]
      exact Or.inl ⟨x, g, ⟨hx, hg⟩, h⟩
    · simp only [Finset.coe_union, Finset.coe_image, Finset.coe_product, Set.mem_union,
        Set.mem_image, Set.mem_prod, Finset.mem_coe, Prod.exists]
      refine Or.inr ⟨x, g, ⟨hx, hg⟩, ?_⟩
      rw [h, mul_inv_cancel_right]
  have h1 : B.card - A.card ≤ (B \ A).card := Finset.le_card_sdiff A B
  have h2 : (B \ A).card ≤ (vertexBoundary (cayleyBond S2) A).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfin
  omega

/-- Nonamenability in the challenge's sense: `hV ≥ 1` for the 4-regular tree. -/
theorem one_le_hV : 1 ≤ hV (cayleyBond S2) := by
  refine le_csInf ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [le_div_iff₀ hpos, one_mul]
  exact_mod_cast card_le_ncard_boundary A

theorem not_folnerAmenable_F2 : ¬ FolnerAmenable F2 := by
  classical
  intro h
  obtain ⟨A, hA, hk⟩ := (folnerAmenable_iff).1 h S2 (1 / 4) (by norm_num)
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hcard : (S2.card : ℝ) ≤ 4 := by exact_mod_cast Finset.card_le_four
  have hS2 : S2.Nonempty := ⟨_, letter_mem 0 true⟩
  have hlt : (∑ s ∈ S2, (((A.image (fun x => x * s)) \ A).card : ℝ)) <
      ∑ _s ∈ S2, (1 / 4 : ℝ) * A.card :=
    Finset.sum_lt_sum_of_nonempty hS2 hk
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hle : (A.card : ℝ) ≤ ∑ s ∈ S2, (((A.image (fun x => x * s)) \ A).card : ℝ) := by
    have := (card_le_ncard_boundary A).trans (ncard_boundary_le_sum S2 S2_symm A)
    exact_mod_cast this
  nlinarith

/-! ### Non-vacuity of all four challenge theorems -/

/-- Hypotheses of `full_main` and `critical_laws` hold for the Cayley graph of `F₂`. -/
theorem fullMain_hyps :
    Infinite F2 ∧ Connected (cayleyBond S2) ∧ LocallyFinite (cayleyBond S2) ∧
      QuasiTransitive (cayleyBond S2) ∧ 0 < hV (cayleyBond S2) :=
  ⟨infinite_of_hV_pos _ (lt_of_lt_of_le one_pos one_le_hV),
    cayleyBond_connected S2 S2_generates, cayleyBond_locallyFinite S2,
    cayleyBond_quasiTransitive S2, lt_of_lt_of_le one_pos one_le_hV⟩

/-- Hypotheses of `cayley_main` hold for `(F₂, S2)`. -/
theorem cayleyMain_hyps :
    (∀ s ∈ S2, s⁻¹ ∈ S2) ∧ (1 : F2) ∉ S2 ∧ Subgroup.closure (S2 : Set F2) = ⊤ ∧
      ¬ FolnerAmenable F2 :=
  ⟨S2_symm, one_not_mem_S2, S2_generates, not_folnerAmenable_F2⟩

/-- Hypotheses of `arbitrary_cayley` hold for `(F₂, S2)`. -/
theorem arbitraryCayley_hyps :
    Group.FG F2 ∧ ¬ CP.AmenableGroup F2 ∧ (∀ s ∈ S2, s⁻¹ ∈ S2) ∧
      Subgroup.closure (S2 : Set F2) = ⊤ ∧ (1 : F2) ∉ S2 :=
  ⟨inferInstance, fun h => not_folnerAmenable_F2 (cp_amenable_iff.mp h), S2_symm,
    S2_generates, one_not_mem_S2⟩

end Percolation.BenjaminiSchramm

end R6Probe

#print axioms R6Probe.Percolation.infinite_of_hV_pos
#print axioms R6Probe.Percolation.BenjaminiSchramm.cp_amenable_iff
#print axioms R6Probe.Percolation.BenjaminiSchramm.cp_edges_eq
#print axioms R6Probe.Percolation.BenjaminiSchramm.fullMain_hyps
#print axioms R6Probe.Percolation.BenjaminiSchramm.cayleyMain_hyps
#print axioms R6Probe.Percolation.BenjaminiSchramm.arbitraryCayley_hyps
#print axioms R6Probe.Percolation.BenjaminiSchramm.folnerAmenable_of_finite
