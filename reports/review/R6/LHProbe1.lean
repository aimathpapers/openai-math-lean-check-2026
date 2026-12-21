import Mathlib

/-! R6 statement-fidelity probes for `ListHadwiger.lean` (family 157).
Mathlib only; challenge definitions copied verbatim (ListHadwiger.lean:7-28) into a fresh
namespace. No sorry. -/

namespace R6LHProbe1

def ListColorable {V : Type} (G : SimpleGraph V) {Color : Type}
    (L : V → Finset Color) : Prop :=
  ∃ c : V → Color, (∀ v, c v ∈ L v) ∧ ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w

def Choosable {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (Color : Type) (L : V → Finset Color), (∀ v, k ≤ (L v).card) → ListColorable G L

noncomputable def listChromaticNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | Choosable G k}

def HasCliqueMinor {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V,
    (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → ∃ v ∈ B i, ∃ w ∈ B j, G.Adj v w)

noncomputable def hadwigerNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | HasCliqueMinor G t}

def MainStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    listChromaticNumber G ≤ C * hadwigerNumber G

/-! ## (L1) `listChromaticNumber` is a genuine minimum (no junk `sInf ∅ = 0`) -/

/-- Greedy: every finite graph is `|V|`-choosable, so the `sInf` is over a nonempty set. -/
theorem choosable_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    Choosable G (Fintype.card V) := by
  classical
  intro Color L hL
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun v => isEmptyElim v, fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  obtain ⟨v0⟩ := hV
  obtain ⟨col0, -⟩ : (L v0).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨v0⟩) (hL v0))
  have key : ∀ S : Finset V, ∃ c : V → Color, (∀ v ∈ S, c v ∈ L v) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => col0, by simp, by simp⟩
    | insert a S ha ih =>
      obtain ⟨c, hcL, hcadj⟩ := ih
      have hlt : (S.image c).card < (L a).card :=
        lt_of_le_of_lt Finset.card_image_le
          (lt_of_lt_of_le (Finset.card_lt_univ_of_notMem ha) (hL a))
      obtain ⟨col, hcolL, hcolS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨Function.update c a col, ?_, ?_⟩
      · intro v hv
        by_cases hva : v = a
        · subst hva; simpa using hcolL
        · rw [Function.update_of_ne hva]
          exact hcL v ((Finset.mem_insert.mp hv).resolve_left hva)
      · intro v hv w hw hvw
        have hne : v ≠ w := G.ne_of_adj hvw
        by_cases hva : v = a
        · subst hva
          have hwS : w ∈ S := (Finset.mem_insert.mp hw).resolve_left (Ne.symm hne)
          rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
          intro h
          exact hcolS (h ▸ Finset.mem_image_of_mem c hwS)
        · have hvS : v ∈ S := (Finset.mem_insert.mp hv).resolve_left hva
          by_cases hwa : w = a
          · subst hwa
            rw [Function.update_self, Function.update_of_ne hva]
            intro h
            exact hcolS (h ▸ Finset.mem_image_of_mem c hvS)
          · have hwS : w ∈ S := (Finset.mem_insert.mp hw).resolve_left hwa
            rw [Function.update_of_ne hva, Function.update_of_ne hwa]
            exact hcadj v hvS w hwS hvw
  obtain ⟨c, hcL, hcadj⟩ := key Finset.univ
  exact ⟨c, fun v => hcL v (Finset.mem_univ v),
    fun v w hvw => hcadj v (Finset.mem_univ v) w (Finset.mem_univ w) hvw⟩

theorem listChromaticNumber_le_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    listChromaticNumber G ≤ Fintype.card V :=
  Nat.sInf_le (choosable_card G)

/-- `K_m` is not `k`-choosable for `k < m` (constant lists), so `ch(K_m) = m`. -/
theorem choosable_top_ge {m k : ℕ} (h : Choosable (⊤ : SimpleGraph (Fin m)) k) : m ≤ k := by
  obtain ⟨c, -, hc⟩ := h (Fin k) (fun _ => Finset.univ) (fun _ => by simp)
  have hinj : Function.Injective c := by
    intro v w hvw
    by_contra hne
    exact hc ((SimpleGraph.top_adj v w).mpr hne) hvw
  simpa using Fintype.card_le_of_injective c hinj

theorem listChromaticNumber_top (m : ℕ) :
    listChromaticNumber (⊤ : SimpleGraph (Fin m)) = m := by
  apply le_antisymm
  · simpa using listChromaticNumber_le_card (⊤ : SimpleGraph (Fin m))
  · exact le_csInf ⟨_, choosable_card _⟩ fun k hk => choosable_top_ge hk

/-- Empty lists are allowed by `Choosable _ 0`, so `ch ≥ 1` on nonempty vertex sets. -/
theorem not_choosable_zero {V : Type} [Nonempty V] (G : SimpleGraph V) : ¬ Choosable G 0 := by
  intro h
  obtain ⟨c, hc, -⟩ := h Empty (fun _ => ∅) (fun _ => by simp)
  exact (Finset.notMem_empty _ (hc (Classical.arbitrary V)))

/-! ## (L2) `hadwigerNumber` is a genuine maximum, and the statement is the usual
"K_t-minor-free ⇒ ch ≤ C·(t−1)" form -/

theorem hasCliqueMinor_le_card {V : Type} [Fintype V] (G : SimpleGraph V) {t : ℕ}
    (h : HasCliqueMinor G t) : t ≤ Fintype.card V := by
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

theorem bddAbove_minors {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove {t : ℕ | HasCliqueMinor G t} :=
  ⟨Fintype.card V, fun _ ht => hasCliqueMinor_le_card G ht⟩

theorem hasCliqueMinor_zero {V : Type} (G : SimpleGraph V) : HasCliqueMinor G 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- Clique minors are downward closed in `t`. -/
theorem hasCliqueMinor_mono {V : Type} (G : SimpleGraph V) {s t : ℕ} (hst : s ≤ t)
    (h : HasCliqueMinor G t) : HasCliqueMinor G s := by
  obtain ⟨B, hconn, hdisj, hadj⟩ := h
  refine ⟨fun i => B (Fin.castLE hst i), fun i => hconn _, fun i j hij => hdisj _ _ ?_,
    fun i j hij => hadj _ _ ?_⟩
  · exact fun h => hij (Fin.castLE_injective hst h)
  · exact fun h => hij (Fin.castLE_injective hst h)

theorem hasCliqueMinor_hadwigerNumber {V : Type} [Fintype V] (G : SimpleGraph V) :
    HasCliqueMinor G (hadwigerNumber G) :=
  Nat.sSup_mem ⟨0, hasCliqueMinor_zero G⟩ (bddAbove_minors G)

/-- `h(G) < t` exactly when `G` has no `K_t` minor. -/
theorem hadwigerNumber_lt_iff {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    hadwigerNumber G < t ↔ ¬ HasCliqueMinor G t := by
  constructor
  · intro hlt ht
    exact absurd (le_csSup (bddAbove_minors G) ht) (not_le.mpr hlt)
  · intro hn
    by_contra hge
    exact hn (hasCliqueMinor_mono G (not_lt.mp hge) (hasCliqueMinor_hadwigerNumber G))

/-- Singleton branch sets: `h(G) ≥ 1` on nonempty vertex sets. -/
theorem hasCliqueMinor_one {V : Type} [Nonempty V] (G : SimpleGraph V) : HasCliqueMinor G 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨fun _ => {v}, fun _ => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  rw [SimpleGraph.induce_singleton_eq_top]
  have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  exact SimpleGraph.connected_top

/-- The edgeless graph has `h = 1`: the minor notion requires actual edges. -/
theorem hadwigerNumber_bot {V : Type} [Fintype V] [Nonempty V] :
    hadwigerNumber (⊥ : SimpleGraph V) = 1 := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff, hadwigerNumber_lt_iff]
    rintro ⟨B, -, -, hadj⟩
    obtain ⟨v, -, w, -, h⟩ := hadj 0 1 (by decide)
    exact h
  · exact le_csSup (bddAbove_minors _) (hasCliqueMinor_one _)

/-- `MainStatement` gives the standard formulation: `K_t`-minor-free ⇒ `ch ≤ C (t − 1)`. -/
theorem mainStatement_minorFree (hM : MainStatement) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (t : ℕ),
      ¬ HasCliqueMinor G t → listChromaticNumber G ≤ C * (t - 1) := by
  obtain ⟨C, hC, hall⟩ := hM
  refine ⟨C, hC, fun V _ _ G t ht => ?_⟩
  have hlt := (hadwigerNumber_lt_iff G t).mpr ht
  exact (hall V G).trans (Nat.mul_le_mul_left C (by omega))

/-- Conversely the standard formulation with constant `C` gives `MainStatement` with `2C`. -/
theorem minorFree_mainStatement
    (h : ∃ C : ℕ, 1 ≤ C ∧ ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (t : ℕ),
      ¬ HasCliqueMinor G t → listChromaticNumber G ≤ C * t) : MainStatement := by
  obtain ⟨C, hC, hall⟩ := h
  refine ⟨2 * C, by omega, fun V _ _ G => ?_⟩
  have hmin : ¬ HasCliqueMinor G (hadwigerNumber G + 1) :=
    (hadwigerNumber_lt_iff G _).mp (Nat.lt_succ_self _)
  have h1 : 1 ≤ hadwigerNumber G := le_csSup (bddAbove_minors G) (hasCliqueMinor_one G)
  calc listChromaticNumber G ≤ C * (hadwigerNumber G + 1) := hall V G _ hmin
    _ ≤ 2 * C * hadwigerNumber G := by nlinarith

end R6LHProbe1

#print axioms R6LHProbe1.choosable_card
#print axioms R6LHProbe1.listChromaticNumber_top
#print axioms R6LHProbe1.not_choosable_zero
#print axioms R6LHProbe1.hadwigerNumber_lt_iff
#print axioms R6LHProbe1.hadwigerNumber_bot
#print axioms R6LHProbe1.mainStatement_minorFree
#print axioms R6LHProbe1.minorFree_mainStatement
