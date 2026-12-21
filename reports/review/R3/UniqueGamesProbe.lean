import ComparatorChallenges.UniqueGamesTheorem

#check @OAI.UniqueGamesTheorem.theorem11

/-! # R3 probes for `ComparatorChallenges/UniqueGamesTheorem.lean` (statement-fidelity review)

No probe uses `sorry`. -/

namespace R3UniqueGamesProbe

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target
open OAI.UniqueGamesTheorem.Explicit.MachineOutputContract

/-! ## U1. The source language is binary-encoded 3SAT: garbage and unsatisfiable formulas are
outside it, the empty formula and a satisfiable formula are inside it. -/

theorem nil_not_mem : ¬ BinaryLanguage.language [] := by
  rintro ⟨f, hf, -⟩
  have h : BinaryEncoding.decodeFormula [] = none := rfl
  rw [h] at hf
  cases hf

theorem emptyFormula_mem : BinaryLanguage.language [false] :=
  ⟨⟨[]⟩, rfl, ⟨fun _ => false, by simp⟩⟩

/-- `x0` and `¬x0`, each as a three-slot clause with all three slots equal. -/
def posClause : BinaryFormula.Clause := #v[⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩]
def negClause : BinaryFormula.Clause := #v[⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩]

/-- Encoding: `1 clause 1 clause 0`; a literal is `sign` then the name frame (`0` for name 0). -/
def unsatInput : List Bool :=
  [true, true, false, true, false, true, false,
   true, false, false, false, false, false, false,
   false]

theorem decode_unsatInput :
    BinaryEncoding.decodeFormula unsatInput = some ⟨[posClause, negClause]⟩ := by
  simp [BinaryEncoding.decodeFormula, unsatInput, BinaryEncoding.parseClauses,
    BinaryEncoding.parseClause, BinaryEncoding.parseLiteral, BinaryEncoding.parseName,
    BinaryEncoding.parseFrame, BinaryEncoding.bitsValue, Nat.zero_bits, posClause, negClause]

theorem unsatInput_not_mem : ¬ BinaryLanguage.language unsatInput := by
  rintro ⟨f, hf, a, ha⟩
  rw [decode_unsatInput] at hf
  cases hf
  have h1 := ha posClause (by simp)
  have h2 := ha negClause (by simp)
  simp only [BinaryFormula.Clause.eval, posClause, negClause, BinaryFormula.Literal.eval] at h1 h2
  cases h : a 0 <;> simp_all

/-- The single clause `x0 ∨ x0 ∨ x0` alone is satisfiable. -/
def satInput : List Bool := [true, true, false, true, false, true, false, false]

theorem satInput_mem : BinaryLanguage.language satInput := by
  refine ⟨⟨[posClause]⟩, ?_, fun _ => true, ?_⟩
  · simp [BinaryEncoding.decodeFormula, satInput, BinaryEncoding.parseClauses,
      BinaryEncoding.parseClause, BinaryEncoding.parseLiteral, BinaryEncoding.parseName,
      BinaryEncoding.parseFrame, BinaryEncoding.bitsValue, Nat.zero_bits, posClause]
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    rfl

/-! ## U2. Value is the satisfied fraction; a perfect labelling has value exactly 1, and the
target class (simple bipartite translation games) is inhabited. -/

theorem countSatisfied_le_length {n q : ℕ} (lab : Fin n → Fin q) :
    ∀ cs : List (Constraint n q), countSatisfied lab cs ≤ cs.length
  | [] => le_refl _
  | c :: cs => by
    have := countSatisfied_le_length lab cs
    simp only [countSatisfied, List.length_cons]
    split <;> omega

theorem countSatisfied_eq_length {n q : ℕ} (lab : Fin n → Fin q) :
    ∀ cs : List (Constraint n q), (∀ c ∈ cs, c.satisfied lab = true) →
      countSatisfied lab cs = cs.length
  | [], _ => rfl
  | c :: cs, h => by
    have hc := h c List.mem_cons_self
    have ih := countSatisfied_eq_length lab cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    simp only [countSatisfied, List.length_cons, hc, ↓reduceIte, ih]
    omega

theorem value_one_of_perfect {q : ℕ} (g : Instance q) (lab : Fin g.vertices → Fin q)
    (h : ∀ c ∈ g.constraints, c.satisfied lab = true) :
    (countSatisfied lab g.constraints : ℝ) / g.constraints.length = 1 := by
  rw [countSatisfied_eq_length lab _ h]
  have hne : (g.constraints.length : ℝ) ≠ 0 := by simpa using g.nonempty
  exact div_self hne

def idTable (q : ℕ) : PermutationTable q where
  images := Vector.ofFn id
  inverseImages := Vector.ofFn id
  leftInverse := by intro l; simp
  rightInverse := by intro l; simp

/-- One edge `0 → 1` with the identity constraint over `F₂¹`. -/
abbrev toyGame : Instance 2 where
  vertices := 2
  constraints := [⟨0, 1, idTable 2⟩]
  nonempty := by simp

def toySides : SimpleBipartite toyGame where
  side := fun v => decide (v.val = 1)
  sourceSide := by intro i; fin_cases i; simp
  targetSide := by intro i; fin_cases i; simp
  endpoints_injective := by
    intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    simp only [List.length_singleton] at hi hj
    omega

def toyCoordinates : Fin 2 ≃ Integration.BinaryLinear.Vector 1 :=
  (Equiv.refl (Fin 2)).trans (Equiv.funUnique (Fin 1) (ZMod 2)).symm

theorem toy_translation :
    Integration.TranslationTarget.IsTranslationInstance toyCoordinates toyGame := by
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  refine ⟨0, fun label => ?_⟩
  simp [idTable]

theorem toy_value_one :
    (countSatisfied (fun _ => (0 : Fin 2)) toyGame.constraints : ℝ) /
      toyGame.constraints.length = 1 := by
  apply value_one_of_perfect
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  simp [Constraint.satisfied, idTable]

/-! ## U3. Soundness has teeth: in every bipartite instance some labelling satisfies at least a
`1/q` fraction, so any `BinaryGapReduction ε δ` must have alphabet `q ≥ 1/δ` (here `q ≥ 3`,
since `δ < 1/2`). Soundness quantifies over all labellings, and the alphabet must grow as
`δ → 0`, exactly as in the Unique Games Conjecture. -/

def shiftLabel {n q : ℕ} (hq : 0 < q) (side : Fin n → Bool) (a : Fin q) : Fin n → Fin q :=
  fun v => if side v then a else ⟨0, hq⟩

theorem sum_count {n q : ℕ} (hq : 0 < q) (side : Fin n → Bool) :
    ∀ cs : List (Constraint n q), (∀ c ∈ cs, side c.source = false ∧ side c.target = true) →
      ∑ a : Fin q, countSatisfied (shiftLabel hq side a) cs = cs.length
  | [], _ => by simp [countSatisfied]
  | c :: cs, h => by
    have hc := h c List.mem_cons_self
    have ih := sum_count hq side cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    simp only [countSatisfied, Finset.sum_add_distrib, ih, List.length_cons]
    have hone : ∑ a : Fin q,
        (if c.satisfied (shiftLabel hq side a) = true then 1 else 0) = 1 := by
      have hsat : ∀ a : Fin q, c.satisfied (shiftLabel hq side a) =
          decide (c.permutation.images[(⟨0, hq⟩ : Fin q)] = a) := by
        intro a
        simp [Constraint.satisfied, shiftLabel, hc.1, hc.2]
      simp only [hsat, decide_eq_true_eq]
      rw [Finset.sum_ite_eq]
      simp
    rw [hone]
    omega

theorem exists_good_labeling {q : ℕ} (hq : 0 < q) (g : Instance q) (S : SimpleBipartite g) :
    ∃ lab : Fin g.vertices → Fin q,
      (1 : ℝ) / q ≤ (countSatisfied lab g.constraints : ℝ) / g.constraints.length := by
  have hside : ∀ c ∈ g.constraints, S.side c.source = false ∧ S.side c.target = true := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact ⟨S.sourceSide ⟨i, hi⟩, S.targetSide ⟨i, hi⟩⟩
  have hsum := sum_count hq S.side g.constraints hside
  set m := g.constraints.length with hm
  have hmpos : (0 : ℝ) < m := by
    have : g.constraints ≠ [] := g.nonempty
    have : 0 < g.constraints.length := List.length_pos_iff.mpr this
    exact_mod_cast this
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hsumR : ∑ a : Fin q, (countSatisfied (shiftLabel hq S.side a) g.constraints : ℝ) = m := by
    exact_mod_cast hsum
  have hle : ∑ _a : Fin q, ((m : ℝ) / q) ≤
      ∑ a : Fin q, (countSatisfied (shiftLabel hq S.side a) g.constraints : ℝ) := by
    rw [hsumR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hqpos.ne']
  obtain ⟨a, -, ha⟩ := Finset.exists_le_of_sum_le ⟨⟨0, hq⟩, Finset.mem_univ _⟩ hle
  refine ⟨shiftLabel hq S.side a, ?_⟩
  rw [le_div_iff₀ hmpos]
  calc (1 : ℝ) / q * m = m / q := by ring
    _ ≤ _ := ha

theorem reduction_forces_large_alphabet {ε δ : ℝ} (R : BinaryGapReduction ε δ) :
    1 ≤ δ * R.alphabet := by
  have hq : 0 < R.alphabet := by have := R.alphabetAtLeastTwo; omega
  obtain ⟨lab, hlab⟩ := exists_good_labeling hq (R.construct []) (R.simpleBipartite [])
  have hs := R.soundness [] nil_not_mem lab
  have h1 : (1 : ℝ) / R.alphabet ≤ δ := le_trans hlab hs
  have hqpos : (0 : ℝ) < R.alphabet := by exact_mod_cast hq
  rw [div_le_iff₀ hqpos] at h1
  linarith

/-- With `δ < 1/2` (the range in `theorem11`) the alphabet has at least three labels, so the
dimension `s` of `F₂^s` is at least 2. -/
theorem reduction_alphabet_ge_three {ε δ : ℝ} (hδ : δ < 1 / 2) (R : BinaryGapReduction ε δ) :
    3 ≤ R.alphabet := by
  have h := reduction_forces_large_alphabet R
  have h2 := R.alphabetAtLeastTwo
  by_contra hlt
  have : R.alphabet = 2 := by omega
  rw [this] at h
  push_cast at h
  linarith

end R3UniqueGamesProbe
