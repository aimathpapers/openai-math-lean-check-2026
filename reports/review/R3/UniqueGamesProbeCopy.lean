-- VERBATIM COPY of the challenge definitions (lines 1-224 of ComparatorChallenges/UniqueGamesTheorem.lean),
-- used only because the compiled challenge module was not yet available. The `sorry`
-- theorem is omitted. The probes below are identical to those in UniqueGamesProbe.lean.
import Mathlib

namespace OAI

namespace UniqueGamesTheorem.Foundations.Target

/-- Finite forward and inverse tables make totality and invertibility explicit.
An eventual external encoding only needs to serialize the forward table. -/
structure PermutationTable (alphabet : Nat) where
  images : Vector (Fin alphabet) alphabet
  inverseImages : Vector (Fin alphabet) alphabet
  leftInverse : ∀ label : Fin alphabet, inverseImages[images[label]] = label
  rightInverse : ∀ label : Fin alphabet, images[inverseImages[label]] = label

structure Constraint (vertices alphabet : Nat) where
  source : Fin vertices
  target : Fin vertices
  permutation : PermutationTable alphabet

def Constraint.satisfied {n q : Nat} (constraint : Constraint n q)
    (labeling : Fin n → Fin q) : Bool :=
  decide (constraint.permutation.images[labeling constraint.source] = labeling constraint.target)

/-- Constraint occurrences are list entries, so repeated parallel edges retain
their multiplicity. No weights are hidden in this representation. -/
structure Instance (alphabet : Nat) where
  vertices : Nat
  constraints : List (Constraint vertices alphabet)
  nonempty : constraints ≠ []

def countSatisfied {n q : Nat} (labeling : Fin n → Fin q) :
    List (Constraint n q) → Nat
  | [] => 0
  | constraint :: rest =>
      (if constraint.satisfied labeling then 1 else 0) + countSatisfied labeling rest

end UniqueGamesTheorem.Foundations.Target

namespace UniqueGamesTheorem.BinaryFormula

open UniqueGamesTheorem.Foundations

structure Literal where
  name : Nat
  positive : Bool
  deriving DecidableEq

def Literal.eval (literal : Literal) (assignment : Nat → Bool) : Bool :=
  if literal.positive then assignment literal.name else !(assignment literal.name)

abbrev Clause := Vector Literal 3

def Clause.eval (clause : Clause) (assignment : Nat → Bool) : Bool :=
  (clause[0].eval assignment || clause[1].eval assignment) || clause[2].eval assignment

/-- An ordinary conjunction of three-slot clauses with sparse variable names.
Repeated names and repeated literals are permitted in every clause. -/
structure Formula where
  clauses : List Clause

def Formula.Satisfiable (F : Formula) : Prop :=
  ∃ assignment : Nat → Bool, ∀ clause ∈ F.clauses, clause.eval assignment = true

end UniqueGamesTheorem.BinaryFormula

namespace UniqueGamesTheorem.BinaryEncoding

open BinaryFormula

def bitsValue : List Bool → Nat
  | [] => 0
  | b :: bits => Nat.bit b (bitsValue bits)

def parseFrame : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest => do
      let (bits, trailing) ← parseFrame rest
      return (b :: bits, trailing)
  | _ => none

/-- Equality with the canonical digits rejects alternate padded encodings. -/
def parseName (input : List Bool) : Option (Nat × List Bool) := do
  let (digits, rest) ← parseFrame input
  let name := bitsValue digits
  if digits = name.bits then some (name, rest) else none

def parseLiteral : List Bool → Option (Literal × List Bool)
  | sign :: input => do
      let (name, rest) ← parseName input
      return (⟨name, sign⟩, rest)
  | [] => none

def parseClause (input : List Bool) : Option (Clause × List Bool) := do
  let (a, input) ← parseLiteral input
  let (b, input) ← parseLiteral input
  let (c, rest) ← parseLiteral input
  return (#v[a, b, c], rest)

/-- Fuel bounds the number of clause iterations, not the size of any name. -/
def parseClauses : Nat → List Bool → Option (List Clause × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: input => do
      let (clause, input) ← parseClause input
      let (clauses, rest) ← parseClauses fuel input
      return (clause :: clauses, rest)
  | _ + 1, [] => none

def decodeFormula (input : List Bool) : Option Formula := do
  let (clauses, rest) ← parseClauses (input.length + 1) input
  if rest = [] then some ⟨clauses⟩ else none

end UniqueGamesTheorem.BinaryEncoding

namespace UniqueGamesTheorem.BinaryLanguage

open UniqueGamesTheorem.Foundations

def language (input : List Bool) : Prop :=
  ∃ formula, BinaryEncoding.decodeFormula input = some formula ∧ formula.Satisfiable

end UniqueGamesTheorem.BinaryLanguage

namespace UniqueGamesTheorem.Integration.BinaryLinear

abbrev F2 := ZMod 2

abbrev Vector (n : Nat) := Fin n → F2

end UniqueGamesTheorem.Integration.BinaryLinear

namespace UniqueGamesTheorem.Integration.TranslationTarget

open UniqueGamesTheorem.Foundations
open Target

def IsTranslationInstance {q s : Nat} (coordinates : Fin q ≃ BinaryLinear.Vector s)
    (g : Instance q) : Prop :=
  ∀ constraint ∈ g.constraints, ∃ shift : BinaryLinear.Vector s,
    ∀ label : Fin q,
      coordinates (constraint.permutation.images[label]) = coordinates label + shift

end UniqueGamesTheorem.Integration.TranslationTarget

namespace UniqueGamesTheorem.Foundations.Complexity

def encodeWord (n : Nat) : List Bool := List.replicate n true ++ [false]

def encodeWords : List Nat → List Bool
  | [] => []
  | n :: ns => encodeWord n ++ encodeWords ns

end UniqueGamesTheorem.Foundations.Complexity

namespace UniqueGamesTheorem.Foundations.Complexity

open Target

def tableWords {q : Nat} (table : PermutationTable q) : List Nat :=
  table.images.toList.map Fin.val

def constraintWords {n q : Nat} (constraint : Constraint n q) : List Nat :=
  [constraint.source.val, constraint.target.val] ++ tableWords constraint.permutation

def gameWords {q : Nat} (game : Instance q) : List Nat :=
  [game.vertices, q, game.constraints.length] ++ game.constraints.flatMap constraintWords

def gameBits {q : Nat} (game : Instance q) : List Bool := encodeWords (gameWords game)

end UniqueGamesTheorem.Foundations.Complexity

namespace UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet

open Turing

/-- Every physical tape has a finite alphabet. Together with `M.kFin`, this
also makes the disjoint union of all physical tape alphabets finite. -/
def FiniteAlphabet (M : FinTM2) : Prop := ∀ k, Finite (M.Γ k)

end UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet

namespace UniqueGamesTheorem.Explicit.MachineOutputContract

open UniqueGamesTheorem.Foundations
open Target
open scoped BigOperators

/-- A canonical orientation from the false side to the true side. Injectivity
is on occurrence indices, so two distinct list entries cannot be parallel even
when their constraint tables are different. -/
structure SimpleBipartite {q : Nat} (game : Instance q) where
  side : Fin game.vertices → Bool
  sourceSide : ∀ i : Fin game.constraints.length,
    side game.constraints[i].source = false
  targetSide : ∀ i : Fin game.constraints.length,
    side game.constraints[i].target = true
  endpoints_injective : Function.Injective (fun i : Fin game.constraints.length =>
    (game.constraints[i].source, game.constraints[i].target))

/-- Every parameter, coordinate identification, program, and polynomial is
fixed before the input quantifier. The identity input encoding measures runtime
in the original raw bit length, including sparse binary variable names. -/
structure BinaryGapReduction (ε δ : ℝ) where
  alphabet : Nat
  alphabetAtLeastTwo : 2 ≤ alphabet
  dimension : Nat
  dimensionPositive : 1 ≤ dimension
  coordinates : Fin alphabet ≃ Integration.BinaryLinear.Vector dimension
  construct : List Bool → Instance alphabet
  simpleBipartite : ∀ input, SimpleBipartite (construct input)
  translations : ∀ input,
    Integration.TranslationTarget.IsTranslationInstance coordinates (construct input)
  computation : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    Complexity.gameBits construct
  finiteAlphabet : Complexity.MachineFiniteAlphabet.FiniteAlphabet computation.tm
  completeness : ∀ input, BinaryLanguage.language input →
    ∃ labeling, 1 - ε ≤
      (countSatisfied labeling (construct input).constraints : ℝ) /
        (construct input).constraints.length
  soundness : ∀ input, ¬BinaryLanguage.language input →
    ∀ labeling, (countSatisfied labeling (construct input).constraints : ℝ) /
      (construct input).constraints.length ≤ δ

end UniqueGamesTheorem.Explicit.MachineOutputContract

end OAI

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
