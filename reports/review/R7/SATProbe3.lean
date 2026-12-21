import Mathlib

/-! SATProbe3: the input length of the SubexponentialSAT encoding is polynomial
in (n, m, k). Definitions are verbatim copies of
ComparatorChallenges/SubexponentialSAT.lean lines 3-81 (no OAI import). -/

namespace OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

def bitVal (b : Bool) : ℕ := if b then 1 else 0

def toNat : List Bool → ℕ
  | [] => 0
  | b :: bs => bitVal b + 2 * toNat bs

end OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

namespace OAI.Algorithms.SubexponentialSAT.SAT

universe u

abbrev Assignment (V : Type u) := V → Bool

structure Literal (V : Type u) where
  «variable» : V
  positive : Bool
  deriving DecidableEq

abbrev Clause (V : Type u) := Finset (Literal V)
abbrev CNF (V : Type u) := Finset (Clause V)

variable {V : Type u} [DecidableEq V]

def Literal.eval (a : Assignment V) (l : Literal V) : Bool :=
  a l.variable == l.positive

def Clause.eval (a : Assignment V) (C : Clause V) : Bool :=
  decide (∃ l ∈ C, l.eval a = true)

def CNF.eval (a : Assignment V) (F : CNF V) : Bool :=
  decide (∀ C ∈ F, C.eval a = true)

def WidthAtMost (k : ℕ) (F : CNF V) : Prop := ∀ C ∈ F, C.card ≤ k

section Finite

variable [Fintype V]

def satisfyingAssignments (F : CNF V) : Finset (Assignment V) :=
  Finset.univ.filter fun a => F.eval a = true

def count (F : CNF V) : ℕ := (satisfyingAssignments F).card

end Finite

end OAI.Algorithms.SubexponentialSAT.SAT

namespace OAI.Algorithms.SubexponentialSAT.Encoding

def encodeNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

def frame (bits : List Bool) : List Bool :=
  bits.foldr (fun b rest => true :: b :: rest) [false]

def encodeList {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: (frame (enc a) ++ encodeList enc as)

def literalCode {n : ℕ} (l : SAT.Literal (Fin n)) : ℕ :=
  2 * l.variable.val + if l.positive then 1 else 0

def clauseNumbers {n : ℕ} (C : SAT.Clause (Fin n)) : List ℕ :=
  (C.image literalCode).sort (· ≤ ·)

def cnfNumbers {n : ℕ} (F : SAT.CNF (Fin n)) : List (List ℕ) :=
  (F.image clauseNumbers).sort (· ≤ ·)

def encodeCNFBody {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeList (encodeList encodeNat) (cnfNumbers F)

def encodeCNF {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeNat n ++ encodeCNFBody F

def formulaBitLength {n : ℕ} (F : SAT.CNF (Fin n)) : ℕ := (encodeCNF F).length

end OAI.Algorithms.SubexponentialSAT.Encoding

namespace SATProbe3

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Encoding

theorem frame_length (bits : List Bool) :
    (frame bits).length = 2 * bits.length + 1 := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [frame, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih]; ring

theorem encodeList_length_le {α : Type*} (enc : α → List Bool) (B : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (enc a).length ≤ B) →
      (encodeList enc l).length ≤ 1 + l.length * (2 * B + 2)
  | [], _ => by simp [encodeList]
  | a :: as, h => by
    have ha := h a List.mem_cons_self
    have ih := encodeList_length_le enc B as (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [encodeList, List.length_cons, List.length_append, frame_length]
    have hm : (as.length + 1) * (2 * B + 2) = as.length * (2 * B + 2) + (2 * B + 2) := by ring
    rw [hm]
    omega

theorem literalCode_lt {n : ℕ} (l : SAT.Literal (Fin n)) : literalCode l < 2 * n := by
  have hv := l.variable.isLt
  unfold literalCode
  split <;> omega

theorem clauseNumbers_length_le {n : ℕ} (C : SAT.Clause (Fin n)) :
    (clauseNumbers C).length ≤ C.card := by
  unfold clauseNumbers
  rw [Finset.length_sort]
  exact Finset.card_image_le

theorem clauseNumbers_lt {n : ℕ} (C : SAT.Clause (Fin n)) :
    ∀ x ∈ clauseNumbers C, x < 2 * n := by
  intro x hx
  unfold clauseNumbers at hx
  rw [Finset.mem_sort] at hx
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx
  exact literalCode_lt l

/-- Code length of one clause of width at most `k`. -/
theorem clauseCode_length_le {n k : ℕ} (C : SAT.Clause (Fin n)) (hC : C.card ≤ k) :
    (encodeList encodeNat (clauseNumbers C)).length ≤ 1 + k * (4 * n + 2) := by
  have h := encodeList_length_le encodeNat (2 * n) (clauseNumbers C) (by
    intro x hx
    have := clauseNumbers_lt C x hx
    simp [encodeNat]; omega)
  have hlen := (clauseNumbers_length_le C).trans hC
  have hmul : (clauseNumbers C).length * (2 * (2 * n) + 2) ≤ k * (4 * n + 2) := by
    have : 2 * (2 * n) + 2 = 4 * n + 2 := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ hlen
  omega

theorem cnfNumbers_length_le {n : ℕ} (F : SAT.CNF (Fin n)) :
    (cnfNumbers F).length ≤ F.card := by
  unfold cnfNumbers
  rw [Finset.length_sort]
  exact Finset.card_image_le

/-- (E1) Polynomial upper bound on the input length `L = formulaBitLength F`
for a width-`k` formula on `n` declared variables with `m = F.card` clauses. -/
theorem formulaBitLength_le {n k : ℕ} (F : SAT.CNF (Fin n)) (hw : SAT.WidthAtMost k F) :
    formulaBitLength F ≤ n + 2 + F.card * (2 * (1 + k * (4 * n + 2)) + 2) := by
  have hbody := encodeList_length_le (encodeList encodeNat) (1 + k * (4 * n + 2))
    (cnfNumbers F) (by
      intro xs hxs
      unfold cnfNumbers at hxs
      rw [Finset.mem_sort] at hxs
      obtain ⟨C, hCF, rfl⟩ := Finset.mem_image.mp hxs
      exact clauseCode_length_le C (hw C hCF))
  have hmul : (cnfNumbers F).length * (2 * (1 + k * (4 * n + 2)) + 2) ≤
      F.card * (2 * (1 + k * (4 * n + 2)) + 2) :=
    Nat.mul_le_mul_right _ (cnfNumbers_length_le F)
  unfold formulaBitLength encodeCNF encodeCNFBody
  rw [List.length_append]
  simp only [encodeNat, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

/-- (E2) The input always contains the unary header: `n + 1 ≤ L`. -/
theorem le_formulaBitLength {n : ℕ} (F : SAT.CNF (Fin n)) : n + 1 ≤ formulaBitLength F := by
  unfold formulaBitLength encodeCNF
  rw [List.length_append]
  simp [encodeNat]

/-- (E3) 3-CNF instance of (E1): `L ≤ n + 2 + m (24 n + 16)`. -/
theorem formulaBitLength_le_three {n : ℕ} (F : SAT.CNF (Fin n)) (hw : SAT.WidthAtMost 3 F) :
    formulaBitLength F ≤ n + 2 + F.card * (24 * n + 16) := by
  have h := formulaBitLength_le F hw
  have : 2 * (1 + 3 * (4 * n + 2)) + 2 = 24 * n + 16 := by ring
  rw [this] at h
  exact h

end SATProbe3

#print axioms SATProbe3.encodeList_length_le
#print axioms SATProbe3.formulaBitLength_le
#print axioms SATProbe3.le_formulaBitLength
#print axioms SATProbe3.formulaBitLength_le_three
