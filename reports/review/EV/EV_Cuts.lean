import ComparatorChallenges.EffectiveVojta

/-!
# EV review: output cuts, junk solvers and composition

Tests on `ComparatorChallenges/EffectiveVojta.lean`:
* the zero polynomial cut gives exceptional set = everything, so `Solved` rejects it
  (no junk output can pass);
* the constant-one cut gives exactly the complement of the chosen patch;
* an out-of-range patch index is rejected;
* a constant ("junk") solver is `Partrec` but satisfies the specification only if no
  problem is encoded at all (so, with `coverage`, only if `Problem` is empty);
* `coverage` + `solve_correct` (taken as hypotheses) give the non-effective statement.
-/

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers

namespace EVReview

theorem poly_val_nil {K : Type} [Field K] (α : K) (n : ℕ) :
    Poly.val ([] : Poly) α n = 0 := by
  simp [Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly]

theorem poly_val_one {K : Type} [Field K] (α : K) (n : ℕ) :
    Poly.val ([([], [(1, 1)])] : Poly) α n = 1 := by
  simp [Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly, Coeff.eval]

theorem unitOpen_zero (X : Scheme.{0}) : X.unitOpen 0 = ⊥ := by
  apply TopologicalSpace.Opens.ext
  have h : {x : X | IsUnit ((0 : X.Raw) x)} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have : Nontrivial (X.Os x) := (inferInstance : Nontrivial (X.presheaf.stalk x))
    exact not_isUnit_zero
  show interior {x : X | IsUnit ((0 : X.Raw) x)} = ((⊥ : X.Opens) : Set X)
  rw [h, interior_empty, TopologicalSpace.Opens.coe_bot]

theorem unitOpen_one (X : Scheme.{0}) : X.unitOpen 1 = ⊤ := by
  apply TopologicalSpace.Opens.ext
  have h : {x : X | IsUnit ((1 : X.Raw) x)} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact isUnit_one
  show interior {x : X | IsUnit ((1 : X.Raw) x)} = ((⊤ : X.Opens) : Set X)
  rw [h, interior_univ, TopologicalSpace.Opens.coe_top]

/-- The empty polynomial code decodes to `0`; its cut is the whole space. -/
theorem exception_nil (P : Problem) (α : P.K) (p : Patch P.π) :
    P.exception α p [] = Set.univ := by
  simp [Problem.exception, Patch.outside, poly_val_nil, unitOpen_zero]

/-- The constant `1` code: the exceptional set is exactly the complement of the patch. -/
theorem exception_one (P : Problem) (α : P.K) (p : Patch P.π) :
    P.exception α p [([], [(1, 1)])] = ((p.U : Set P.X))ᶜ := by
  simp [Problem.exception, Patch.outside, poly_val_one, unitOpen_one]

/-- Junk output (zero polynomial) is never a solution. -/
theorem not_solved_nil (P : Problem) (α : P.K) (i : ℕ) (C : ℤ) :
    ¬ P.Solved α (i, []) C := by
  intro h
  obtain ⟨p, -, h⟩ := h
  exact h.2.1 (exception_nil P α p)

/-- Out-of-range patch index is never a solution. -/
theorem not_solved_out_of_range (P : Problem) (α : P.K) (e : Cut) (C : ℤ)
    (h : P.patches.length ≤ e.1) : ¬ P.Solved α e C := by
  rintro ⟨p, hp, -⟩
  simp [List.getElem?_eq_none h] at hp

set_option synthInstance.maxSize 1000

/-- A constant solver. -/
def junk : Input →. Cut × ℤ := fun _ => Part.some (((0 : ℕ), ([] : Poly)), (1 : ℤ))

/-- The computability requirement is checked against the standard `Primcodable`
instances; a constant solver passes it. -/
theorem junk_partrec : Partrec junk := Partrec.const' _

/-- The junk solver satisfies the `solve_correct` specification only if no problem
has any encoding. -/
theorem junk_spec_imp_no_encoded
    (h : ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ junk u ∧ 0 < C ∧ P.Solved α e C) :
    ∀ P : Problem, ¬ ∃ α u, P.Encoded α u := by
  rintro P ⟨α, u, hu⟩
  obtain ⟨e, C, he, -, hs⟩ := h u P α hu
  have : (e, C) = (((0 : ℕ), ([] : Poly)), (1 : ℤ)) := Part.mem_some_iff.mp he
  cases this
  exact not_solved_nil P α 0 1 hs

/-- With `coverage` (as hypothesis), the junk solver works only if `Problem` is empty. -/
theorem junk_spec_imp_empty
    (hcov : ∀ P : Problem, ∃ α u, P.Encoded α u)
    (h : ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ junk u ∧ 0 < C ∧ P.Solved α e C) :
    IsEmpty Problem :=
  ⟨fun P => junk_spec_imp_no_encoded h P (hcov P)⟩

/-- `coverage` + `solve_correct` (hypotheses) give the classical statement:
a proper closed exceptional set and a positive integer constant for every problem. -/
theorem classical_of_effective
    (hcov : ∀ P : Problem, ∃ α u, P.Encoded α u)
    (hsolve : ∃ f : Input →. Cut × ℤ, Partrec f ∧
      ∀ u (P : Problem) (α : P.K), P.Encoded α u →
        ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C)
    (P : Problem) :
    ∃ Z : Set P.X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℤ, 0 < C ∧ P.Correct Z C := by
  obtain ⟨α, u, hu⟩ := hcov P
  obtain ⟨f, -, hf⟩ := hsolve
  obtain ⟨e, C, -, hC, p, -, hZ⟩ := hf u P α hu
  exact ⟨_, hZ.1, hZ.2.1, C, hC, hZ.2.2⟩

/-- Exceptional sets of solutions always contain the complement of the chosen patch. -/
theorem solved_exception_contains_compl (P : Problem) (α : P.K) (e : Cut) (C : ℤ)
    (h : P.Solved α e C) :
    ∃ p : Patch P.π, P.patches[e.1]? = some p ∧ ((p.U : Set P.X))ᶜ ⊆ P.exception α p e.2 ∧
      P.Correct (P.exception α p e.2) C := by
  obtain ⟨p, hp, hZ⟩ := h
  refine ⟨p, hp, ?_, hZ.2.2⟩
  intro x hx hx'
  exact hx (by simpa [Patch.outside] using (inf_le_left : p.outside α e.2 ≤ p.U) hx')

/-- Basic constraints an encoding imposes (consistency with the problem's data). -/
theorem encoded_basic (P : Problem) (α : P.K) (u : Input) (h : P.Encoded α u) :
    u.1.2.length = P.patches.length ∧ 1 ≤ u.2.1 ∧ 0 < u.2.2.val ∧ u.1.2 ≠ [] := by
  obtain ⟨-, hb, he, hl⟩ := h
  refine ⟨hl.length_eq.symm, by rw [hb]; exact P.degree_pos, by rw [he]; exact P.eps_pos, ?_⟩
  obtain ⟨p, hp, -⟩ := P.nonempty
  intro hnil
  have hlen := hl.length_eq
  rw [hnil] at hlen
  have hpe : P.patches = [] := List.length_eq_zero_iff.mp hlen
  simp [hpe] at hp

end EVReview

#print axioms EVReview.exception_nil
#print axioms EVReview.exception_one
#print axioms EVReview.not_solved_nil
#print axioms EVReview.not_solved_out_of_range
#print axioms EVReview.junk_partrec
#print axioms EVReview.junk_spec_imp_no_encoded
#print axioms EVReview.junk_spec_imp_empty
#print axioms EVReview.classical_of_effective
#print axioms EVReview.solved_exception_contains_compl
#print axioms EVReview.encoded_basic
