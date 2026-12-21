import ComparatorChallenges.EffectiveZilberPink

/-! ZP sanity checks on the local definitions of
`ComparatorChallenges/EffectiveZilberPink.lean`.
No `sorry`, no `axiom`, no `native_decide`; no challenge theorem is used. -/

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.Effective
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective

namespace ZPReview

/-! ## (c1) `Computable` is Mathlib's notion on genuinely Primcodable code types -/

#synth Primcodable FormulaCode
#synth Primcodable ListCode

/-- The constant algorithm typechecks against the statement's `Computable`. -/
example : Computable (fun _ : FormulaCode => ([] : ListCode)) := Computable.const _

/-- `Computable` is not satisfied by arbitrary (classically defined) functions:
the halting decision function is not `Computable`. -/
theorem halting_not_computable :
    ¬ Computable (fun c : Nat.Partrec.Code =>
      @decide ((c.eval 0).Dom) (Classical.dec _)) := by
  intro h
  exact ComputablePred.halting_problem 0 ⟨fun _ => Classical.dec _, h⟩

/-! ## (c2) Optimality and special closure behave as in the paper -/

section
variable {S : Type} [Variety S] (special : Set S → Prop)

/-- Every irreducible `Y` is optimal in itself (the paper: `Opt(Y)` contains the
components of `Y`). So `Optimal` is never vacuous on irreducible inputs. -/
theorem self_optimal (Y : Set S) (hY : ZI Y) : Optimal special Y Y where
  irr := hY
  closed := by
    apply Set.inter_eq_right.mpr
    exact @subset_closure S (zariskiTopology S) Y
  lt W _ hW hYW := by
    exfalso
    have hWY : W ⊆ Y := by rw [← hW]; exact Set.inter_subset_right
    exact not_subset_of_ssubset hYW hWY

/-- Optima are nonempty relatively closed subsets of `Y`. -/
theorem optimal_sub (Y Z : Set S) (h : Optimal special Y Z) : Z ⊆ Y ∧ Z.Nonempty := by
  refine ⟨?_, @IsIrreducible.nonempty S (zariskiTopology S) Z h.irr⟩
  rw [← h.closed]
  exact Set.inter_subset_right

/-- The empty set has no optima. -/
theorem no_optimal_empty (Z : Set S) : ¬ Optimal special ∅ Z := by
  intro h
  obtain ⟨hs, x, hx⟩ := optimal_sub special ∅ Z h
  exact hs hx

/-- A closed special set is its own special closure. -/
theorem specialClosure_self (Z : Set S) (hs : special Z) (hc : ZC Z) :
    specialClosure special Z = Z := by
  have hz : zcl Z = Z := @IsClosed.closure_eq S (zariskiTopology S) Z hc
  apply Set.Subset.antisymm
  · exact Set.iInter_subset_of_subset Z
      (Set.iInter_subset_of_subset hs (Set.iInter_subset_of_subset hz.le subset_rfl))
  · refine Set.subset_iInter fun W => Set.subset_iInter fun _ => Set.subset_iInter fun hW => ?_
    exact (@subset_closure S (zariskiTopology S) Z).trans hW

/-- Hence closed special sets have defect zero. -/
theorem defect_special (Z : Set S) (hs : special Z) (hc : ZC Z) : defect special Z = 0 := by
  simp [defect, amplitude, specialClosure_self special Z hs hc]

/-- If nothing is special, the "special closure" is everything (so `SpecialSpec`,
which the theorems prove, is what excludes this junk value). -/
theorem specialClosure_none (Z : Set S) :
    specialClosure (fun _ : Set S => False) Z = Set.univ := by
  simp [specialClosure]

end

/-! ## (c3) The finite encoding of algebraic numbers decodes as intended -/

example : decodeRat (3, 4) = 3 / 4 := by norm_num [decodeRat]
example : decodeRat (1, 0) = 0 := by simp [decodeRat]

theorem decodeCoeff_sq : decodeCoeff [(-2, 1), (0, 1), (1, 1)] = Polynomial.X ^ 2 - 2 := by
  simp [decodeCoeff, decodeRat]
  rw [show Polynomial.C (2 : ℚ) = (2 : Polynomial ℚ) from map_ofNat _ 2]
  ring

/-- A code decodes to `r` whenever `r` is the unique real root in the interval. -/
theorem decodeAlg_eq (z : AlgCode) (r : algebraicClosure ℚ ℝ) (hr : z.describes r)
    (huniq : ∀ x : ℝ, z.describes x → x = r) : decodeAlg z = r := by
  unfold decodeAlg
  split_ifs with h
  · exact Subtype.ext (huniq _ h.exists.choose_spec)
  · exact absurd ⟨r, hr, fun y hy => Subtype.ext (huniq y hy)⟩ h

theorem sqrt2_mem : Real.sqrt 2 ∈ algebraicClosure ℚ ℝ := by
  apply mem_algebraicClosure_iff.mpr
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
  simp

/-- The code `(X² - 2, (1, 2))` decodes to `√2`. -/
theorem decodeAlg_sqrt2 :
    ((decodeAlg ([(-2, 1), (0, 1), (1, 1)], (1, 1), (2, 1)) : algebraicClosure ℚ ℝ) : ℝ) =
      Real.sqrt 2 := by
  have key : ∀ x : ℝ, AlgCode.describes ([(-2, 1), (0, 1), (1, 1)], (1, 1), (2, 1)) x ↔
      1 < x ∧ x < 2 ∧ x ^ 2 - 2 = 0 := by
    intro x
    simp only [AlgCode.describes, decodeCoeff_sq]
    simp [decodeRat, map_ofNat]
  have h := decodeAlg_eq ([(-2, 1), (0, 1), (1, 1)], (1, 1), (2, 1)) ⟨_, sqrt2_mem⟩ ?_ ?_
  · rw [h]
  · rw [key]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨?_, ?_, by simp [h2]⟩
    · show (1 : ℝ) < Real.sqrt 2
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    · show Real.sqrt 2 < 2
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
  · intro x hx
    rw [key] at hx
    obtain ⟨h1, _, h3⟩ := hx
    change x = Real.sqrt 2
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by linarith)]
    nlinarith

theorem decodeAlg_zero : decodeAlg ([(0, 1), (1, 1)], (-1, 1), (1, 1)) = 0 := by
  apply decodeAlg_eq
  · simp [AlgCode.describes, decodeCoeff, decodeRat]
  · intro x hx
    simp [AlgCode.describes, decodeCoeff, decodeRat] at hx
    simp [hx.2.2]

theorem decodeAlg_one : decodeAlg ([(-1, 1), (1, 1)], (0, 1), (2, 1)) = 1 := by
  apply decodeAlg_eq
  · simp [AlgCode.describes, decodeCoeff, decodeRat]
  · intro x hx
    simp [AlgCode.describes, decodeCoeff, decodeRat] at hx
    change x = 1
    linarith [hx.2.2]

/-- Code for the complex number `i`: real part `0`, imaginary part `1`. -/
abbrev codeI : ComplexCode :=
  (([(0, 1), (1, 1)], (-1, 1), (1, 1)), ([(-1, 1), (1, 1)], (0, 1), (2, 1)))

theorem decodeComplex_I : (decodeComplex codeI : ℂ) = Complex.I := by
  change (mkAlgComplex (decodeAlg _) (decodeAlg _) : ℂ) = _
  rw [decodeAlg_zero, decodeAlg_one]
  apply Complex.ext <;> simp [mkAlgComplex]

/-! ## (c4) Boolean combinations of equations decode as disjunctive normal form -/

example (n : ℕ) : FormulaCode.affine n [] = ∅ := by simp [FormulaCode.affine]
example (n : ℕ) : FormulaCode.affine n [[]] = Set.univ := by simp [FormulaCode.affine]
example (n : ℕ) : decode n [] = ∅ := by simp [decode, FormulaCode.affine]

/-- Code for the complex number `1`. -/
abbrev codeOne : ComplexCode :=
  (([(-1, 1), (1, 1)], (0, 1), (2, 1)), ([(0, 1), (1, 1)], (-1, 1), (1, 1)))

theorem decodeComplex_one : (decodeComplex codeOne : ℂ) = 1 := by
  change (mkAlgComplex (decodeAlg _) (decodeAlg _) : ℂ) = _
  rw [decodeAlg_zero, decodeAlg_one]
  apply Complex.ext <;> simp [mkAlgComplex]

/-- The formula `[[ (1·x₀, true) ]]` is the hyperplane `x₀ = 0`;
with `false` it is its complement. -/
theorem affine_x0 (b : Bool) :
    FormulaCode.affine 2 [[([([0], codeOne)], b)]] = {x | x 0 = 0 ↔ b = true} := by
  ext x
  have hc : algebraMap qbar ℂ (decodeComplex codeOne) = 1 := decodeComplex_one
  have hp : MvPolynomial.aeval x (decodePoly decodeComplex 2 [([0], codeOne)]) = x 0 := by
    simp [decodePoly, hc]
  simp only [FormulaCode.affine, Set.mem_ofPred_eq, List.mem_singleton, forall_eq,
    exists_eq_left, hp]

end ZPReview

#print axioms ZPReview.halting_not_computable
#print axioms ZPReview.self_optimal
#print axioms ZPReview.no_optimal_empty
#print axioms ZPReview.defect_special
#print axioms ZPReview.specialClosure_none
#print axioms ZPReview.decodeAlg_sqrt2
#print axioms ZPReview.decodeComplex_I
#print axioms ZPReview.affine_x0
