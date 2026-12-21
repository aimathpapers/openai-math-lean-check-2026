import ComparatorChallenges.MinimalFourTermException

/-!
# UV review: sanity checks for the four-term statement

* decoding of rational and real-algebraic codes (`decodeRat`, `decodeCoeff`, `decodeAlg`);
* the uniqueness clause demanded by `CanCompute` is satisfied by a genuine isolating
  interval and fails for a zero polynomial, an empty interval, or an interval with two roots;
* the `Computable` inside `CanCompute` is Mathlib's `_root_.Computable`;
* `Estimate` is antitone in the set, and `Smallest c` characterises `exceptional c` as the
  least closed set whose complement satisfies the estimate;
* `radical` vanishes on unit / constant tuples;
* the diagonal line `x₀ + 1 = 0` is a `Curve` (irreducible, normalised, meets `U`).
-/

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.Four

namespace UVFour

/-! ### Decoders -/

example : decodeRat (3, 4) = 3 / 4 := by norm_num [decodeRat]
example : decodeRat (5, 0) = 0 := by simp [decodeRat]

open Polynomial in
theorem decodeCoeff_sqrt2 :
    decodeCoeff [(-2, 1), (0, 1), (1, 1)] = X ^ 2 - Polynomial.C 2 := by
  simp [decodeCoeff, decodeRat]
  ring

/-- `X^2 - 2` with isolating interval `(1, 2)`. -/
def sqrt2Code : AlgCode := ([(-2, 1), (0, 1), (1, 1)], (1, 1), (2, 1))

theorem sqrt2_describes (y : ℝ) : sqrt2Code.describes y ↔ y = Real.sqrt 2 := by
  simp only [AlgCode.describes, sqrt2Code, decodeCoeff_sqrt2]
  simp only [decodeRat]
  constructor
  · rintro ⟨h1, -, h3⟩
    simp at h1 h3
    have hy : 0 ≤ y := by linarith
    have : y ^ 2 = 2 := by linarith
    rw [← this, Real.sqrt_sq hy]
  · rintro rfl
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hlt : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hgt : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    refine ⟨by simpa using hgt, by simpa using hlt, ?_⟩
    simp [h2]

theorem sqrt2_mem : Real.sqrt 2 ∈ algebraicClosure ℚ ℝ := by
  apply mem_algebraicClosure_iff.mpr
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  · simp [Real.sq_sqrt]

theorem decodeAlg_sqrt2 : (decodeAlg sqrt2Code : ℝ) = Real.sqrt 2 := by
  have hex : ∃! x : algebraicClosure ℚ ℝ, sqrt2Code.describes x := by
    refine ⟨⟨Real.sqrt 2, sqrt2_mem⟩, (sqrt2_describes _).mpr rfl, ?_⟩
    intro z hz
    exact Subtype.ext ((sqrt2_describes _).mp hz)
  unfold decodeAlg
  rw [dif_pos hex]
  exact (sqrt2_describes _).mp hex.exists.choose_spec

/-- The clause required for every coefficient code by `CanCompute` holds here. -/
theorem sqrt2_clause : ∀ y, sqrt2Code.describes y ↔ y = (decodeAlg sqrt2Code : ℝ) := by
  intro y; rw [decodeAlg_sqrt2]; exact sqrt2_describes y

def zeroCode : AlgCode := ([], (0, 1), (1, 1))
def emptyCode : AlgCode := ([(-2, 1), (0, 1), (1, 1)], (2, 1), (1, 1))
def twoRootCode : AlgCode := ([(-2, 1), (0, 1), (1, 1)], (-2, 1), (2, 1))

/-- A zero polynomial with a nonempty interval cannot satisfy the clause. -/
theorem zero_poly_fails :
    ¬ ∀ y, zeroCode.describes y ↔ y = (decodeAlg zeroCode : ℝ) := by
  intro h
  have hd : ∀ y : ℝ, 0 < y → y < 1 → zeroCode.describes y := by
    intro y a b
    simp only [AlgCode.describes, zeroCode, decodeCoeff, decodeRat]
    refine ⟨by simpa using a, by simpa using b, by simp⟩
  have h1 := (h (1 / 4)).mp (hd _ (by norm_num) (by norm_num))
  have h2 := (h (1 / 2)).mp (hd _ (by norm_num) (by norm_num))
  have : (1 / 4 : ℝ) = 1 / 2 := h1.trans h2.symm
  norm_num at this

/-- An empty interval cannot satisfy the clause. -/
theorem empty_interval_fails :
    ¬ ∀ y, emptyCode.describes y ↔ y = (decodeAlg emptyCode : ℝ) := by
  intro h
  have := (h _).mpr rfl
  simp only [AlgCode.describes, emptyCode, decodeRat] at this
  obtain ⟨h1, h2, -⟩ := this
  norm_num at h1 h2
  linarith

/-- An interval containing two roots cannot satisfy the clause. -/
theorem two_roots_fails :
    ¬ ∀ y, twoRootCode.describes y ↔ y = (decodeAlg twoRootCode : ℝ) := by
  intro h
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hd : ∀ y : ℝ, -2 < y → y < 2 → y ^ 2 = 2 → twoRootCode.describes y := by
    intro y a b c
    simp only [AlgCode.describes, twoRootCode, decodeCoeff_sqrt2, decodeRat]
    refine ⟨by norm_num; linarith, by norm_num; linarith, ?_⟩
    simp [c]
  have e1 := (h _).mp (hd (Real.sqrt 2) (by linarith) hlt hs)
  have e2 := (h _).mp (hd (-Real.sqrt 2) (by linarith) (by linarith) (by rw [neg_sq]; exact hs))
  have : Real.sqrt 2 = -Real.sqrt 2 := e1.trans e2.symm
  linarith

/-- In general, the `CanCompute` clause forces a nonzero rational polynomial, so the decoded
real number is the unique root of a nonzero polynomial in the open interval. -/
theorem clause_poly_ne_zero (z : AlgCode)
    (h : ∀ y, z.describes y ↔ y = (decodeAlg z : ℝ)) : decodeCoeff z.1 ≠ 0 := by
  intro h0
  set d : ℝ := (decodeAlg z : ℝ)
  have hd := (h d).mpr rfl
  obtain ⟨h1, h2, -⟩ := hd
  have hy : z.describes ((d + (decodeRat z.2.2 : ℝ)) / 2) := by
    refine ⟨by linarith, by linarith, ?_⟩
    rw [h0]; simp
  have := (h _).mp hy
  linarith

/-! ### `Computable` is Mathlib's -/

theorem canCompute_gives_computable :
    CanCompute toQbar bad →
      ∃ f : RatCode → PolyCode RatCode × List (PolyCode ComplexCode), _root_.Computable f :=
  fun ⟨f, hf, _⟩ => ⟨f, hf⟩

/-! ### Minimality is a genuine characterisation -/

theorem estimate_anti {c : ℝ} {S T : Set (Fin 2 → K)} (h : S ⊆ T) (hT : Estimate c T) :
    Estimate c S := by
  intro u hu
  obtain ⟨C, hC⟩ := hT u hu
  exact ⟨C, fun E _ x hU hx hE => hC E x hU (h hx) hE⟩

theorem smallest_iff {c : ℝ} (h : Smallest c) (Z : Set (Fin 2 → K)) (hZ : Closed Z) :
    Estimate c Zᶜ ↔ exceptional c ⊆ Z :=
  ⟨h.minimal Z hZ, fun hsub => estimate_anti (Set.compl_subset_compl.mpr hsub) h.upper⟩

/-- Any closed set with the two defining properties equals `exceptional c`. -/
theorem smallest_unique {c : ℝ} (h : Smallest c) (Z : Set (Fin 2 → K)) (hZ : Closed Z)
    (hup : Estimate c Zᶜ) (hmin : ∀ W, Closed W → Estimate c Wᶜ → Z ⊆ W) :
    Z = exceptional c :=
  le_antisymm (hmin _ h.closed h.upper) (h.minimal Z hZ hup)

/-! ### `radical` on degenerate tuples -/

theorem radical_const {ι : Type} (a : ℚ) : radical (fun _ : ι => a) = 0 := by
  unfold radical
  simp

theorem radical_units :
    radical (![(1 : ℚ), -1, 1, -1]) = 0 := by
  unfold radical
  apply finsum_eq_zero_of_forall_eq_zero
  intro v
  rw [if_pos]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Valuation.map_neg]

/-! ### The diagonal line is a `Curve` -/

open MvPolynomial in
theorem diag_irreducible : Irreducible (X 0 + 1 : Poly) := by
  apply irreducible_of_totalDegree_eq_one
  · rw [totalDegree_add_eq_left_of_totalDegree_lt (by rw [totalDegree_one, totalDegree_X]; omega),
      totalDegree_X]
  · intro x hx
    have h := hx (Finsupp.single 0 1)
    have hc : (X 0 + 1 : Poly).coeff (Finsupp.single 0 1) = 1 := by
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
      have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h0
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
        simp at this
      simp [h0]
    rw [hc] at h
    exact isUnit_of_dvd_one h

open MvPolynomial in
theorem diag_totalDegree : (X 0 + 1 : Poly).totalDegree = 1 := by
  rw [totalDegree_add_eq_left_of_totalDegree_lt (by rw [totalDegree_one, totalDegree_X]; omega),
    totalDegree_X]

open MvPolynomial in
/-- The diagonal line `x₀ + 1 = 0` (a vanishing two-term subsum `1 + x₀ = 0`) is a `Curve`. -/
noncomputable def diagCurve : Curve where
  poly := X 0 + 1
  valid :=
    { irr := diag_irreducible
      monic := by
        have h := MonomialOrder.monic_X_add_C (R := K) MonomialOrder.lex (0 : Fin 2) 1
        rw [C_1] at h
        exact h.leadingCoeff_eq_one
      meets := ⟨![-1, 1], fun i => by fin_cases i <;> simp [coords] <;> norm_num, by simp⟩ }

theorem diagCurve_m : diagCurve.m = 1 := diag_totalDegree

end UVFour

#print axioms UVFour.decodeCoeff_sqrt2
#print axioms UVFour.sqrt2_describes
#print axioms UVFour.decodeAlg_sqrt2
#print axioms UVFour.sqrt2_clause
#print axioms UVFour.zero_poly_fails
#print axioms UVFour.empty_interval_fails
#print axioms UVFour.two_roots_fails
#print axioms UVFour.canCompute_gives_computable
#print axioms UVFour.smallest_iff
#print axioms UVFour.smallest_unique
#print axioms UVFour.radical_const
#print axioms UVFour.radical_units
#print axioms UVFour.diag_irreducible
#print axioms UVFour.diagCurve
#print axioms UVFour.diagCurve_m
#print axioms UVFour.clause_poly_ne_zero
