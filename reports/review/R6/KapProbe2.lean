import Mathlib

/-! R6 statement-fidelity probes for `GroupRingDeterminant.lean` (family 197).
Mathlib only; challenge definitions copied verbatim (GroupRingDeterminant.lean:10-50) into a
fresh namespace. No sorry. -/

namespace R6KapProbe2

noncomputable section
open scoped BigOperators

/-- The Hilbert space l²(G)^n, with the product coordinates flattened. -/
abbrev Hilbert (G : Type) (n : ℕ) := lp (fun _ : Fin n × G => ℂ) 2

/-- The identity vector in component i. -/
def identityVector {G : Type} [Group G] {n : ℕ} (i : Fin n) : Hilbert G n :=
  by
    classical
    exact lp.single 2 (i, 1) 1

/-- The unnormalized matrix trace, linear in its operator argument. -/
def groupTrace {G : Type} [Group G] {n : ℕ}
    (T : Hilbert G n →L[ℂ] Hilbert G n) : ℂ :=
  ∑ i : Fin n, inner ℂ (identityVector i) (T (identityVector i))

/-- The invertible-case Fuglede--Kadison determinant.
It is used below only for invertible regular operators. -/
def fkDet {G : Type} [Group G] {n : ℕ}
    (T : Hilbert G n →L[ℂ] Hilbert G n) : ℝ :=
  Real.exp ((groupTrace (CFC.log (star T * T))).re / 2)

/-- Exact coordinate specification of the bounded left-regular operator of A. -/
def IsRegularOperator {G : Type} [Group G] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ G))
    (T : Hilbert G n →L[ℂ] Hilbert G n) : Prop :=
  ∀ (ξ : Hilbert G n) (i : Fin n) (h : G),
    (T ξ) (i, h) = ∑ j : Fin n,
      (A i j).coeff.sum fun g z => (z : ℂ) * ξ (j, g⁻¹ * h)

/-- Coefficientwise extension from the integral to the rational group ring. -/
def rationalMatrix {G : Type} [Group G] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ G)) :
    Matrix (Fin n) (Fin n) (MonoidAlgebra ℚ G) :=
  A.map (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ))

/-- An integral group-ring matrix with rational and bounded inverses and determinant in (0, 1). -/
def MainStatement : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (n : ℕ),
    1 ≤ n ∧ ∃ (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ G))
      (T : Hilbert G n →L[ℂ] Hilbert G n),
      IsUnit (rationalMatrix A) ∧ IsRegularOperator A T ∧ IsUnit T ∧
        0 < fkDet T ∧ fkDet T < 1

/-! ## Probes -/

variable {G : Type} [Group G] {n : ℕ}

/-- (D1) The `0 < fkDet T` conjunct is automatic. -/
theorem fkDet_pos (T : Hilbert G n →L[ℂ] Hilbert G n) : 0 < fkDet T := Real.exp_pos _

/-- (D2) The trace is the unnormalized matrix trace: `τ_n(s·I) = n s`. -/
theorem groupTrace_algebraMap (s : ℝ) :
    groupTrace (algebraMap ℝ (Hilbert G n →L[ℂ] Hilbert G n) s) = (n : ℂ) * (s : ℂ) := by
  unfold groupTrace identityVector
  simp only [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, lp.inner_single_left, lp.coeFn_smul, Pi.smul_apply,
    lp.single_apply_self]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- (D3) `fkDet (r·I) = r^n` for `r > 0`: the classical `|det|` on scalar matrices. -/
theorem fkDet_algebraMap {r : ℝ} (hr : 0 < r) :
    fkDet (algebraMap ℝ (Hilbert G n →L[ℂ] Hilbert G n) r) = r ^ n := by
  unfold fkDet
  have hstar : star (algebraMap ℝ (Hilbert G n →L[ℂ] Hilbert G n) r) =
      algebraMap ℝ (Hilbert G n →L[ℂ] Hilbert G n) r := by
    have h1 : algebraMap ℝ (Hilbert G n →L[ℂ] Hilbert G n) r =
        algebraMap ℂ (Hilbert G n →L[ℂ] Hilbert G n) (r : ℂ) := by
      rfl
    rw [h1, ← algebraMap_star_comm]
    congr 1
    exact Complex.conj_ofReal r
  have hlog : CFC.log (algebraMap ℝ (Hilbert G n →L[ℂ] Hilbert G n) (r * r)) =
      algebraMap ℝ (Hilbert G n →L[ℂ] Hilbert G n) (Real.log (r * r)) :=
    CFC.log_algebraMap
  rw [hstar, ← map_mul, hlog, groupTrace_algebraMap]
  have hre : ((n : ℂ) * ((Real.log (r * r) : ℝ) : ℂ)).re = n * Real.log (r * r) := by
    simp
  rw [hre, Real.log_mul hr.ne' hr.ne', ← Real.rpow_natCast, Real.rpow_def_of_pos hr]
  congr 1
  ring

/-- (D4) `fkDet 1 = 1`. -/
theorem fkDet_one : fkDet (1 : Hilbert G n →L[ℂ] Hilbert G n) = 1 := by
  have h := fkDet_algebraMap (G := G) (n := n) (r := 1) one_pos
  rwa [map_one, one_pow] at h

/-- (D5) Junk-value safety: if the CFC precondition fails, `fkDet = 1`, never `< 1`. -/
theorem fkDet_junk (T : Hilbert G n →L[ℂ] Hilbert G n)
    (h : ¬ ContinuousOn Real.log (spectrum ℝ (star T * T))) : fkDet T = 1 := by
  have h0 : CFC.log (star T * T) = 0 := cfc_apply_of_not_continuousOn (p := IsSelfAdjoint) _ h
  unfold fkDet
  rw [h0]
  simp [groupTrace]

omit [Group G] in
/-- (D6) For invertible `T` the CFC precondition holds, so the junk branch is never used
for witnesses of `MainStatement`. -/
theorem log_continuousOn_of_isUnit {T : Hilbert G n →L[ℂ] Hilbert G n} (hT : IsUnit T) :
    ContinuousOn Real.log (spectrum ℝ (star T * T)) := by
  refine Real.continuousOn_log.mono ?_
  intro x hx hx0
  rw [Set.mem_singleton_iff] at hx0
  subst hx0
  exact (spectrum.zero_mem_iff ℝ).mp hx (hT.star.mul hT)

/-- (D7) `IsRegularOperator A` pins `T` uniquely. -/
theorem isRegularOperator_unique {A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ G)}
    {T T' : Hilbert G n →L[ℂ] Hilbert G n}
    (h : IsRegularOperator A T) (h' : IsRegularOperator A T') : T = T' := by
  ext ξ : 1
  apply lp.ext
  funext p
  obtain ⟨i, k⟩ := p
  rw [h ξ i k, h' ξ i k]

/-- (D8) Convention sanity: the identity matrix gives the identity operator. -/
theorem isRegularOperator_one :
    IsRegularOperator (1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ G)) 1 := by
  classical
  intro ξ i h
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index]
    · simp
    · simp
  · intro j _ hji
    rw [Matrix.one_apply_ne' hji]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- (D9) The trivial witness `A = I` has determinant exactly 1 (not < 1). -/
theorem fkDet_of_regular_one {T : Hilbert G n →L[ℂ] Hilbert G n}
    (hT : IsRegularOperator (1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ G)) T) :
    fkDet T = 1 := by
  rw [isRegularOperator_unique hT isRegularOperator_one, fkDet_one]

/-- (D10) `MainStatement` refutes the invertible-square-matrix case of the Determinant
Conjecture in exactly the challenge's vocabulary. -/
theorem mainStatement_refutes :
    MainStatement → ¬ ∀ (G : Type) [Group G] (n : ℕ)
      (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ G)) (T : Hilbert G n →L[ℂ] Hilbert G n),
      IsUnit (rationalMatrix A) → IsRegularOperator A T → IsUnit T → 1 ≤ fkDet T := by
  rintro ⟨G, hG, -, n, -, A, T, hA, hT, hU, -, hlt⟩ hall
  exact absurd (hall G n A T hA hT hU) (not_le.mpr hlt)

end

end R6KapProbe2

#print axioms R6KapProbe2.fkDet_pos
#print axioms R6KapProbe2.groupTrace_algebraMap
#print axioms R6KapProbe2.fkDet_algebraMap
#print axioms R6KapProbe2.fkDet_one
#print axioms R6KapProbe2.fkDet_junk
#print axioms R6KapProbe2.log_continuousOn_of_isUnit
#print axioms R6KapProbe2.isRegularOperator_unique
#print axioms R6KapProbe2.isRegularOperator_one
#print axioms R6KapProbe2.fkDet_of_regular_one
#print axioms R6KapProbe2.mainStatement_refutes
