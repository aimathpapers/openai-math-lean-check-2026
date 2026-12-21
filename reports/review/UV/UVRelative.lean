import ComparatorChallenges.UnboundedVojta

/-!
# UV review: sanity checks and specialisations of the relative truncated Vojta statement

* `cost_ge_one`, `cost_rat`: the base-field cost is at least one, and equals one for `ℚ`.
* `charge_self`: the relative ramification term `charge E E` vanishes (Mathlib's
  ramification index of a prime over itself is one).
* `charge_nonneg`: `charge F E ≥ 0`.
* `uniform_all_degrees`: the challenge statement (taken as a hypothesis `RelStmt`) implies,
  with `b = 1` and `F = E`, an inequality for algebraic points of *every* degree, with an
  exceptional set independent of the degree and discriminant cost `C * cost u E`.
* `rational_base`: with `F = ℚ` the cost term is the bare constant `C` and the
  ramification term is `charge ℚ E`.
-/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Unbounded

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance high] EuclideanDomain.toNontrivial ValuationRing.isLocalRing

namespace UVReview

theorem cost_ge_one (u : ℝ) (hu : 0 ≤ u) (F : Type) [Field F] [NumberField F] :
    1 ≤ cost u F := by
  unfold cost normalizedLogDiscriminant
  have h1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h2 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) ^ u := Real.one_le_rpow h1 hu
  have hd : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  have hd' : (1 : ℝ) ≤ |((NumberField.discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast hd
  have h3 : 0 ≤ Real.log |((NumberField.discr F : ℤ) : ℝ)| / Module.finrank ℚ F :=
    div_nonneg (Real.log_nonneg hd') (by positivity)
  nlinarith

theorem cost_rat (u : ℝ) : cost u ℚ = 1 := by
  simp [cost, normalizedLogDiscriminant, Rat.numberField_discr]

theorem charge_self (E : Type) [Field E] [NumberField E] : charge E E = 0 := by
  unfold charge
  rw [div_eq_zero_iff]; left
  apply finsum_eq_zero_of_forall_eq_zero
  intro w
  have h1 : ((w.asIdeal.ramificationIdx (𝓞 E) : ℕ) : ℝ) - 1 = 0 := by
    rw [Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 E)]; simp
  rw [mul_eq_zero]; left
  exact h1

theorem charge_nonneg (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : 0 ≤ charge F E := by
  unfold charge
  apply div_nonneg _ (by positivity)
  apply finsum_nonneg
  intro w
  have hpos : 0 < w.asIdeal.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos w.asIdeal (𝓞 F)
  have h1 : (1 : ℝ) ≤ (w.asIdeal.ramificationIdx (𝓞 F) : ℝ) := by exact_mod_cast hpos
  have h2 : 0 ≤ Real.log (w.asIdeal.absNorm : ℝ) := by
    apply Real.log_nonneg
    have : w.asIdeal.absNorm ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  exact mul_nonneg (by linarith) h2

/-- The challenge statement, copied verbatim, as a proposition. -/
def RelStmt : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (L : X.Modules) (_ : IsLine L) (_ : Big π L)
    (M : CountingModel π) (b : ℕ) (_ : 1 ≤ b) (η : ℝ) (_ : 0 < η),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (hKD hL : AlgPt π → ℝ), Weil (logCanonicalBundle π D) hKD → Weil L hL →
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
            [Algebra F E] [Algebra K E]
            (P : Pt π E) (σ : E →ₐ[K] AlgebraicClosure K)
            (x : AlgPt π) (_ : x.val = spMap σ.toRingHom ≫ P.val),
            supp P.val ∉ Z → Module.finrank F (pointField F P.val) ≤ b →
            hKD x ≤ count M D.support P + charge F E + η * hL x + C * cost u F

/-- The statement really is the challenge theorem's type. -/
example : RelStmt := @relative_truncated_height_inequality

theorem finrank_pointField_self {X : Scheme.{0}} {E : Type} [Field E] (P : sp E ⟶ X) :
    Module.finrank E (pointField E P) ≤ 1 := by
  have := Submodule.finrank_le (R := E) (M := E) (pointField E P).toSubalgebra.toSubmodule
  simpa using this

/-- Specialisation `b = 1`, `F = E`: a degree-uniform inequality for all algebraic points. -/
theorem uniform_all_degrees (H : RelStmt) :
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (L : X.Modules) (_ : IsLine L) (_ : Big π L)
    (M : CountingModel π) (η : ℝ) (_ : 0 < η),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (hKD hL : AlgPt π → ℝ), Weil (logCanonicalBundle π D) hKD → Weil L hL →
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ {E : Type} [Field E] [NumberField E] [Algebra K E]
            (P : Pt π E) (σ : E →ₐ[K] AlgebraicClosure K)
            (x : AlgPt π) (_ : x.val = spMap σ.toRingHom ≫ P.val),
            supp P.val ∉ Z →
            hKD x ≤ count M D.support P + η * hL x + C * cost u E := by
  intro K _ _ X π _ _ _ D hD L hLine hBig M η hη
  obtain ⟨Z, hZc, hZne, hDZ, hmain⟩ := H X π D hD L hLine hBig M 1 le_rfl η hη
  refine ⟨Z, hZc, hZne, hDZ, fun hKD hL' hW1 hW2 u hu => ?_⟩
  obtain ⟨C, hC⟩ := hmain hKD hL' hW1 hW2 u hu
  refine ⟨C, fun {E} _ _ _ P σ x hx hZ => ?_⟩
  have key := hC (F := E) (E := E) P σ x hx hZ (finrank_pointField_self P.val)
  rw [charge_self, add_zero] at key
  exact key

/-- Specialisation `F = ℚ`: the cost term is the bare constant `C`. -/
theorem rational_base (H : RelStmt) :
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (L : X.Modules) (_ : IsLine L) (_ : Big π L)
    (M : CountingModel π) (b : ℕ) (_ : 1 ≤ b) (η : ℝ) (_ : 0 < η),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (hKD hL : AlgPt π → ℝ), Weil (logCanonicalBundle π D) hKD → Weil L hL →
        ∃ C : ℝ, ∀ {E : Type} [Field E] [NumberField E] [Algebra K E]
            (P : Pt π E) (σ : E →ₐ[K] AlgebraicClosure K)
            (x : AlgPt π) (_ : x.val = spMap σ.toRingHom ≫ P.val),
            supp P.val ∉ Z → Module.finrank ℚ (pointField ℚ P.val) ≤ b →
            hKD x ≤ count M D.support P + charge ℚ E + η * hL x + C := by
  intro K _ _ X π _ _ _ D hD L hLine hBig M b hb η hη
  obtain ⟨Z, hZc, hZne, hDZ, hmain⟩ := H X π D hD L hLine hBig M b hb η hη
  refine ⟨Z, hZc, hZne, hDZ, fun hKD hL' hW1 hW2 => ?_⟩
  obtain ⟨C, hC⟩ := hmain hKD hL' hW1 hW2 1 one_pos
  refine ⟨C, fun {E} _ _ _ P σ x hx hZ hdeg => ?_⟩
  have key := hC (F := ℚ) (E := E) P σ x hx hZ hdeg
  rwa [cost_rat, mul_one] at key

end UVReview

#print axioms UVReview.cost_ge_one
#print axioms UVReview.cost_rat
#print axioms UVReview.charge_self
#print axioms UVReview.charge_nonneg
#print axioms UVReview.finrank_pointField_self
#print axioms UVReview.uniform_all_degrees
#print axioms UVReview.rational_base
