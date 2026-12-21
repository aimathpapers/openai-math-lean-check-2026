import ComparatorChallenges.TruncatedVojta

/-!
# XC: Theorem A on the three-marked line `ℙ¹_ℚ` ⟹ abc (consolidated, self-contained)

Contents (all checked, no `sorry`):
* `TruncatedVojtaStatement`, `statement_matches`: verbatim copy of the statement of
  `truncated_height_inequality`, shown `rfl`-equal to the challenge theorem's type.
* `abc_of_truncatedVojta`: statement + `P1Dictionary` (abstract `X`) ⟹ classical abc.
* `normalizedLogDiscriminant_eq_zero_of_finrank_one`, `count_le_log_rad`: normalization of
  `d(F)` and of the truncated `count` for degree-one points.
* `P1 = Proj ℚ[X₀,X₁]`, `πP1 : P1 ⟶ sp ℚ`, `isProper_πP1`: the genuine example, with the
  `[IsProper π]` hypothesis discharged.
* `P1Data`: the remaining obligations, stated on the genuine `P1`, `πP1`;
  `abc_of_truncatedVojta_P1`: statement + `P1Data` ⟹ classical abc.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

namespace XC


open OAI.NumberTheory.Vojta

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial in
/-- Verbatim copy of the statement of `truncated_height_inequality`. -/
def TruncatedVojtaStatement : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C

/-- The copied statement is (definitionally) the type of the challenge theorem. -/
theorem statement_matches :
    TruncatedVojtaStatement = type_of% @truncated_height_inequality := rfl

/-- Radical, as in the ClassicalABC challenge. -/
def rad (n : ℕ) : ℕ := n.primeFactors.prod id

lemma one_le_rad (n : ℕ) : 1 ≤ rad n :=
  Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

/-- Classical abc, constant form (shape of `abc.variants.lt_constant_mul`). -/
def ABCConstantForm : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- What the three-marked line over `ℚ` must supply to Theorem A (none of it proved here). -/
structure P1Dictionary where
  X : Scheme.{0}
  π : X ⟶ sp ℚ
  smooth : Smooth π
  proper : IsProper π
  integral : IsIntegral X
  D : X.IdealSheafData
  nc : HasNormalCrossings D
  A : X.Modules
  lineA : IsLine A
  bigA : Big π A
  M : CountingModel π
  /-- `pt a c` is the point `[a : c]`. -/
  pt : ℕ → ℕ → AlgPt π
  fod : ∀ a c, FieldOfDefinition (pt a c)
  deg : ∀ a c, Module.finrank ℚ (fod a c).F ≤ 1
  /-- `d(x) = 0` for rational points. -/
  disc : ∀ a c, normalizedLogDiscriminant (fod a c).F ≤ 0
  /-- Truncated count of `[a:c]` against `{0,1,∞}` on `ℙ¹_ℤ` is `log rad(abc)`. -/
  count_le : ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    count M D.support (fod a c).desc ≤ Real.log (rad (a * b * c))
  hKD : AlgPt π → ℝ
  weilKD : Weil (logCanonicalBundle π D) hKD
  hA : AlgPt π → ℝ
  weilA : Weil A hA
  C₀ : ℝ
  /-- `h_{K+D}([a:c]) ≥ log c - O(1)` (it is `log max(a,c) + O(1)`). -/
  lower : ∀ a c : ℕ, 0 < a → a < c → Nat.Coprime a c → Real.log c ≤ hKD (pt a c) + C₀
  /-- `h_A([a:c]) ≤ log c + O(1)`. -/
  upper : ∀ a c : ℕ, 0 < a → a < c → Nat.Coprime a c → hA (pt a c) ≤ Real.log c + C₀
  /-- A proper closed subset of `ℙ¹_ℚ` contains finitely many reduced `[a:c]`. -/
  finiteZ : ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
    {p : ℕ × ℕ | 0 < p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ supp (pt p.1 p.2).val ∈ Z}.Finite

/-- Theorem A (as a hypothesis) + the ℙ¹ dictionary ⟹ classical abc. -/
theorem abc_of_truncatedVojta (H : TruncatedVojtaStatement) (I : P1Dictionary) :
    ABCConstantForm := by
  intro ε hε
  set ε' : ℝ := ε / (1 + ε) with hε'
  have h1ε : 0 < 1 + ε := by linarith
  have hε'pos : 0 < ε' := div_pos hε h1ε
  have hkey : (1 - ε') * (1 + ε) = 1 := by
    rw [hε']; field_simp; ring
  haveI := I.smooth
  haveI := I.proper
  haveI := I.integral
  obtain ⟨Z, hZc, hZne, -, hb⟩ :=
    H I.X I.π I.D I.nc I.A I.lineA I.bigA I.M 1 le_rfl ε' hε'pos
  obtain ⟨C, hC⟩ := hb I.hKD I.hA I.weilKD I.weilA
  obtain ⟨N, hN⟩ := (I.finiteZ Z hZc hZne).bddAbove
  set B : ℝ := ε' * I.C₀ + C + I.C₀ with hB
  refine ⟨Real.exp ((1 + ε) * B) + (N.2 : ℝ) + 1, ?_⟩
  intro a b c ha hb hc hp hs
  -- coprimality and ordering
  have hac' : Nat.Coprime a c := hp (by simp) (by simp) (by omega)
  have hab : Nat.Coprime a b := by
    have := hac'; rw [← hs, Nat.coprime_self_add_right] at this; exact this
  have hlt : a < c := by omega
  set R : ℝ := (rad (a * b * c) : ℝ) with hR
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact_mod_cast one_le_rad _
  have hR0 : 0 < R := by linarith
  have hRp : (1 : ℝ) ≤ R ^ (1 + ε) := Real.one_le_rpow hR1 (by linarith)
  have hexp : 0 < Real.exp ((1 + ε) * B) := Real.exp_pos _
  have hN2 : (0 : ℝ) ≤ (N.2 : ℝ) := Nat.cast_nonneg _
  by_cases hz : supp (I.pt a c).val ∈ Z
  · -- one of the finitely many exceptional points
    have hmem : (a, c) ∈ {p : ℕ × ℕ | 0 < p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
        supp (I.pt p.1 p.2).val ∈ Z} := ⟨ha, hlt, hac', hz⟩
    have hcN : c ≤ N.2 := (hN hmem).2
    have : (c : ℝ) ≤ N.2 := by exact_mod_cast hcN
    calc (c : ℝ) < Real.exp ((1 + ε) * B) + (N.2 : ℝ) + 1 := by linarith
      _ = (Real.exp ((1 + ε) * B) + (N.2 : ℝ) + 1) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRp (by linarith)
  · -- the height inequality applies
    have hineq := hC (I.pt a c) (I.fod a c) hz (I.deg a c)
    have hd := I.disc a c
    have hcnt := I.count_le a b c ha hb hab hs
    have hlo := I.lower a c ha hlt hac'
    have hup := I.upper a c ha hlt hac'
    have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
    -- (1 - ε') log c ≤ log R + B
    have h2 : (1 - ε') * Real.log c ≤ Real.log R + B := by
      have := mul_le_mul_of_nonneg_left hup hε'pos.le
      rw [hB]; nlinarith
    have h3 : Real.log c ≤ (1 + ε) * (Real.log R + B) := by
      have := mul_le_mul_of_nonneg_left h2 h1ε.le
      calc Real.log c = ((1 - ε') * (1 + ε)) * Real.log c := by rw [hkey, one_mul]
        _ = (1 + ε) * ((1 - ε') * Real.log c) := by ring
        _ ≤ _ := this
    have h4 : (c : ℝ) ≤ Real.exp ((1 + ε) * B) * R ^ (1 + ε) := by
      rw [Real.rpow_def_of_pos hR0, ← Real.exp_add]
      calc (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log hc0).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
    calc (c : ℝ) ≤ Real.exp ((1 + ε) * B) * R ^ (1 + ε) := h4
      _ < (Real.exp ((1 + ε) * B) + (N.2 : ℝ) + 1) * R ^ (1 + ε) := by
        apply mul_lt_mul_of_pos_right _ (by linarith); linarith


/-! ### Normalizations -/


lemma log_rad_nonneg (n : ℕ) : 0 ≤ Real.log (rad n) :=
  Real.log_nonneg (by exact_mod_cast one_le_rad n)

lemma log_rad_eq (n : ℕ) : Real.log (rad n) = ∑ p ∈ n.primeFactors, Real.log p := by
  unfold rad
  rw [Nat.cast_prod, Real.log_prod]
  · rfl
  · intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- `d(F) = 0` for a number field of degree one. -/
theorem normalizedLogDiscriminant_eq_zero_of_finrank_one (F : Type) [Field F] [NumberField F]
    (h : Module.finrank ℚ F = 1) : normalizedLogDiscriminant F = 0 := by
  have hinj : Function.Injective (Algebra.ofId ℚ F).toLinearMap :=
    (algebraMap ℚ F).injective
  have hsurj : Function.Surjective (Algebra.ofId ℚ F).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [h, Module.finrank_self])).mp hinj
  let e : ℚ ≃ₐ[ℚ] F := AlgEquiv.ofBijective (Algebra.ofId ℚ F) ⟨hinj, hsurj⟩
  have hd : NumberField.discr F = 1 := by
    rw [← NumberField.discr_eq_discr_of_algEquiv ℚ e, NumberField.discr_rat]
  unfold normalizedLogDiscriminant
  rw [hd]
  simp

section Count
variable {X : Scheme.{0}} {k : Type} [Field k] [NumberField k] {π : X ⟶ sp k}

/-- Truncated count of a degree-one point is at most `log rad n` when every counted prime has
prime norm dividing `n` and distinct counted primes have distinct norms. -/
theorem count_le_log_rad (M : CountingModel π) (D : Set X)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) (n : ℕ)
    (hF : Module.finrank ℚ F = 1)
    (hprime : ∀ w, Hit M D x w →
      Nat.Prime (Ideal.absNorm w.asIdeal) ∧ Ideal.absNorm w.asIdeal ∣ n)
    (hn : n ≠ 0)
    (hinj : Set.InjOn (fun w : Primes F => Ideal.absNorm w.asIdeal) {w | Hit M D x w}) :
    count M D x ≤ Real.log (rad n) := by
  unfold count
  rw [hF, Nat.cast_one, div_one]
  set f : Primes F → ℝ := fun w => if Hit M D x w then logAbsoluteNorm w else 0 with hf
  have hnonneg : ∀ w, 0 ≤ f w := by
    intro w
    simp only [hf, logAbsoluteNorm]
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  by_cases hfin : (Function.support f).Finite
  · rw [finsum_eq_sum_of_support_subset f (s := hfin.toFinset) (by simp)]
    have hsub : ∀ w ∈ hfin.toFinset, Hit M D x w := by
      intro w hw
      rw [Set.Finite.mem_toFinset, Function.mem_support] at hw
      by_contra hc
      exact hw (by simp [hf, hc])
    calc ∑ w ∈ hfin.toFinset, f w
        = ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.asIdeal : ℕ) := by
          apply Finset.sum_congr rfl
          intro w hw
          simp [hf, hsub w hw, logAbsoluteNorm]
      _ = ∑ p ∈ hfin.toFinset.image (fun w : Primes F => Ideal.absNorm w.asIdeal),
            Real.log (p : ℕ) := by
          rw [Finset.sum_image]
          intro w hw w' hw' he
          exact hinj (hsub w hw) (hsub w' hw') he
      _ ≤ ∑ p ∈ n.primeFactors, Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
            obtain ⟨hpr, hdvd⟩ := hprime w (hsub w hw)
            exact Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn⟩
          · intro p _ _
            exact Real.log_natCast_nonneg _
      _ = Real.log (rad n) := (log_rad_eq n).symm
  · rw [finsum_of_infinite_support hfin]
    exact log_rad_nonneg n

end Count

/-- On an intermediate field of `ℚ̄/ℚ` the two `ℚ`-module structures give the same `finrank`. -/
lemma finrank_intermediateField_eq (E : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    @Module.finrank ℚ E _ _ (Algebra.toModule (A := E) (R := ℚ)) = Module.finrank ℚ E := rfl


/-! ### The genuine example -/


section P1
attribute [local instance] MvPolynomial.gradedAlgebra

/-- `ℚ[X₀, X₁]`. -/
abbrev Q2 := MvPolynomial (Fin 2) ℚ

/-- Its grading by total degree. -/
abbrev gr : ℕ → Submodule ℚ Q2 := MvPolynomial.homogeneousSubmodule (Fin 2) ℚ

/-- `ℙ¹_ℚ`. -/
abbrev P1 : Scheme.{0} := Proj gr

lemma algebraMap_gr_zero_bijective : Function.Bijective (algebraMap ℚ (gr 0)) := by
  refine ⟨fun q₁ q₂ h => ?_, ?_⟩
  · have h' := congrArg (fun z : gr 0 => (z : Q2)) h
    simp only [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq] at h'
    exact MvPolynomial.C_injective _ _ h'
  · rintro ⟨p, hp⟩
    have hp' : p ∈ (1 : Submodule ℚ Q2) := by
      rwa [show gr 0 = 1 from MvPolynomial.homogeneousSubmodule_zero (Fin 2)] at hp
    rw [Submodule.mem_one] at hp'
    obtain ⟨q, rfl⟩ := hp'
    exact ⟨q, Subtype.ext (by simp)⟩

/-- The structure morphism `ℙ¹_ℚ ⟶ Spec ℚ`. -/
def πP1 : P1 ⟶ sp ℚ :=
  Proj.toSpecZero gr ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (gr 0)))

instance : IsScalarTower ℚ (gr 0) Q2 :=
  IsScalarTower.of_algebraMap_eq (R := ℚ) (S := gr 0) (A := Q2) (fun _ => rfl)

instance : Algebra.FiniteType (gr 0) Q2 :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℚ (gr 0) Q2

instance : IsIso (CommRingCat.ofHom (algebraMap ℚ (gr 0))) := by
  have : CommRingCat.ofHom (algebraMap ℚ (gr 0)) =
      (RingEquiv.ofBijective _ algebraMap_gr_zero_bijective).toCommRingCatIso.hom := rfl
  rw [this]
  infer_instance

instance isProper_πP1 : IsProper πP1 := by
  unfold πP1
  infer_instance


end P1

/-! ### The remaining obligations, on the genuine `ℙ¹_ℚ` -/

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Everything still needed to instantiate Theorem A on `ℙ¹_ℚ` with `D = [0]+[1]+[∞]`,
`A = 𝒪(1)`, `M = ℙ¹_ℤ`, `pt a c = [a:c]`. `IsProper πP1` is already discharged above;
`d(F) = 0` and `count ≤ log rad` are derived below from `deg`, `hit`, `hit_inj`. -/
structure P1Data where
  smooth : Smooth πP1
  integral : IsIntegral P1
  D : P1.IdealSheafData
  nc : HasNormalCrossings D
  A : P1.Modules
  lineA : IsLine A
  bigA : Big πP1 A
  M : CountingModel πP1
  pt : ℕ → ℕ → AlgPt πP1
  fod : ∀ a c, FieldOfDefinition (pt a c)
  deg : ∀ a c, Module.finrank ℚ (fod a c).F ≤ 1
  /-- A prime counted by `Hit` for `[a:c]` divides `abc` (reduction meets `{0,1,∞}`). -/
  hit : ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    ∀ w, Hit M D.support (fod a c).desc w →
      Nat.Prime (Ideal.absNorm w.asIdeal) ∧ Ideal.absNorm w.asIdeal ∣ a * b * c
  /-- Primes of a degree-one field are determined by their norm. -/
  hit_inj : ∀ a c, Set.InjOn (fun w : Primes (fod a c).F => Ideal.absNorm w.asIdeal)
    {w | Hit M D.support (fod a c).desc w}
  hKD : AlgPt πP1 → ℝ
  weilKD : Weil (logCanonicalBundle πP1 D) hKD
  hA : AlgPt πP1 → ℝ
  weilA : Weil A hA
  C₀ : ℝ
  lower : ∀ a c : ℕ, 0 < a → a < c → Nat.Coprime a c → Real.log c ≤ hKD (pt a c) + C₀
  upper : ∀ a c : ℕ, 0 < a → a < c → Nat.Coprime a c → hA (pt a c) ≤ Real.log c + C₀
  finiteZ : ∀ Z : Set P1, IsClosed Z → Z ≠ Set.univ →
    {p : ℕ × ℕ | 0 < p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ supp (pt p.1 p.2).val ∈ Z}.Finite

lemma finrank_fod_eq_one {X : Scheme.{0}} {π : X ⟶ sp ℚ} {x : AlgPt π}
    (P : FieldOfDefinition x) (h : Module.finrank ℚ P.F ≤ 1) :
    Module.finrank ℚ P.F = 1 := by
  haveI : Module.Finite ℚ P.F := P.finite
  exact le_antisymm h Module.finrank_pos

/-- `P1Data` supplies the abstract dictionary. -/
def P1Data.toDictionary (I : P1Data) : P1Dictionary where
  X := P1
  π := πP1
  smooth := I.smooth
  proper := isProper_πP1
  integral := I.integral
  D := I.D
  nc := I.nc
  A := I.A
  lineA := I.lineA
  bigA := I.bigA
  M := I.M
  pt := I.pt
  fod := I.fod
  deg := I.deg
  disc := fun a c => by
    have h1 := finrank_fod_eq_one (I.fod a c) (I.deg a c)
    rw [normalizedLogDiscriminant_eq_zero_of_finrank_one _ (by convert h1 using 2)]
  count_le := fun a b c ha hb hab hs => by
    have h1 := finrank_fod_eq_one (I.fod a c) (I.deg a c)
    have habc : a * b * c ≠ 0 := by
      have : 0 < c := by omega
      positivity
    exact count_le_log_rad I.M I.D.support (I.fod a c).desc (a * b * c)
      (by convert h1 using 2) (I.hit a b c ha hb hab hs) habc (I.hit_inj a c)
  hKD := I.hKD
  weilKD := I.weilKD
  hA := I.hA
  weilA := I.weilA
  C₀ := I.C₀
  lower := I.lower
  upper := I.upper
  finiteZ := I.finiteZ

/-- Theorem A (as a hypothesis) + the remaining `ℙ¹_ℚ` obligations ⟹ classical abc. -/
theorem abc_of_truncatedVojta_P1 (H : TruncatedVojtaStatement) (I : P1Data) :
    ABCConstantForm :=
  abc_of_truncatedVojta H I.toDictionary

end XC

#print axioms XC.statement_matches
#print axioms XC.abc_of_truncatedVojta
#print axioms XC.normalizedLogDiscriminant_eq_zero_of_finrank_one
#print axioms XC.count_le_log_rad
#print axioms XC.isProper_πP1
#print axioms XC.abc_of_truncatedVojta_P1
