import ComparatorChallenges.TruncatedVojta

/-!
# XC: Theorem A specialised to the three-marked line gives abc (logical shell)

`TruncatedVojtaStatement` is a verbatim copy of the statement of
`OAI.NumberTheory.Vojta.truncated_height_inequality`; `statement_matches` checks by `rfl`
that it is the type of the challenge theorem (without using the sorry-backed proof).

`P1Dictionary` lists exactly the data and facts that an instantiation with
`X = ℙ¹_ℚ`, `D = [0] + [1] + [∞]`, `A = 𝒪(1)` must supply. On paper every field holds for
`X = Proj ℚ[X₀,X₁]`, `M = ℙ¹_ℤ` (no excluded primes), `pt a c = [a : c]`, and the standard
`𝒪(1)`-height `log max(|a|,|c|)` (the log canonical bundle of `(ℙ¹, D)` is `≅ 𝒪(1)`).
None of these fields is proved here.

`abc_of_truncatedVojta` proves: statement + dictionary → classical abc (constant form,
same shape as `abc.variants.lt_constant_mul` in the ClassicalABC challenge).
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

end XC

#print axioms XC.statement_matches
#print axioms XC.abc_of_truncatedVojta
