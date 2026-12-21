import OAI.NumberTheory.Vojta.Main

/-! TV non-vacuity checks, derived from OAI's machine-checked `Setup` theorem
(`OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup`, proved in OAI's development).
This file imports OAI's Main ONLY (not the challenge module; the definitions are the
same text in the same namespace). No `sorry`. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace TVReviewNV
open OAI.NumberTheory.Vojta

/-- (N1) Theorem A setting: `logCanonicalBundle` is NOT a junk `Classical.epsilon` value,
it is a line bundle satisfying `IsLogCanonicalBundle`, and it admits a Weil height;
the big bundle `A` admits a Weil height; a counting model exists for every `S₀`;
every algebraic point has a (unique) field of definition. Hence the inner universally
quantified hypotheses of `truncated_height_inequality` are satisfiable whenever the
outer geometric hypotheses are. -/
theorem tv_thmA_inner_hyps_satisfiable {k : Type} [Field k] [NumberField k]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp k) [IsProper π] [Smooth π]
    (D : X.IdealSheafData) (hD : HasNormalCrossings D)
    (A : X.Modules) (hA : IsLine A) (S₀ : Finset (Primes k)) :
    IsLogCanonicalBundle π D (logCanonicalBundle π D) ∧
    IsLine (logCanonicalBundle π D) ∧
    (∃ h : AlgPt π → ℝ, Weil (logCanonicalBundle π D) h) ∧
    (∃ h : AlgPt π → ℝ, Weil A h) ∧
    (∃ M : CountingModel π, M.S₀ = S₀) ∧
    (∀ x : AlgPt π, Nonempty (FieldOfDefinition x)) := by
  have S := geometric_and_arithmetic_setup
  have hl := (S.variety π).log inferInstance
  obtain ⟨hline, hiff⟩ := hl.canonical D hD
  refine ⟨(hiff _).mpr ⟨Iso.refl _⟩, hline, ((S.arithmetic π).weil _ hline).height,
    ((S.arithmetic π).weil _ hA).height, ?_, fun x => ((S.arithmetic π).pointField x).1⟩
  obtain ⟨M, hM, _⟩ := (S.arithmetic π).model S₀
  exact ⟨M, hM⟩

/-- (N2) Normal-crossings boundaries are reduced effective Cartier divisors
(so `HasNormalCrossings` is not too permissive). -/
theorem tv_nc_is_divisor {k : Type} [Field k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp k) [IsProper π] [Smooth π]
    (D : X.IdealSheafData) (hD : HasNormalCrossings D) :
    IsReduced D.subscheme ∧ IsEffectiveCartier D ∧ D = vanishing (D.support : Set X) :=
  ((geometric_and_arithmetic_setup.variety π).log inferInstance).divisor D hD

/-- (N3) Weil heights are well defined up to O(1) (so `Weil` is not too permissive). -/
theorem tv_weil_unique_up_to_bounded {k : Type} [Field k] [NumberField k]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp k) [IsProper π]
    (L : X.Modules) (hL : IsLine L) (f g : AlgPt π → ℝ)
    (hf : Weil L f) (hg : Weil L g) : ∃ C : ℝ, ∀ x, |f x - g x| ≤ C :=
  ((geometric_and_arithmetic_setup.arithmetic π).weil L hL).bounded f g hf hg

/-- (N4) Theorems B and C setting: under `Pair π D`, the geometric exceptional locus is a
proper closed set containing `D` (so `good = (E π D)ᶜ` is a nonempty open), and for an
ample line bundle in positive dimension the threshold is positive, so the hypothesis
`0 < c < slopeThreshold π D H` of `height_bound_on_open` is satisfiable. -/
theorem tv_thmBC_hyps_satisfiable {k : Type} [Field k] [CharZero k]
    {X : Scheme.{0}} (π : X ⟶ sp k) (hp : Projective π) [GeometricallyIntegral π]
    (D : Set X) (hD : IsClosed D) (hne : D ≠ Set.univ) (pair : Pair π D)
    (H : X.Modules) (hH : IsLine H) (ha : Ample H) (hdim : 0 < topologicalKrullDim X) :
    IsClosed (E π D) ∧ E π D ≠ Set.univ ∧ D ⊆ E π D ∧
      ∃ c : ℝ, 0 < c ∧ c < slopeThreshold π D H := by
  have P := (((geometric_and_arithmetic_setup.projective π hp).geometric D hD hne).pair pair)
  have t := P.tau_valid H hH ha hdim
  have hpos := t.pos
  exact ⟨P.closed, P.ne_univ, P.subset, slopeThreshold π D H / 2, by linarith, by linarith⟩

/-- (N5) `Pair` does not depend on the chosen resolution, and resolutions exist
(so `GeneralType`'s `∃`-resolution form is the usual notion). -/
theorem tv_pair_resolution_independent {k : Type} [Field k] [CharZero k]
    {X : Scheme.{0}} (π : X ⟶ sp k) (hp : Projective π) [GeometricallyIntegral π]
    (D : Set X) (hD : IsClosed D) (hne : D ≠ Set.univ)
    {V : Scheme.{0}} (f : V ⟶ X) (hf : Resolution π D f) :
    (GeneralType π D ↔ Big (f ≫ π) (logK π D f)) ∧ (Pair π D ↔ GeneralType π D) :=
  let G := (geometric_and_arithmetic_setup.projective π hp).geometric D hD hne
  ⟨G.independent f hf, G.pair_iff⟩

/-- (N6) `sSup`/`sInf` in `slopeThreshold` never hit Mathlib's junk value `0`:
each sample set has a genuine least upper bound and the threshold is a genuine
greatest lower bound. -/
theorem tv_threshold_genuine {k : Type} [Field k] [CharZero k]
    {X : Scheme.{0}} (π : X ⟶ sp k) (hp : Projective π) [GeometricallyIntegral π]
    (D : Set X) (hD : IsClosed D) (hne : D ≠ Set.univ) (pair : Pair π D)
    (H : X.Modules) (hH : IsLine H) (ha : Ample H) (hdim : 0 < topologicalKrullDim X) :
    IsGLB (sSup '' samples (geom π) (proj π ⁻¹' D) (pb (proj π) H)) (slopeThreshold π D H) ∧
    ∀ S ∈ samples (geom π) (proj π ⁻¹' D) (pb (proj π) H), IsLUB S (sSup S) := by
  have P := (((geometric_and_arithmetic_setup.projective π hp).geometric D hD hne).pair pair)
  have t := P.tau_valid H hH ha hdim
  exact ⟨t.genuine_inf, t.genuine_sup⟩

/-- (N7) The local orders inside `formula` are not junk `Classical.epsilon` values:
reductions exist uniquely, `IsOrder` holds at `ord`, orders have finite support,
metrics exist for every choice of stalk coordinates, and `formula` is independent of
the field and the fibre vector. -/
theorem tv_formula_genuine {k : Type} [Field k] [NumberField k]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp k) [IsProper π]
    (L : X.Modules) (hL : IsLine L) (m : Model π L) (b : StalkCoordinates L)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) (w : Primes F) :
    (∃! y, Extends m x w y) ∧ IsOrder m b x w 1 (ord m b x w 1) ∧
      Function.HasFiniteSupport (fun w => ord m b x w 1) ∧
      Nonempty (Hermitian π b) ∧
      ∀ H : Hermitian π b, ∃ f : X → ℝ, ∀ {F' : Type} [Field F'] [NumberField F'] [Algebra k F']
        (x' : Pt π F') (a : F'), a ≠ 0 → formula m b H x' a = f (supp x'.val) := by
  have W := (geometric_and_arithmetic_setup.arithmetic π).weil L hL
  have O := W.orders m b x
  exact ⟨O.extendsOne w, (O.order 1 one_ne_zero w _).mpr rfl, O.finite 1 one_ne_zero,
    W.hermitian b, fun H => W.exactHeight m b H⟩

/-- (N8) `Big` (the challenge's growth-rate definition) is implied by `Ample` on a proper
integral variety, so `Big π A` is not an unsatisfiable hypothesis. -/
theorem tv_ample_big {k : Type} [Field k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp k) [IsProper π]
    (M : X.Modules) (hM : IsLine M) (ha : Ample M) : Big π M := by
  obtain ⟨L, hL⟩ := Comparison.isLine_iff_exists_representation.mp hM
  have := QuasiCompact.compactSpace_of_compactSpace π
  exact (hL.big_iff π).mpr ((hL.ample_iff.mp ha).big)

end TVReviewNV

#print axioms OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup
#print axioms OAI.NumberTheory.Vojta.truncated_height_inequality
#print axioms OAI.NumberTheory.Vojta.height_bound_on_open
#print axioms OAI.NumberTheory.Vojta.strong_bombieri_lang
#print axioms TVReviewNV.tv_thmA_inner_hyps_satisfiable
#print axioms TVReviewNV.tv_nc_is_divisor
#print axioms TVReviewNV.tv_weil_unique_up_to_bounded
#print axioms TVReviewNV.tv_thmBC_hyps_satisfiable
#print axioms TVReviewNV.tv_pair_resolution_independent
#print axioms TVReviewNV.tv_threshold_genuine
#print axioms TVReviewNV.tv_formula_genuine
#print axioms TVReviewNV.tv_ample_big
