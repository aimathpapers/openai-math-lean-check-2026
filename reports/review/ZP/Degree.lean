import ComparatorChallenges.EffectiveZilberPink

/-! ZP checks on the `degree` normalisation of `ComparatorChallenges/EffectiveZilberPink.lean`:
the `Classical.epsilon` choice is forced (Hilbert polynomials are unique), and
`⌊leadingCoeff · (natDegree)!⌋₊` returns the classical degree on standard Hilbert polynomials.
No `sorry`, no `axiom`, no `native_decide`; no challenge theorem is used. -/

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.Effective
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Filter Polynomial

namespace ZPReview

variable {n : ℕ}

/-- Two polynomials agreeing at all large naturals are equal. -/
theorem poly_eq_of_eventually (p q : Polynomial ℚ)
    (h : ∀ᶠ d : ℕ in atTop, p.eval (d : ℚ) = q.eval (d : ℚ)) : p = q := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((N + k : ℕ) : ℚ))
  · intro a b hab
    simp only [Nat.cast_add, add_right_inj, Nat.cast_inj] at hab
    exact hab
  · intro k
    have := hN (N + k) (by omega)
    show Polynomial.IsRoot (p - q) ((N + k : ℕ) : ℚ)
    simp only [Polynomial.IsRoot, eval_sub, this, sub_self]

/-- `degree` is determined by any eventual polynomial for the Hilbert function. -/
theorem degree_of_eventually (s : Set (CP (Fin n))) (q : Polynomial ℚ)
    (hq : ∀ᶠ d : ℕ in atTop, q.eval (d : ℚ) = hilbert s d) :
    Effective.degree s = ⌊q.leadingCoeff * q.natDegree.factorial⌋₊ := by
  have key : ∀ p : Polynomial ℚ, (∀ᶠ d : ℕ in atTop, p.eval (d : ℚ) = hilbert s d) → p = q :=
    fun p hp => poly_eq_of_eventually p q ((hp.and hq).mono fun d h => h.1.trans h.2.symm)
  unfold Effective.degree
  dsimp only
  rw [key (Classical.epsilon fun p : Polynomial ℚ => ∀ᶠ d : ℕ in atTop,
    p.eval (d : ℚ) = hilbert s d) (Classical.epsilon_spec (p := fun p : Polynomial ℚ =>
      ∀ᶠ d : ℕ in atTop, p.eval (d : ℚ) = hilbert s d) ⟨q, hq⟩)]

/-- Constant Hilbert function `1` (a reduced point) gives degree `1`. -/
theorem degree_point_like (s : Set (CP (Fin n))) (h : ∀ d, hilbert s d = 1) :
    Effective.degree s = 1 := by
  rw [degree_of_eventually s (C 1) (Eventually.of_forall fun d => by simp [h d])]
  simp

/-- Hilbert function `2d + 1` (a plane conic) gives degree `2`. -/
theorem degree_conic_like (s : Set (CP (Fin n))) (h : ∀ d, hilbert s d = 2 * d + 1) :
    Effective.degree s = 2 := by
  rw [degree_of_eventually s (C 2 * X + C 1) (Eventually.of_forall fun d => by simp [h d])]
  have hl : (C (2 : ℚ) * X + C 1).leadingCoeff = 2 := leadingCoeff_linear (by norm_num)
  have hn : (C (2 : ℚ) * X + C 1).natDegree = 1 := natDegree_linear (by norm_num)
  rw [hl, hn]
  norm_num

/-- Hilbert function `(d+1)(d+2)/2` (the projective plane) gives degree `1`. -/
theorem degree_plane_like (s : Set (CP (Fin n))) (h : ∀ d, (hilbert s d : ℚ) = (d + 1) * (d + 2) / 2) :
    Effective.degree s = 1 := by
  rw [degree_of_eventually s (C (1 / 2) * X ^ 2 + C (3 / 2) * X + C 1)
    (Eventually.of_forall fun d => by rw [h d]; simp; ring)]
  have hl : (C (1 / 2 : ℚ) * X ^ 2 + C (3 / 2) * X + C 1).leadingCoeff = 1 / 2 :=
    leadingCoeff_quadratic (by norm_num)
  have hn : (C (1 / 2 : ℚ) * X ^ 2 + C (3 / 2) * X + C 1).natDegree = 2 :=
    natDegree_quadratic (by norm_num)
  rw [hl, hn]
  norm_num

/-- The empty set has Hilbert function `0` and degree `0` (fully computed). -/
theorem hilbert_empty (d : ℕ) : hilbert (∅ : Set (CP (Fin n))) d = 0 := by
  unfold hilbert
  dsimp only
  have hE : IsEmpty {v : Fin n → ℂ | ∃ x ∈ @closure _ (projectiveTopology n)
      (∅ : Set (CP (Fin n))), Represents x v} :=
    ⟨fun v => by
      obtain ⟨x, hx, _⟩ := v.2
      rw [@closure_empty _ (projectiveTopology n)] at hx
      exact hx⟩
  have hS : ∀ (W : Submodule ℂ ({v : Fin n → ℂ | ∃ x ∈ @closure _ (projectiveTopology n)
      (∅ : Set (CP (Fin n))), Represents x v} → ℂ)), Subsingleton W :=
    fun W => ⟨fun a b => Subtype.ext (funext fun v => (@IsEmpty.false _ hE v).elim)⟩
  exact @Module.finrank_zero_of_subsingleton ℂ _ _ _ _ _ (hS _)

theorem degree_empty : Effective.degree (∅ : Set (CP (Fin n))) = 0 := by
  rw [degree_of_eventually ∅ 0 (Eventually.of_forall fun d => by simp [hilbert_empty])]
  simp

end ZPReview

#print axioms ZPReview.degree_of_eventually
#print axioms ZPReview.degree_point_like
#print axioms ZPReview.degree_conic_like
#print axioms ZPReview.degree_plane_like
#print axioms ZPReview.degree_empty
