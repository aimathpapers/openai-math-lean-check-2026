import ComparatorChallenges.ThompsonNonamenability
import Mathlib

/-! Statement-fidelity probes for
`OAI.ThompsonNonamenability.thompson_F_nonamenable_composition`. No `sorry`. -/

namespace R3Probe.ThompsonNonamenability

open OAI.ThompsonNonamenability

/-- (P1) `leftPull` really is left translation: `(leftPull h f) g = f (h * g)`. -/
example {G : Type} [Group G] (h g : G) (f : BoundedReal G) : leftPull h f g = f (h * g) := rfl

/-- (P2) The constant `1 : ℓ^∞(G)` used in `normalized` is the constant function `1`. -/
example {G : Type} [Group G] (g : G) : (1 : BoundedReal G) g = 1 := by
  simp [lp.infty_coeFn_one]

/-- (P3) Every finite group admits an `InvariantMean` (the uniform average), so the notion is
satisfiable and `¬ Nonempty (InvariantMean G)` is a genuine (non-vacuous) nonamenability claim. -/
noncomputable def averageMean (G : Type) [Group G] [Fintype G] : InvariantMean G where
  toLinearMap :=
    { toFun := fun f => (Fintype.card G : ℝ)⁻¹ * ∑ g, f g
      map_add' := by
        intro f₁ f₂
        simp only [lp.coeFn_add, Pi.add_apply]
        rw [Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro c f
        simp [Finset.mul_sum, mul_left_comm] }
  positive := by
    intro f hf
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => hf g)
  normalized := by
    simp [lp.infty_coeFn_one]
  left_invariant := by
    intro h f
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)

example : Nonempty (InvariantMean (Multiplicative (ZMod 3))) := ⟨averageMean _⟩

/-- (P4) The identity homeomorphism of `[0,1]` lies in the challenge's carrier `F`
(one piece, knots `0,1`, slope `2^0`): the carrier is nonempty and contains the expected
identity element. -/
def idHomeo : IntervalHomeomorph := ⟨Homeomorph.refl _⟩

theorem idHomeo_mem : StrictMono idHomeo ∧ HasDyadicPLPieces idHomeo := by
  refine ⟨fun a b hab => hab, ⟨?_⟩⟩
  exact
    { pieceCount := 1
      positive := Nat.one_pos
      knots := ![unitIntervalZero, unitIntervalOne]
      strictMono_knots := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        fin_cases i
        change unitIntervalZero < unitIntervalOne
        change (0 : ℝ) < 1
        norm_num
      first := rfl
      last := rfl
      dyadic := by
        intro i
        fin_cases i
        · exact ⟨0, 0, by simp [unitIntervalZero]⟩
        · exact ⟨1, 0, by simp [unitIntervalOne]⟩
      cover := by
        intro x
        refine ⟨0, ?_, ?_⟩
        · change (0 : ℝ) ≤ x
          exact x.2.1
        · change (x : ℝ) ≤ 1
          exact x.2.2
      exponent := fun _ => 0
      affine := by
        intro i x _ _
        fin_cases i
        change (x : ℝ) = (0 : ℝ) + (2 : ℝ) ^ (0 : ℤ) * ((x : ℝ) - 0)
        simp }

/-- (P5) Every element of the carrier fixes `0` and is linear with a power-of-two slope on an
initial interval `[0, c]`, `c > 0`. So the carrier is not "all increasing homeomorphisms"
(e.g. `x ↦ x²`, or any map with slope `3` at `0`, is excluded). -/
theorem linear_near_zero (f : IntervalHomeomorph) (hmono : StrictMono f)
    (hpl : HasDyadicPLPieces f) :
    ∃ c : UnitInterval, 0 < (c : ℝ) ∧ ∃ e : ℤ,
      ∀ x : UnitInterval, x ≤ c → (f x : ℝ) = (2 : ℝ) ^ e * (x : ℝ) := by
  obtain ⟨w⟩ := hpl
  have hf0 : f unitIntervalZero = unitIntervalZero := by
    obtain ⟨y, hy⟩ := f.toHomeomorph.surjective unitIntervalZero
    change f y = unitIntervalZero at hy
    rcases eq_or_lt_of_le (show unitIntervalZero ≤ y from y.2.1) with h | h
    · rw [← h] at hy; exact hy
    · exfalso
      have h1 := hmono h
      rw [hy] at h1
      exact absurd h1 (not_lt.mpr
        (show unitIntervalZero ≤ f unitIntervalZero from (f unitIntervalZero).2.1))
  let i : Fin w.pieceCount := ⟨0, w.positive⟩
  have hi : i.castSucc = 0 := Fin.ext (by simp [i])
  have hk0 : w.knots i.castSucc = unitIntervalZero := by rw [hi]; exact w.first
  refine ⟨w.knots i.succ, ?_, w.exponent i, fun x hx => ?_⟩
  · have := w.strictMono_knots (Fin.castSucc_lt_succ (i := i))
    rw [hk0] at this
    exact this
  · have hx0 : w.knots i.castSucc ≤ x := by rw [hk0]; exact x.2.1
    rw [w.affine i x hx0 hx, hk0, hf0]
    simp [unitIntervalZero]

end R3Probe.ThompsonNonamenability
