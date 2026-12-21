import Mathlib

/-!
# The irrationality exponent of `π` is `2`: an independent phrasing

Statement only (imports nothing but Mathlib).  Phrased with Mathlib's `LiouvilleWith p x`
("`|x - m/n| < C / n^p` for infinitely many `n`, with `x ≠ m/n`"): `π` is Liouville-with
exponent `2` (Dirichlet), and with no exponent `p > 2`.
-/

open Filter

namespace G9PiStmt

/-- `π` has irrationality exponent exactly `2`, phrased via `LiouvilleWith`. -/
def Statement : Prop :=
  (∀ p : ℝ, 2 < p → ¬ LiouvilleWith p Real.pi) ∧ LiouvilleWith 2 Real.pi

/-- Sanity (i): the first conjunct is a genuine restriction — it fails for the Liouville
constant `∑ 10^(-k!)`. -/
theorem first_conjunct_fails_for_liouvilleNumber :
    ¬ ∀ p : ℝ, 2 < p → ¬ LiouvilleWith p (liouvilleNumber 10) := by
  intro h
  exact h 3 (by norm_num) ((liouville_liouvilleNumber (by norm_num)).liouvilleWith 3)

/-- Every irrational real number is `LiouvilleWith 2` (Dirichlet's approximation theorem). -/
theorem liouvilleWith_two_of_irrational {x : ℝ} (hx : Irrational x) : LiouvilleWith 2 x := by
  refine ⟨1, ?_⟩
  rw [Nat.frequently_atTop_iff_infinite]
  set G : Set ℕ := {n : ℕ | ∃ m : ℤ, x ≠ m / n ∧ |x - m / n| < 1 / (n : ℝ) ^ (2 : ℝ)} with hG
  intro hGfin
  set T : Set ℚ := {q : ℚ | |x - q| < 1 / (q.den : ℝ) ^ 2} with hT
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx
  let g : ℚ → ℤ × ℕ := fun q => (q.num, q.den)
  have hinj : Function.Injective g := by
    intro a b hab
    simp only [g, Prod.mk.injEq] at hab
    rw [← Rat.num_div_den a, ← Rat.num_div_den b, hab.1, hab.2]
  have H : g '' T ⊆ ⋃ d ∈ G, Set.Icc ⌊x * d - d⌋ ⌈x * d + d⌉ ×ˢ ({d} : Set ℕ) := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' : |x - q| < 1 / (q.den : ℝ) ^ 2 := hq
    have hd0 : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
    have hd1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
    have hqcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    have hmemG : q.den ∈ G := by
      refine ⟨q.num, ?_, ?_⟩
      · rw [← hqcast]; exact hx.ne_rat q
      · rw [← hqcast, Real.rpow_two]; exact hq'
    have hlt1 : |x - q| < 1 := by
      refine hq'.trans_le ?_
      rw [div_le_one (by positivity)]
      nlinarith
    -- `|x * d - num| < d`
    have hnum : |x * q.den - q.num| < q.den := by
      have h1 : x * q.den - q.num = (x - q) * q.den := by
        rw [hqcast]; field_simp
      rw [h1, abs_mul, abs_of_pos hd0]
      calc |x - q| * q.den < 1 * q.den := by gcongr
        _ = q.den := one_mul _
    rw [abs_lt] at hnum
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨q.den, hmemG, ⟨?_, ?_⟩, rfl⟩
    · have : (⌊x * q.den - q.den⌋ : ℝ) < q.num :=
        (Int.floor_le _).trans_lt (by linarith)
      exact (Int.cast_lt.mp this).le
    · have : (q.num : ℝ) < ⌈x * q.den + q.den⌉ :=
        (show (q.num : ℝ) < x * q.den + q.den by linarith).trans_le (Int.le_ceil _)
      exact (Int.cast_lt.mp this).le
  refine (Set.Finite.subset ?_ H).of_finite_image hinj.injOn
  exact Set.Finite.biUnion hGfin fun d _ =>
    (Set.finite_Icc _ _).prod (Set.finite_singleton _)

/-- Sanity (ii): the second conjunct holds, by Dirichlet's theorem and irrationality of `π`. -/
theorem second_conjunct : LiouvilleWith 2 Real.pi :=
  liouvilleWith_two_of_irrational irrational_pi

end G9PiStmt
