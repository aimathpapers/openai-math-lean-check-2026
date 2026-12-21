import Mathlib
import OAI.NumberTheory.PiExponent.Main

/-!
# Deriving the independent phrasing `G9PiStmt.Statement` from `OAI.PiExponent.main`

The definition of `Check/PiStatementOnly.lean` is copied verbatim below (that file is not built,
so it cannot be imported).

* First conjunct (`¬ LiouvilleWith p π` for `p > 2`): from part (1) of `OAI.PiExponent.main`
  (the eventual lower bound `q^(-ν) ≤ |π - p/q|`), via `LiouvilleWith.frequently_lt_rpow_neg`
  at the intermediate exponent `ν = (2 + p) / 2`.
* Second conjunct (`LiouvilleWith 2 π`): from Dirichlet's approximation theorem
  (`Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational`) and `irrational_pi`; part (2) of
  `OAI.PiExponent.main` is not used (an `sSup = 2` statement does not give exponent `2` itself).
-/

open Filter

namespace G9PiStmt

/-! ### Verbatim copy of the definition of `Check/PiStatementOnly.lean` -/

/-- `π` has irrationality exponent exactly `2`, phrased via `LiouvilleWith`. -/
def Statement : Prop :=
  (∀ p : ℝ, 2 < p → ¬ LiouvilleWith p Real.pi) ∧ LiouvilleWith 2 Real.pi

/-! ### Dirichlet: every irrational is `LiouvilleWith 2` -/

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

/-! ### The derivation -/

/-- An eventual lower bound `q^(-ν) ≤ |x - p/q|` for every `ν > 2` rules out
`LiouvilleWith p x` for every `p > 2`. -/
theorem not_liouvilleWith_of_lowerBound {x : ℝ}
    (hlow : ∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧
      ∀ p q : ℤ, Q ≤ q → (q : ℝ) ^ (-ν) ≤ |x - (p : ℝ) / (q : ℝ)|)
    (p : ℝ) (hp : 2 < p) : ¬ LiouvilleWith p x := by
  intro hL
  set ν : ℝ := (2 + p) / 2 with hν
  have hν2 : 2 < ν := by rw [hν]; linarith
  have hνp : ν < p := by rw [hν]; linarith
  obtain ⟨Q, -, hQ⟩ := hlow ν hν2
  have hfreq := hL.frequently_lt_rpow_neg hνp
  obtain ⟨n, ⟨m, -, hlt⟩, hn⟩ := (hfreq.and_eventually (eventually_ge_atTop Q.toNat)).exists
  have hQn : Q ≤ (n : ℤ) := (Int.self_le_toNat Q).trans (by exact_mod_cast hn)
  have hge := hQ m n hQn
  simp only [Int.cast_natCast] at hge
  exact absurd hlt (not_lt.mpr hge)

/-- `G9PiStmt.Statement` follows from (the statement of) `OAI.PiExponent.main`. -/
theorem statement_of_main
    (hmain : (∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧
      ∀ p q : ℤ, Q ≤ q →
        (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) ∧
      sSup {ν : ℝ | 0 < ν ∧
        Set.Infinite {r : ℚ | 2 ≤ r.den ∧
          0 < |Real.pi - (r : ℝ)| ∧
          |Real.pi - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} = 2) :
    Statement :=
  ⟨not_liouvilleWith_of_lowerBound hmain.1, liouvilleWith_two_of_irrational irrational_pi⟩

/-- The independent phrasing, closed using the OpenAI theorem `OAI.PiExponent.main`. -/
theorem pi_closed : Statement :=
  statement_of_main OAI.PiExponent.main

/-- info: 'G9PiStmt.pi_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pi_closed

end G9PiStmt
