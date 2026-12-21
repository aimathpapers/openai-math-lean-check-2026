/-
Written by the checking session (not part of the repository under test).

# The Cookson Hills series converges, from `μ(π) = 2`

What is proved.  The Cookson Hills series `∑ sec² n / n³ = ∑ 1 / (n³ cos² n)` (angles in radians)
converges: `cooksonHills`.  (The `n = 0` term is `1 / (0 * 1) = 0` in Lean.)

Status without `μ(π) = 2` (RECALLED from the literature, not checked in this session): convergence
of the Cookson Hills series is listed as open alongside the Flint Hills series (e.g. Alekseyev's
2011 paper on the Flint Hills series discusses both).  Here it follows from any bound
`μ(π) < 5/2` (`cooksonHills_of_not_liouvilleWith`), via the Flint Hills series.

Proof idea.  The crude pointwise bound from `μ(π) = 2` is not enough (it only gives terms
`≪ n^(-1+ε)`); one needs the averaging (spacing) argument.  We do not redo it: the pointwise
inequality
  `|cos n| ≥ |sin n| |cos n| = |sin 2n| / 2`
gives `1 / (n³ cos² n) ≤ 32 / ((2n)³ sin² (2n))`, i.e. every Cookson Hills term is at most `32`
times the Flint Hills term at the even index `2n`.  So the Cookson Hills series is dominated by a
subseries of the Flint Hills series (`cooksonHills_of_flintHills`, Mathlib only), and the Flint
Hills series converges by OpenAI's spacing argument (`OAI.PiExponent.summable_inverse_cube_
integerDistance`, a dyadic-block spacing estimate for `∑ 1 / (q³ ‖qα‖²)`, plus the grouping of
`n` by the nearest multiple of `π`, `OAI.PiExponent.flintHills_summable_of_distance_summable`).
In particular the odd-denominator approximations `|π - 2n/(2k+1)|` never need separate treatment.

Structure.
* `cooksonHills_of_flintHills` (Mathlib only): Flint Hills summable ⟹ Cookson Hills summable.
* `flintHills_of_not_liouvilleWith`, `cooksonHills_of_not_liouvilleWith`: from the Mathlib-only
  hypothesis `¬ LiouvilleWith ν π` for ONE exponent `1 < ν < 5/2` (i.e. `μ(π) < 5/2`).  These reuse
  OpenAI's general (not π-specific in their hypotheses) lemmas
  `OAI.PiExponent.uniform_integerDistance_lower_bound`,
  `OAI.PiExponent.summable_inverse_cube_integerDistance` and
  `OAI.PiExponent.flintHills_summable_of_distance_summable`.
* `cooksonHills_of_irrationalityExponent_two`: hypothesis `∀ p > 2, ¬ LiouvilleWith p π` (the first
  conjunct of `G9PiStmt.Statement` in `Check/PiStatementOnly.lean`).
* `piHyp` discharges that hypothesis from part (1) of `OAI.PiExponent.main` (via
  `not_liouvilleWith_of_lowerBound`, copied verbatim from `Check/PiClosed.lean`), and
  `cooksonHills` (plus `flintHills`) are the unconditional versions.
* The `#guard_msgs` blocks at the end pin the axioms of each theorem to
  `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib
import OAI.NumberTheory.PiExponent.Main
import OAI.NumberTheory.PiExponent.Analysis.FlintConsequence

open Filter

namespace G9Derived.CooksonHills

/-! ### Cookson Hills from Flint Hills (Mathlib only) -/

/-- `sin n ≠ 0` for a positive integer `n` (irrationality of `π`). -/
theorem sin_natCast_ne_zero {n : ℕ} (hn : 0 < n) : Real.sin (n : ℝ) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro k
  by_cases hk : k = 0
  · simpa only [hk, Int.cast_zero, zero_mul, ne_eq, eq_comm, Nat.cast_eq_zero] using hn.ne'
  · simpa only [Int.cast_natCast] using (irrational_pi.intCast_mul hk).ne_int (n : ℤ)

/-- Pointwise comparison: the `n`-th Cookson Hills term is at most `32` times the Flint Hills
term at index `2n`, because `sin² (2n) = 4 sin² n cos² n ≤ 4 cos² n`. -/
theorem cookson_term_le (n : ℕ) :
    1 / ((n : ℝ) ^ 3 * Real.cos n ^ 2) ≤
      32 * (1 / (((2 * n : ℕ) : ℝ) ^ 3 * Real.sin ((2 * n : ℕ) : ℝ) ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hs : Real.sin ((2 * n : ℕ) : ℝ) ≠ 0 := sin_natCast_ne_zero (by omega)
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [hcast] at hs ⊢
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have hcos : Real.cos (n : ℝ) ≠ 0 := by
      intro h0
      apply hs
      rw [Real.sin_two_mul, h0, mul_zero]
    have hP : (0 : ℝ) < (n : ℝ) ^ 3 * Real.cos n ^ 2 :=
      mul_pos (pow_pos hx 3) (sq_pos_of_ne_zero hcos)
    have hQ : (0 : ℝ) < (2 * (n : ℝ)) ^ 3 * Real.sin (2 * (n : ℝ)) ^ 2 :=
      mul_pos (pow_pos (by positivity) 3) (sq_pos_of_ne_zero hs)
    rw [mul_one_div, div_le_div_iff₀ hP hQ, Real.sin_two_mul]
    have key : (2 * (n : ℝ)) ^ 3 * (2 * Real.sin n * Real.cos n) ^ 2 =
        32 * ((n : ℝ) ^ 3 * Real.cos n ^ 2) * Real.sin n ^ 2 := by ring
    rw [one_mul, key]
    calc 32 * ((n : ℝ) ^ 3 * Real.cos n ^ 2) * Real.sin n ^ 2
        ≤ 32 * ((n : ℝ) ^ 3 * Real.cos n ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (by positivity)
      _ = 32 * ((n : ℝ) ^ 3 * Real.cos n ^ 2) := mul_one _

/-- **Cookson Hills from Flint Hills** (Mathlib only): if the Flint Hills series
`∑ 1 / (n³ sin² n)` converges, so does the Cookson Hills series `∑ 1 / (n³ cos² n)`. -/
theorem cooksonHills_of_flintHills
    (h : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2))) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.cos n ^ 2)) := by
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b hab => by
    simpa using hab
  have h2 : Summable (fun n : ℕ =>
      1 / (((2 * n : ℕ) : ℝ) ^ 3 * Real.sin ((2 * n : ℕ) : ℝ) ^ 2)) :=
    h.comp_injective hinj
  exact Summable.of_nonneg_of_le (fun n => by positivity) cookson_term_le (h2.mul_left 32)

/-! ### Conditional versions (hypotheses in Mathlib notions only) -/

/-- `¬ LiouvilleWith ν π` gives an eventual lower bound `q^(-ν) ≤ |π - p/q|` (Mathlib only). -/
theorem eventual_lower_of_not_liouvilleWith {ν : ℝ} (h : ¬ LiouvilleWith ν Real.pi) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → 0 < q → ∀ p : ℤ,
      (q : ℝ) ^ (-ν) ≤ |Real.pi - p / (q : ℝ)| := by
  have hev : ∀ᶠ n : ℕ in atTop,
      ¬ ∃ m : ℤ, Real.pi ≠ m / n ∧ |Real.pi - m / n| < 1 / (n : ℝ) ^ ν :=
    Filter.not_frequently.mp (fun hf => h ⟨1, hf⟩)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun q hq _ p => ?_⟩
  by_contra hlt
  push Not at hlt
  apply hN q hq
  refine ⟨p, ?_, ?_⟩
  · have hne := irrational_pi.ne_rat ((p : ℚ) / (q : ℚ))
    push_cast at hne
    exact hne
  · rwa [Real.rpow_neg (Nat.cast_nonneg q), ← one_div] at hlt

/-- `¬ LiouvilleWith ν π` gives a uniform bound `c q^(1-ν) ≤ ‖q π‖` for all `q ≥ 1` (uses OpenAI's
general lemma `OAI.PiExponent.uniform_integerDistance_lower_bound`, which absorbs the finitely
many small `q` into the constant). -/
theorem uniform_lower_of_not_liouvilleWith {ν : ℝ} (h : ¬ LiouvilleWith ν Real.pi) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - ν) ≤ OAI.PiExponent.integerDistance (q * Real.pi) := by
  obtain ⟨c, hc, -, hb⟩ := OAI.PiExponent.uniform_integerDistance_lower_bound irrational_pi
    (eventual_lower_of_not_liouvilleWith h)
  exact ⟨c, hc, hb⟩

/-- **Flint Hills from `μ(π) < 5/2`**: if `π` is not `LiouvilleWith ν` for one exponent
`1 < ν < 5/2`, the Flint Hills series converges (OpenAI's spacing argument). -/
theorem flintHills_of_not_liouvilleWith {ν : ℝ} (hν1 : 1 < ν) (hν : ν < 5 / 2)
    (h : ¬ LiouvilleWith ν Real.pi) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2)) := by
  obtain ⟨c, hc, hb⟩ := uniform_lower_of_not_liouvilleWith h
  exact OAI.PiExponent.flintHills_summable_of_distance_summable
    (OAI.PiExponent.summable_inverse_cube_integerDistance hc hν1 hν hb)

/-- **Cookson Hills from `μ(π) < 5/2`**: if `π` is not `LiouvilleWith ν` for one exponent
`1 < ν < 5/2`, the Cookson Hills series converges. -/
theorem cooksonHills_of_not_liouvilleWith {ν : ℝ} (hν1 : 1 < ν) (hν : ν < 5 / 2)
    (h : ¬ LiouvilleWith ν Real.pi) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.cos n ^ 2)) :=
  cooksonHills_of_flintHills (flintHills_of_not_liouvilleWith hν1 hν h)

/-- **Cookson Hills, conditional on `μ(π) = 2`** (hypothesis: `π` is not `LiouvilleWith p` for any
`p > 2`; only `p = 9/4` is used). -/
theorem cooksonHills_of_irrationalityExponent_two
    (h : ∀ p : ℝ, 2 < p → ¬ LiouvilleWith p Real.pi) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.cos n ^ 2)) :=
  cooksonHills_of_not_liouvilleWith (ν := 9 / 4) (by norm_num) (by norm_num)
    (h (9 / 4) (by norm_num))

/-! ### Discharging the hypothesis with `OAI.PiExponent.main` -/

/-- An eventual lower bound `q^(-ν) ≤ |x - p/q|` for every `ν > 2` rules out
`LiouvilleWith p x` for every `p > 2`.  (Verbatim copy from `Check/PiClosed.lean`.) -/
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

/-- The hypothesis `∀ p > 2, ¬ LiouvilleWith p π`, from part (1) of `OAI.PiExponent.main`. -/
theorem piHyp : ∀ p : ℝ, 2 < p → ¬ LiouvilleWith p Real.pi :=
  not_liouvilleWith_of_lowerBound OAI.PiExponent.main.1

/-- **The Flint Hills series converges** (unconditional; re-derived through `piHyp`). -/
theorem flintHills : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2)) :=
  flintHills_of_not_liouvilleWith (ν := 9 / 4) (by norm_num) (by norm_num)
    (piHyp (9 / 4) (by norm_num))

/-- **The Cookson Hills series converges**: `∑ 1 / (n³ cos² n) < ∞` (unconditional). -/
theorem cooksonHills : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.cos n ^ 2)) :=
  cooksonHills_of_irrationalityExponent_two piHyp

end G9Derived.CooksonHills

/-- info: 'G9Derived.CooksonHills.cooksonHills_of_flintHills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.CooksonHills.cooksonHills_of_flintHills

/-- info: 'G9Derived.CooksonHills.flintHills_of_not_liouvilleWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.CooksonHills.flintHills_of_not_liouvilleWith

/-- info: 'G9Derived.CooksonHills.cooksonHills_of_not_liouvilleWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.CooksonHills.cooksonHills_of_not_liouvilleWith

/--
info: 'G9Derived.CooksonHills.cooksonHills_of_irrationalityExponent_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms G9Derived.CooksonHills.cooksonHills_of_irrationalityExponent_two

/-- info: 'G9Derived.CooksonHills.piHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.CooksonHills.piHyp

/-- info: 'G9Derived.CooksonHills.flintHills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.CooksonHills.flintHills

/-- info: 'G9Derived.CooksonHills.cooksonHills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.CooksonHills.cooksonHills
