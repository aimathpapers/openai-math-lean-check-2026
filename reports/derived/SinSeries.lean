/-
Written by the checking session (not part of the repository under test).

# The generalized Flint Hills series `∑ 1 / (n^a |sin n|^b)`, from `μ(π) = 2`

What is proved.  For real `a` and real `b ≥ 0` (real powers `Real.rpow`, angles in radians),
  `Summable (fun n : ℕ => 1 / ((n : ℝ) ^ a * |Real.sin n| ^ b)) ↔ max 1 b < a`
(`summable_iff`).  (The `n = 0` term is a finite real number, irrelevant for summability.)
This is the statement of Corollary "Generalized Flint–Hills series" (`series:generalized`) in
OpenAI's preprint "The irrationality exponent of π is 2" (`build/sections/series.tex`), there for
`a, b > 0`; it is not formalized in OpenAI's Lean library, which only has the case `a = 3, b = 2`.

Proof.
* Divergence (`lt_of_summable`, Mathlib only, needs only the irrationality of `π`).
  - `a ≤ 1`: `|sin n|^b ≤ 1` and `n^a ≤ n`, so the terms are `≥ 1/n` (harmonic series).
  - `a ≤ b`: Dirichlet (`Real.exists_int_int_abs_mul_sub_le`) gives, for every `N`, a positive
    integer `j ≥ N` and `k ≥ 1` with `|kπ - j| ≤ 1/(n+1) < 1/k`, where `n` is chosen so large that
    `1/(n+1)` is below `min {|sin i| : 1 ≤ i < N}` (this forces `j ≥ N`).  Then `|sin j| ≤ 5/j`,
    so the `j`-th term is `≥ 5^(-b) j^(b-a) ≥ 5^(-b)`: the terms do not tend to `0`.
* Convergence (`summable_of_uniform_lower`), for `a > max 1 b`.  Put `g = a - max 1 b`,
  `ν = 2 + g/(4(b+1))`, `s = max 1 b + g/4`.  From `μ(π) = 2`: `‖qπ‖ ≥ c q^(1-ν)` for all `q ≥ 1`.
  - Spacing (`block_sum`): on the dyadic block `K ≤ q < 2K` the residues of `qπ` are
    `d`-separated and `≥ d` away from `0`, `d = c (2K)^(1-ν)` (OpenAI's general lemmas
    `centeredResidue_separation`, `integerDistance_block_lower`).  On each half-circle the sorted
    distances are `≥ d, 2d, 3d, …` (OpenAI's `FiniteSpacing.lower_bound_of_spacing`; our
    `sum_le_of_spacing_*` generalize OpenAI's `sum_inv_sq_le_two_div_sq_*` from the exponent `2`
    to any real `b ≥ 0`).  Hence the block sum of `1/(q^a ‖qπ‖^b)` is
    `≤ K^(-a) · 2 d^(-b) ∑_{j ≤ K} j^(-b) ≤ K^(-a) · 2 d^(-b) K^(s-b) ζ(s) = M · K^(s - a + (ν-2) b)`
    using `j^(-b) ≤ K^(s-b) j^(-s)`, and the exponent `s - a + (ν-2) b ≤ -g/4` is negative.
  - Summing the geometric block bounds over `K = 2^k` (OpenAI's `summable_of_dyadic_geometric`)
    gives `∑ 1/(q^a ‖qπ‖^b) < ∞` (`summable_distance`, for an arbitrary real `α` in place of `π`).
  - Grouping `n` by the nearest multiple `qπ` (OpenAI's `sineGroup`, at most 4 integers per group,
    `|sin n| ≥ (2/π) ‖qπ‖`, `q ≤ n`) transfers this to `∑ 1/(n^a |sin n|^b)` (`summable_sin_of_distance`).

Structure.
* Mathlib only: `lt_of_summable` (divergence direction, unconditional).
* Conditional (hypothesis in Mathlib notions only): `summable_of_irrationalityExponent_two` and
  `summable_iff_of_irrationalityExponent_two`, hypothesis `∀ p > 2, ¬ LiouvilleWith p π` (the first
  conjunct of `G9PiStmt.Statement` in `Check/PiStatementOnly.lean`).  Their proofs reuse OpenAI's
  general lemmas listed above (none of which assumes anything about `π` beyond what is stated in
  their hypotheses) and OpenAI's `uniform_integerDistance_lower_bound`.
* `piHyp` discharges the hypothesis from part (1) of `OAI.PiExponent.main` (via
  `not_liouvilleWith_of_lowerBound`, copied verbatim from `Check/PiClosed.lean`);
  `summable_iff` and `summable_of_lt` are the unconditional versions.
* The `#guard_msgs` blocks at the end pin the axioms of each theorem to
  `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib
import OAI.NumberTheory.PiExponent.Main
import OAI.NumberTheory.PiExponent.Analysis.FlintConsequence

open Filter

namespace G9Derived.SinSeries

/-! ### Divergence (Mathlib only) -/

/-- `sin n ≠ 0` for a positive integer `n` (irrationality of `π`). -/
theorem sin_natCast_ne_zero {n : ℕ} (hn : 0 < n) : Real.sin (n : ℝ) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro k
  by_cases hk : k = 0
  · simpa only [hk, Int.cast_zero, zero_mul, ne_eq, eq_comm, Nat.cast_eq_zero] using hn.ne'
  · simpa only [Int.cast_natCast] using (irrational_pi.intCast_mul hk).ne_int (n : ℤ)

/-- For `a ≤ 1` (and `b ≥ 0`) the series diverges: its terms are at least `1/n`. -/
theorem not_summable_of_le_one {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ 1) :
    ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) ^ a * |Real.sin n| ^ b)) := by
  intro hs
  apply Real.not_summable_one_div_natCast
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, div_zero]
    positivity
  · have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < (n : ℝ) ^ a * |Real.sin n| ^ b :=
      mul_pos (Real.rpow_pos_of_pos (by linarith) a)
        (Real.rpow_pos_of_pos (abs_pos.mpr (sin_natCast_ne_zero hn)) b)
    apply one_div_le_one_div_of_le hpos
    calc (n : ℝ) ^ a * |Real.sin n| ^ b ≤ (n : ℝ) ^ (1 : ℝ) * 1 :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx ha)
            (Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) hb)
            (by positivity) (by positivity)
      _ = n := by rw [Real.rpow_one, mul_one]

/-- `|sin i|` is bounded below on the finitely many integers `1 ≤ i < N`. -/
theorem exists_sin_lower (N : ℕ) :
    ∃ m : ℝ, 0 < m ∧ ∀ i : ℕ, 0 < i → i < N → m ≤ |Real.sin i| := by
  induction N with
  | zero => exact ⟨1, one_pos, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨m, hm, hmN⟩ := ih
    rcases Nat.eq_zero_or_pos N with hN | hN
    · exact ⟨m, hm, fun i hi hiN => by omega⟩
    · refine ⟨min m |Real.sin N|, lt_min hm (abs_pos.mpr (sin_natCast_ne_zero hN)),
        fun i hi hiN => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hiN with h | rfl
      · exact (min_le_left _ _).trans (hmN i hi h)
      · exact min_le_right _ _

/-- **Dirichlet**: for every `N` there is an integer `j ≥ N`, `j > 0`, with `|sin j| ≤ 5 / j`. -/
theorem exists_large_sin_small (N : ℕ) :
    ∃ j : ℕ, N ≤ j ∧ 0 < j ∧ |Real.sin j| ≤ 5 / j := by
  obtain ⟨m, hm, hmN⟩ := exists_sin_lower N
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm
  obtain ⟨j, k, hk0, hkn, hjk⟩ :=
    Real.exists_int_int_abs_mul_sub_le Real.pi (show 0 < n + 1 by omega)
  push_cast at hkn hjk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkn' : (k : ℝ) ≤ n + 1 := by exact_mod_cast hkn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set δ : ℝ := 1 / ((n : ℝ) + 1 + 1) with hδ
  have hδhalf : δ ≤ 1 / 2 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδm : δ < m :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
  have hδk : δ ≤ 1 / k := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hjk' := abs_le.mp hjk
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hjpos : (0 : ℝ) < j := by nlinarith
  have hj0 : 0 < j := by exact_mod_cast hjpos
  have hk0' : 0 ≤ k := hk0.le
  have hJ : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hj0.le]
  have hK : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0']
  have hJ0 : 0 < j.toNat := by omega
  -- `|sin j| ≤ |j - kπ| ≤ δ`
  have hsin : |Real.sin (j.toNat : ℝ)| ≤ δ := by
    have h1 : |Real.sin (j.toNat : ℝ)| =
        |Real.sin ((j.toNat : ℝ) - (k.toNat : ℝ) * Real.pi)| := by
      rw [Real.sin_sub_nat_mul_pi, abs_mul, abs_pow]
      norm_num
    rw [h1]
    refine Real.abs_sin_le_abs.trans ?_
    rw [hJ, hK, abs_sub_comm]
    exact hjk
  refine ⟨j.toNat, ?_, hJ0, ?_⟩
  · by_contra hlt
    push Not at hlt
    have := hmN j.toNat hJ0 hlt
    linarith
  · -- `j ≤ kπ + 1/2 ≤ 5k`, so `δ ≤ 1/k ≤ 5/j`
    have hj5k : (j : ℝ) ≤ 5 * k := by nlinarith
    refine hsin.trans (hδk.trans ?_)
    rw [hJ, div_le_div_iff₀ (by linarith) hjpos]
    linarith

/-- For `a ≤ b` (and `b ≥ 0`) the series diverges: infinitely many terms are `≥ 5^(-b)`. -/
theorem not_summable_of_le {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ b) :
    ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) ^ a * |Real.sin n| ^ b)) := by
  intro hs
  have hT := hs.tendsto_atTop_zero
  have hc : (0 : ℝ) < 1 / (5 : ℝ) ^ b := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hT.eventually (gt_mem_nhds hc))
  obtain ⟨j, hjN, hj0, hsin⟩ := exists_large_sin_small N
  have hlt := hN j hjN
  apply lt_irrefl (1 / (5 : ℝ) ^ b)
  refine lt_of_le_of_lt ?_ hlt
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hjpos : (0 : ℝ) < j := by linarith
  have hpos : 0 < (j : ℝ) ^ a * |Real.sin j| ^ b :=
    mul_pos (Real.rpow_pos_of_pos hjpos a)
      (Real.rpow_pos_of_pos (abs_pos.mpr (sin_natCast_ne_zero hj0)) b)
  apply one_div_le_one_div_of_le hpos
  calc (j : ℝ) ^ a * |Real.sin j| ^ b ≤ (j : ℝ) ^ a * (5 / (j : ℝ)) ^ b :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hsin hb) (by positivity)
    _ = (5 : ℝ) ^ b * (j : ℝ) ^ (a - b) := by
        rw [Real.div_rpow (by norm_num) hjpos.le, Real.rpow_sub hjpos]
        ring
    _ ≤ (5 : ℝ) ^ b * 1 :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hjR (by linarith))
          (by positivity)
    _ = (5 : ℝ) ^ b := mul_one _

/-- **Divergence direction** (Mathlib only): if the series converges then `max 1 b < a`. -/
theorem lt_of_summable {a b : ℝ} (hb : 0 ≤ b)
    (hs : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ a * |Real.sin n| ^ b))) : max 1 b < a := by
  by_contra h
  rcases le_max_iff.mp (not_lt.mp h) with h1 | h2
  · exact not_summable_of_le_one hb h1 hs
  · exact not_summable_of_le hb h2 hs

/-! ### Spacing estimates for a general exponent `b ≥ 0`
(generalizing `OAI.PiExponent.FiniteSpacing.sum_inv_sq_le_two_div_sq_*` from the exponent `2`) -/

/-- If `x 0 < x 1 < …` (indexed by `Fin N`) are `≥ d` and `d`-separated, then
`∑ 1 / x_i^b ≤ ∑_{k < N} 1 / ((k+1) d)^b`. -/
theorem sum_le_of_spacing_fin {N : ℕ} (x : Fin N → ℝ) {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b)
    (hmin : ∀ i, d ≤ x i) (hsep : ∀ i j, i < j → d ≤ x j - x i) :
    (∑ i, 1 / (x i) ^ b) ≤ ∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1) * d) ^ b := by
  have hlower := OAI.PiExponent.FiniteSpacing.lower_bound_of_spacing x hmin hsep
  calc (∑ i, 1 / (x i) ^ b) ≤ ∑ i : Fin N, 1 / (((i.val : ℝ) + 1) * d) ^ b := by
        apply Finset.sum_le_sum
        intro i _
        have hpos : 0 < ((i.val : ℝ) + 1) * d := by positivity
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos b)
          (Real.rpow_le_rpow hpos.le (hlower i) hb)
    _ = ∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1) * d) ^ b :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ => 1 / (((k : ℝ) + 1) * d) ^ b) N

/-- Finset version of `sum_le_of_spacing_fin`. -/
theorem sum_le_of_spacing_finset (s : Finset ℝ) {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b)
    (hmin : ∀ x ∈ s, d ≤ x)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ |x - y|) :
    (∑ x ∈ s, 1 / x ^ b) ≤ ∑ k ∈ Finset.range s.card, 1 / (((k : ℝ) + 1) * d) ^ b := by
  classical
  let e := s.orderEmbOfFin rfl
  have hmem : ∀ i, e i ∈ s := fun i => s.orderEmbOfFin_mem rfl i
  have hstep : ∀ i j, i < j → d ≤ e j - e i := by
    intro i j hij
    have hij' : e i < e j := e.strictMono hij
    have h := hsep (e j) (hmem j) (e i) (hmem i) (ne_of_gt hij')
    rwa [abs_of_pos (sub_pos.mpr hij')] at h
  have hbound := sum_le_of_spacing_fin e hd hb (fun i => hmin (e i) (hmem i)) hstep
  have hsum : (∑ i : Fin s.card, 1 / (e i) ^ b) = ∑ x ∈ s, 1 / x ^ b := by
    have himage : Finset.univ.image e = s := s.image_orderEmbOfFin_univ rfl
    calc
      _ = ∑ y ∈ Finset.univ.image e, 1 / y ^ b :=
        (Finset.sum_image e.injective.injOn).symm
      _ = _ := congrArg (fun t : Finset ℝ => ∑ y ∈ t, 1 / y ^ b) himage
  rwa [hsum] at hbound

/-- Indexed version of `sum_le_of_spacing_finset`. -/
theorem sum_le_of_spacing_indexed {ι : Type*} (rows : Finset ι) (x : ι → ℝ) {d b : ℝ}
    (hd : 0 < d) (hb : 0 ≤ b)
    (hmin : ∀ i ∈ rows, d ≤ x i)
    (hsep : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → d ≤ |x i - x j|) :
    (∑ i ∈ rows, 1 / (x i) ^ b) ≤
      ∑ k ∈ Finset.range rows.card, 1 / (((k : ℝ) + 1) * d) ^ b := by
  classical
  have hinj : Set.InjOn x (rows : Set ι) := by
    intro i hi j hj h
    by_contra hij
    have hs := hsep i hi j hj hij
    rw [h, sub_self, abs_zero] at hs
    exact (not_le_of_gt hd) hs
  have h := sum_le_of_spacing_finset (rows.image x) hd hb
    (by intro a ha; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; exact hmin i hi)
    (by
      intro a ha c hc hac
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      exact hsep i hi j hj (fun hij => hac (congrArg x hij)))
  rwa [Finset.sum_image hinj, Finset.card_image_of_injOn hinj] at h

/-! ### Convergence of `∑ 1 / (q^a ‖qα‖^b)` under a uniform lower bound for `‖qα‖` -/

section Convergence

open OAI.PiExponent

theorem distTerm_nonneg (α a b : ℝ) (q : ℕ) :
    0 ≤ 1 / ((q : ℝ) ^ a * integerDistance ((q : ℝ) * α) ^ b) :=
  one_div_nonneg.mpr (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) a)
    (Real.rpow_nonneg (integerDistance_nonneg _) b))

/-- **Dyadic block estimate.**  If `‖qα‖ ≥ c q^(1-ν)` for all `q ≥ 1` (`ν > 1`), then for `K ≥ 1`,
with `d = c (2K)^(1-ν)`,
`∑_{K ≤ q < 2K} 1 / (q^a ‖qα‖^b) ≤ K^(-a) · 2 ∑_{k < K} 1 / ((k+1) d)^b`. -/
theorem block_sum {α c ν a b : ℝ} (hc : 0 < c) (hν : 1 < ν) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlower : ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - ν) ≤ integerDistance ((q : ℝ) * α))
    {K : ℕ} (hK : 0 < K) :
    (∑ q ∈ Finset.Ico K (2 * K), 1 / ((q : ℝ) ^ a * integerDistance ((q : ℝ) * α) ^ b)) ≤
      (1 / (K : ℝ) ^ a) * (2 * ∑ k ∈ Finset.range K,
        1 / (((k : ℝ) + 1) * (c * (2 * (K : ℝ)) ^ (1 - ν))) ^ b) := by
  classical
  set rows := Finset.Ico K (2 * K) with hrows
  set d : ℝ := c * (2 * (K : ℝ)) ^ (1 - ν) with hd_def
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hd : 0 < d := mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
  have hmin : ∀ q ∈ rows, d ≤ integerDistance ((q : ℝ) * α) :=
    fun q hq => integerDistance_block_lower hc hν hlower hK hq
  have hsep : ∀ q ∈ rows, ∀ r ∈ rows, q ≠ r →
      d ≤ |centeredResidue α q - centeredResidue α r| := by
    intro q hq r hr hqr
    rcases lt_or_gt_of_ne hqr with hqr | hrq
    · simpa only [abs_sub_comm] using centeredResidue_separation hc hν hlower hq hr hqr
    · exact centeredResidue_separation hc hν hlower hr hq hrq
  -- step 1: `q^a ≥ K^a`
  have hstep1 : (∑ q ∈ rows, 1 / ((q : ℝ) ^ a * integerDistance ((q : ℝ) * α) ^ b)) ≤
      ∑ q ∈ rows, (1 / (K : ℝ) ^ a) * (1 / integerDistance ((q : ℝ) * α) ^ b) := by
    apply Finset.sum_le_sum
    intro q hq
    have hKq : (K : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Ico.mp hq).1
    have hDpos : 0 < integerDistance ((q : ℝ) * α) := hd.trans_le (hmin q hq)
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le
      (mul_pos (Real.rpow_pos_of_pos hKpos a) (Real.rpow_pos_of_pos hDpos b))
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hKpos.le hKq ha)
        (Real.rpow_nonneg hDpos.le b))
  -- step 2: split by the sign of the centered residue; each half is a spaced family
  have hpos := sum_le_of_spacing_indexed
    (rows.filter fun q => 0 ≤ centeredResidue α q)
    (fun q => integerDistance ((q : ℝ) * α)) hd hb
    (fun q hq => hmin q (Finset.mem_filter.mp hq).1)
    (by
      intro q hq r hr hqr
      change d ≤ abs (abs (centeredResidue α q) - abs (centeredResidue α r))
      rw [abs_of_nonneg (Finset.mem_filter.mp hq).2,
        abs_of_nonneg (Finset.mem_filter.mp hr).2]
      exact hsep q (Finset.mem_filter.mp hq).1 r (Finset.mem_filter.mp hr).1 hqr)
  have hneg := sum_le_of_spacing_indexed
    (rows.filter fun q => ¬ 0 ≤ centeredResidue α q)
    (fun q => integerDistance ((q : ℝ) * α)) hd hb
    (fun q hq => hmin q (Finset.mem_filter.mp hq).1)
    (by
      intro q hq r hr hqr
      change d ≤ abs (abs (centeredResidue α q) - abs (centeredResidue α r))
      rw [abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hq).2),
        abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hr).2), neg_sub_neg, abs_sub_comm]
      exact hsep q (Finset.mem_filter.mp hq).1 r (Finset.mem_filter.mp hr).1 hqr)
  have hcard : rows.card = K := by
    rw [hrows, Nat.card_Ico]
    omega
  have hmono : ∀ n ≤ K, (∑ k ∈ Finset.range n, 1 / (((k : ℝ) + 1) * d) ^ b) ≤
      ∑ k ∈ Finset.range K, 1 / (((k : ℝ) + 1) * d) ^ b := fun n hn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun _ _ _ => by positivity)
  have hc1 := hmono _
    ((Finset.card_filter_le rows (fun q => 0 ≤ centeredResidue α q)).trans hcard.le)
  have hc2 := hmono _
    ((Finset.card_filter_le rows (fun q => ¬ 0 ≤ centeredResidue α q)).trans hcard.le)
  calc _ ≤ _ := hstep1
    _ = (1 / (K : ℝ) ^ a) * ∑ q ∈ rows, 1 / integerDistance ((q : ℝ) * α) ^ b := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Finset.sum_filter_add_sum_filter_not rows (fun q => 0 ≤ centeredResidue α q)]
        linarith

/-- `((2 : ℝ) ^ k) ^ e = ((2 : ℝ) ^ e) ^ k` (generalizing `OAI.PiExponent.dyadic_rpow_eq_geometric`). -/
theorem two_pow_rpow_eq (e : ℝ) (k : ℕ) : ((2 : ℝ) ^ k) ^ e = ((2 : ℝ) ^ e) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- **Summability of `∑ 1 / (q^a ‖qα‖^b)`.**  If `‖qα‖ ≥ c q^(1-ν)` for all `q ≥ 1` (`ν > 1`),
and `s > 1` with `b ≤ s` and `s - a + (ν - 2) b < 0`, then `∑_q 1 / (q^a ‖qα‖^b)` converges. -/
theorem summable_distance {α c ν a b s : ℝ} (hc : 0 < c) (hν : 1 < ν) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 1 < s) (hbs : b ≤ s) (he : s - a + (ν - 2) * b < 0)
    (hlower : ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - ν) ≤ integerDistance ((q : ℝ) * α)) :
    Summable (fun q : ℕ => 1 / ((q : ℝ) ^ a * integerDistance ((q : ℝ) * α) ^ b)) := by
  have hZs : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ s) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  set Z : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ s with hZ
  set e : ℝ := s - a + (ν - 2) * b with he_def
  set M : ℝ := 2 * Z / (c ^ b * (2 : ℝ) ^ ((1 - ν) * b)) with hM
  apply summable_of_dyadic_geometric (M := M) (r := (2 : ℝ) ^ e)
    (fun q _ => distTerm_nonneg α a b q) (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he)
  intro k
  have hK : 0 < 2 ^ k := pow_pos (by norm_num : (0 : ℕ) < 2) k
  have hblock := block_sum hc hν ha hb hlower hK
  have hend : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
  rw [hend] at hblock
  refine hblock.trans ?_
  set Kr : ℝ := ((2 ^ k : ℕ) : ℝ) with hKr_def
  have hKr : 0 < Kr := by rw [hKr_def]; exact_mod_cast hK
  set d : ℝ := c * (2 * Kr) ^ (1 - ν) with hd_def
  have hd : 0 < d := mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
  -- the inner sum: `∑_{j<K} 1/((j+1) d)^b ≤ d^(-b) K^(s-b) Z`
  have hinner : (∑ j ∈ Finset.range (2 ^ k), 1 / (((j : ℝ) + 1) * d) ^ b) ≤
      (1 / d ^ b) * (Kr ^ (s - b) * Z) := by
    have hterm : ∀ j ∈ Finset.range (2 ^ k), 1 / (((j : ℝ) + 1) * d) ^ b ≤
        (1 / d ^ b) * (Kr ^ (s - b) * (1 / ((j : ℝ) + 1) ^ s)) := by
      intro j hj
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hjK : (j : ℝ) + 1 ≤ Kr := by
        rw [hKr_def]
        exact_mod_cast Finset.mem_range.mp hj
      have hA : 0 < ((j : ℝ) + 1) ^ b := Real.rpow_pos_of_pos hj1 b
      have hB : 0 < ((j : ℝ) + 1) ^ (s - b) := Real.rpow_pos_of_pos hj1 _
      have hBC : ((j : ℝ) + 1) ^ (s - b) ≤ Kr ^ (s - b) :=
        Real.rpow_le_rpow hj1.le hjK (by linarith)
      have hsplit : ((j : ℝ) + 1) ^ s = ((j : ℝ) + 1) ^ b * ((j : ℝ) + 1) ^ (s - b) := by
        rw [← Real.rpow_add hj1]
        congr 1
        ring
      have hdb : 0 < d ^ b := Real.rpow_pos_of_pos hd b
      rw [Real.mul_rpow hj1.le hd.le, hsplit]
      calc 1 / (((j : ℝ) + 1) ^ b * d ^ b)
          = (1 / d ^ b) * (((j : ℝ) + 1) ^ (s - b) *
              (1 / (((j : ℝ) + 1) ^ b * ((j : ℝ) + 1) ^ (s - b)))) := by
            field_simp
        _ ≤ (1 / d ^ b) * (Kr ^ (s - b) *
              (1 / (((j : ℝ) + 1) ^ b * ((j : ℝ) + 1) ^ (s - b)))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hBC (by positivity)
    calc _ ≤ ∑ j ∈ Finset.range (2 ^ k),
          (1 / d ^ b) * (Kr ^ (s - b) * (1 / ((j : ℝ) + 1) ^ s)) := Finset.sum_le_sum hterm
      _ = (1 / d ^ b) * (Kr ^ (s - b) *
            ∑ j ∈ Finset.range (2 ^ k), 1 / ((j : ℝ) + 1) ^ s) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ (1 / d ^ b) * (Kr ^ (s - b) * Z) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hZs.sum_le_tsum _ (fun j _ => by positivity)
  -- the algebra: `K^(-a) · 2 · d^(-b) K^(s-b) Z = M · K^e`
  have hdb : d ^ b = c ^ b * (2 : ℝ) ^ ((1 - ν) * b) * Kr ^ ((1 - ν) * b) := by
    rw [hd_def, Real.mul_rpow hc.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hKr.le]
    ring
  have hexp : Kr ^ e * (Kr ^ a * Kr ^ ((1 - ν) * b)) = Kr ^ (s - b) := by
    rw [← Real.rpow_add hKr, ← Real.rpow_add hKr]
    congr 1
    rw [he_def]
    ring
  have hgeo : ((2 : ℝ) ^ e) ^ k = Kr ^ e := by
    rw [hKr_def, ← two_pow_rpow_eq]
    push_cast
    rfl
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun j => by positivity)
  have hKa : 0 < Kr ^ a := Real.rpow_pos_of_pos hKr a
  have hKe : 0 < Kr ^ e := Real.rpow_pos_of_pos hKr e
  have hKnb : 0 < Kr ^ ((1 - ν) * b) := Real.rpow_pos_of_pos hKr _
  have hcb : 0 < c ^ b := Real.rpow_pos_of_pos hc b
  have h2b : 0 < (2 : ℝ) ^ ((1 - ν) * b) := Real.rpow_pos_of_pos (by norm_num) _
  calc (1 / Kr ^ a) * (2 * ∑ j ∈ Finset.range (2 ^ k), 1 / (((j : ℝ) + 1) * d) ^ b)
      ≤ (1 / Kr ^ a) * (2 * ((1 / d ^ b) * (Kr ^ (s - b) * Z))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = M * ((2 : ℝ) ^ e) ^ k := by
        rw [hgeo, hdb, ← hexp, hM]
        field_simp

/-- Pointwise comparison for `n ≥ 2`, with `q = sineGroup n` the nearest `q` to `n / π`:
`q ≤ n` and `|sin n| ≥ (2/π) ‖qπ‖`, so `1/(n^a |sin n|^b) ≤ (π/2)^b / (q^a ‖qπ‖^b)`. -/
theorem term_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    1 / ((n : ℝ) ^ a * |Real.sin n| ^ b) ≤
      (1 / (2 / Real.pi) ^ b) * (1 / ((sineGroup n : ℝ) ^ a *
        integerDistance ((sineGroup n : ℝ) * Real.pi) ^ b)) := by
  have hqN := sineGroup_pos hn
  have hq : (0 : ℝ) < sineGroup n := by exact_mod_cast hqN
  have hD : 0 < integerDistance ((sineGroup n : ℝ) * Real.pi) :=
    integerDistance_mul_pos irrational_pi hqN
  have hqle : (sineGroup n : ℝ) ≤ n := by
    have h := sineGroup_lower hn
    nlinarith [Real.pi_gt_three]
  have hlow := abs_sin_lower_integerDistance n
  have h2pi : 0 < 2 / Real.pi := by positivity
  have hpos : 0 < (2 / Real.pi) ^ b *
      ((sineGroup n : ℝ) ^ a * integerDistance ((sineGroup n : ℝ) * Real.pi) ^ b) :=
    mul_pos (Real.rpow_pos_of_pos h2pi b)
      (mul_pos (Real.rpow_pos_of_pos hq a) (Real.rpow_pos_of_pos hD b))
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le hpos
  calc (2 / Real.pi) ^ b *
        ((sineGroup n : ℝ) ^ a * integerDistance ((sineGroup n : ℝ) * Real.pi) ^ b)
      = (sineGroup n : ℝ) ^ a *
          ((2 / Real.pi) * integerDistance ((sineGroup n : ℝ) * Real.pi)) ^ b := by
        rw [Real.mul_rpow h2pi.le hD.le]
        ring
    _ ≤ (n : ℝ) ^ a * |Real.sin n| ^ b :=
        mul_le_mul (Real.rpow_le_rpow hq.le hqle ha)
          (Real.rpow_le_rpow (by positivity) hlow hb) (by positivity) (by positivity)

/-- **Transfer to the sine series** (grouping `n` by the nearest multiple of `π`, OpenAI's
`sineGroup`, at most 4 integers per group): `∑ 1/(q^a ‖qπ‖^b) < ∞` implies
`∑ 1/(n^a |sin n|^b) < ∞` (`a, b ≥ 0`). -/
theorem summable_sin_of_distance {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ a * integerDistance ((q : ℝ) * Real.pi) ^ b))) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ a * |Real.sin n| ^ b)) := by
  have hC := h.mul_left (1 / (2 / Real.pi) ^ b)
  have hcomp := summable_sineGroup_comp
    (fun q => mul_nonneg (by positivity) (distTerm_nonneg Real.pi a b q)) hC
  apply (summable_nat_add_iff 2).mp
  exact Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => term_le ha hb (show 2 ≤ n + 2 by omega)) ((summable_nat_add_iff 2).mpr hcomp)

/-- **Convergence direction**, from a uniform lower bound `‖qπ‖ ≥ c_ν q^(1-ν)` for every `ν > 2`. -/
theorem summable_of_uniform_lower
    (hlow : ∀ ν : ℝ, 2 < ν → ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - ν) ≤ integerDistance (q * Real.pi))
    {a b : ℝ} (hb : 0 ≤ b) (hab : max 1 b < a) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ a * |Real.sin n| ^ b)) := by
  set g : ℝ := a - max 1 b with hg_def
  have hg : 0 < g := by rw [hg_def]; linarith
  have h1 : (1 : ℝ) ≤ max 1 b := le_max_left 1 b
  have hbm : b ≤ max 1 b := le_max_right 1 b
  set ε : ℝ := g / (4 * (b + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hεb : ε * b ≤ g / 4 := by
    rw [hε_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨c, hc, hlower⟩ := hlow (2 + ε) (by linarith)
  exact summable_sin_of_distance (by linarith) hb
    (summable_distance (s := max 1 b + g / 4) hc (by linarith) (by linarith) hb
      (by linarith) (by linarith) (by nlinarith) hlower)

end Convergence

/-! ### Conditional versions (hypothesis in Mathlib notions only) -/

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

/-- `¬ LiouvilleWith ν π` gives `c q^(1-ν) ≤ ‖q π‖` for all `q ≥ 1` (OpenAI's general lemma
`OAI.PiExponent.uniform_integerDistance_lower_bound` absorbs the small `q`). -/
theorem uniform_lower_of_not_liouvilleWith {ν : ℝ} (h : ¬ LiouvilleWith ν Real.pi) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - ν) ≤ OAI.PiExponent.integerDistance (q * Real.pi) := by
  obtain ⟨c, hc, -, hb⟩ := OAI.PiExponent.uniform_integerDistance_lower_bound irrational_pi
    (eventual_lower_of_not_liouvilleWith h)
  exact ⟨c, hc, hb⟩

/-- **Convergence, conditional on `μ(π) = 2`**: if `π` is not `LiouvilleWith p` for any `p > 2`,
then `∑ 1 / (n^a |sin n|^b)` converges whenever `b ≥ 0` and `a > max 1 b`. -/
theorem summable_of_irrationalityExponent_two
    (h : ∀ p : ℝ, 2 < p → ¬ LiouvilleWith p Real.pi) {a b : ℝ} (hb : 0 ≤ b)
    (hab : max 1 b < a) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ a * |Real.sin n| ^ b)) :=
  summable_of_uniform_lower (fun ν hν => uniform_lower_of_not_liouvilleWith (h ν hν)) hb hab

/-- **The criterion, conditional on `μ(π) = 2`**: for real `a` and real `b ≥ 0`,
`∑ 1 / (n^a |sin n|^b)` converges iff `a > max 1 b`. -/
theorem summable_iff_of_irrationalityExponent_two
    (h : ∀ p : ℝ, 2 < p → ¬ LiouvilleWith p Real.pi) (a b : ℝ) (hb : 0 ≤ b) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ a * |Real.sin n| ^ b)) ↔ max 1 b < a :=
  ⟨lt_of_summable hb, summable_of_irrationalityExponent_two h hb⟩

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

/-- **Convergence** (unconditional): `∑ 1 / (n^a |sin n|^b)` converges for `b ≥ 0`,
`a > max 1 b`. -/
theorem summable_of_lt {a b : ℝ} (hb : 0 ≤ b) (hab : max 1 b < a) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ a * |Real.sin n| ^ b)) :=
  summable_of_irrationalityExponent_two piHyp hb hab

/-- **The generalized Flint Hills criterion** (unconditional): for real `a` and real `b ≥ 0`,
`∑ 1 / (n^a |sin n|^b)` converges iff `a > max 1 b`. -/
theorem summable_iff (a b : ℝ) (hb : 0 ≤ b) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ a * |Real.sin n| ^ b)) ↔ max 1 b < a :=
  summable_iff_of_irrationalityExponent_two piHyp a b hb

end G9Derived.SinSeries

/-- info: 'G9Derived.SinSeries.lt_of_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SinSeries.lt_of_summable

/-- info: 'G9Derived.SinSeries.summable_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SinSeries.summable_distance

/-- info: 'G9Derived.SinSeries.summable_of_irrationalityExponent_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SinSeries.summable_of_irrationalityExponent_two

/--
info: 'G9Derived.SinSeries.summable_iff_of_irrationalityExponent_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms G9Derived.SinSeries.summable_iff_of_irrationalityExponent_two

/-- info: 'G9Derived.SinSeries.piHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SinSeries.piHyp

/-- info: 'G9Derived.SinSeries.summable_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SinSeries.summable_of_lt

/-- info: 'G9Derived.SinSeries.summable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SinSeries.summable_iff
