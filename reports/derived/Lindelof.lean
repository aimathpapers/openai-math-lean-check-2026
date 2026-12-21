/-
Written by the checking session (not part of the repository under test).

# The Riemann hypothesis implies the Lindelöf hypothesis

* `G9Derived.Lindelof.lindelof_of_RH` : `RiemannHypothesis → ∀ ε > 0, ∃ C > 0, ∀ t, 1 ≤ |t| →
  ‖ζ(1/2 + it)‖ ≤ C |t|^ε`. Statement and proof use Mathlib only (nothing from `OAI` and nothing
  from PrimeNumberTheoremAnd is used by it).
* `G9Derived.Lindelof.lindelof_uniform_of_RH` : the same, uniformly for all `σ ≥ 1/2`.
* `G9Derived.Lindelof.lindelof`, `G9Derived.Lindelof.lindelof_uniform` : unconditional versions,
  obtained by plugging in `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`.

Proof outline.
1. Polynomial growth (§3): for `1/4 ≤ Re s ≤ 6`, `|Im s| ≥ 1`, `‖ζ s‖ ≤ 35 |Im s|`, from the
   Abel-summation formula `ζ s = s/(s-1) - s ∫_1^∞ {t} t^{-s-1} dt` (Mathlib's
   `LSeries_eq_mul_integral` for `Re s > 1`, Mellin-transform holomorphy for `Re s > 0`, identity
   theorem on the convex quadrant `Re s > 0, Im s > 0`, conjugation symmetry).
2. Logarithmic control (§4): Borel–Carathéodory twice (a small disc where `ζ ≈ 1`, and the large
   disc `B(3 + it, 5/2 - η/4)`, zero-free under RH) bounds a holomorphic `log ζ` by `O(1)` and
   `O_η(log |t|)`; Hadamard three circles then gives `|log ζ| ≪ (log |t|)^θ`, `θ < 1`, on
   `B̄(3 + it, 5/2 - η)`, hence `ζ(s) ≪_{η,ε} |t|^ε` for `Re s ≥ 1/2 + η` (§5).
3. Down to the line (§6): three circles for `ζ` itself, centred at `σ + 2r + it` with radii
   `r < 2r ≤ 1/4`. The inner circle lies in `Re ≥ 1/2 + r` (bound `|t|^{ε/2}`), the outer one in
   `Re ≥ 1/4` (bound `O(|t|)`); the interpolation exponent `log 2 / log (1/(4r))` is `≤ ε/2` for
   small `r`. No functional equation or Gamma-function asymptotics are needed.
-/
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

noncomputable section
open scoped Topology
open Set Filter Metric Complex

namespace G9Derived.Lindelof

/-! ## 1. Generic complex analysis

The lemmas `differentiableOn_of_exp_eq`, `exists_holomorphic_log`,
`exists_holomorphic_log_normalized`, `borel_caratheodory_closedBall`, `three_circles`,
`three_circles_power_bound` and `exp_sublinear_le` are adapted (copied with small changes) from
`OAI/NumberTheory/DirichletL/LogarithmicControl.lean` (namespace
`OAI.SevenEighths.LogarithmicControl`). They are re-proved here from Mathlib only; nothing from
`OAI` is imported for them. -/

theorem differentiableOn_of_exp_eq {U : Set ℂ} (hU : IsOpen U)
    {L g : ℂ → ℂ} (hL : DifferentiableOn ℂ L U)
    (hg : ContinuousOn g U) (he : EqOn (Complex.exp ∘ g) L U) :
    DifferentiableOn ℂ g U := by
  intro z hz
  have hgc : ContinuousAt g z := (hg z hz).continuousAt (hU.mem_nhds hz)
  have hLc : DifferentiableAt ℂ L z := (hL z hz).differentiableAt (hU.mem_nhds hz)
  have hs := Complex.hasStrictDerivAt_exp (g z)
  let inv := hs.localInverse Complex.exp (Complex.exp (g z)) (g z)
    (Complex.exp_ne_zero _)
  have hi : DifferentiableAt ℂ inv (L z) := by
    rw [← he hz]
    exact (hs.to_localInverse (Complex.exp_ne_zero _)).hasDerivAt.differentiableAt
  have heq : (fun w ↦ inv (L w)) =ᶠ[𝓝 z] g := by
    have hlocal := hgc.eventually (hs.eventually_left_inverse (Complex.exp_ne_zero _))
    filter_upwards [hlocal, hU.mem_nhds hz] with w hw hwU
    simpa only [← he hwU, Function.comp_apply] using hw
  exact ((hi.comp z hLc).congr_of_eventuallyEq heq.symm).differentiableWithinAt

theorem exists_holomorphic_log {L : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hL : DifferentiableOn ℂ L (ball c R))
    (h0 : ∀ z ∈ ball c R, L z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R) ∧
      EqOn (Complex.exp ∘ g) L (ball c R) := by
  let : ContractibleSpace (ball c R) := contractibleSpace_ball hR
  have hsc : IsSimplyConnected (ball c R) := by
    change SimplyConnectedSpace (ball c R)
    infer_instance
  obtain ⟨g, hg, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc
    isOpen_ball hL.continuousOn (by
      rintro ⟨z, hz, heq⟩
      exact h0 z hz heq)
  exact ⟨g, differentiableOn_of_exp_eq isOpen_ball hL hg he, he⟩

theorem exists_holomorphic_log_normalized {L : ℂ → ℂ} {c m : ℂ} {R : ℝ} (hR : 0 < R)
    (hL : DifferentiableOn ℂ L (ball c R))
    (h0 : ∀ z ∈ ball c R, L z ≠ 0) (hm : Complex.exp m = L c) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R) ∧
      EqOn (Complex.exp ∘ g) L (ball c R) ∧ g c = m := by
  obtain ⟨g, hg, he⟩ := exists_holomorphic_log hR hL h0
  refine ⟨fun z ↦ g z + (m - g c), hg.add_const _, ?_, by simp⟩
  intro z hz
  change Complex.exp (g z + (m - g c)) = L z
  have hez : Complex.exp (g z) = L z := he hz
  have hec : Complex.exp (g c) = L c := he (mem_ball_self hR)
  rw [Complex.exp_add, Complex.exp_sub, hm, hez,
    hec, div_self (h0 c (mem_ball_self hR)), mul_one]

theorem borel_caratheodory_closedBall {g : ℂ → ℂ} {c : ℂ} {r R M A : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hM : 0 < M) (hA : 0 ≤ A)
    (hg : DifferentiableOn ℂ g (ball c R))
    (hRe : ∀ z ∈ ball c R, (g z).re ≤ M) (hc : ‖g c‖ ≤ A)
    {z : ℂ} (hz : z ∈ closedBall c r) :
    ‖g z‖ ≤ 2 * M * r / (R - r) + A * (R + r) / (R - r) := by
  have hzn : ‖z - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hzR : ‖z - c‖ < R := hzn.trans_lt hrR
  have hg' : DifferentiableOn ℂ (fun w ↦ g (c + w)) (ball 0 R) := by
    apply hg.comp ((differentiable_const c).add differentiable_id).differentiableOn
    intro w hw
    simpa [mem_ball, dist_eq_norm] using hw
  have hb := Complex.borelCaratheodory hM hg' (fun w hw ↦ hRe _ (by
    simpa [mem_ball, dist_eq_norm] using hw)) (hr.trans_lt hrR)
    (show z - c ∈ ball 0 R by simpa using hzR)
  simp only [add_sub_cancel, add_zero] at hb
  refine hb.trans ?_
  have hd : 0 < R - ‖z - c‖ := by linarith
  have hd' : 0 < R - r := by linarith
  apply add_le_add
  · exact div_le_div₀ (mul_nonneg (by linarith) hr) (mul_le_mul_of_nonneg_left hzn (by linarith))
      hd' (by linarith)
  · exact div_le_div₀ (mul_nonneg hA (by linarith))
      (mul_le_mul hc (by linarith) (by linarith [norm_nonneg (z - c)]) hA) hd' (by linarith)

theorem three_circles {g : ℂ → ℂ} {c z : ℂ} {r R S A B : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRS : R < S)
    (hg : DifferentiableOn ℂ g (ball c S))
    (ha : ∀ w ∈ closedBall c r, ‖g w‖ ≤ A)
    (hb : ∀ w ∈ closedBall c R, ‖g w‖ ≤ B)
    (hzr : r ≤ ‖z - c‖) (hzR : ‖z - c‖ ≤ R) :
    ‖g z‖ ≤ A ^ (1 - (Real.log ‖z - c‖ - Real.log r) /
      (Real.log R - Real.log r)) *
      B ^ ((Real.log ‖z - c‖ - Real.log r) / (Real.log R - Real.log r)) := by
  let F : ℂ → ℂ := fun w ↦ g (c + Complex.exp w)
  have hRp : 0 < R := hr.trans hrR
  have hlog : Real.log r < Real.log R := Real.log_lt_log hr hrR
  have hmap (w : ℂ) (hw : w.re ≤ Real.log R) : c + Complex.exp w ∈ closedBall c R := by
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hw).trans_eq (Real.exp_log hRp)
  have hclosed : closure (HadamardThreeLines.verticalStrip (Real.log r) (Real.log R)) ⊆
      HadamardThreeLines.verticalClosedStrip (Real.log r) (Real.log R) := by
    apply closure_minimal
    · intro w hw
      exact ⟨hw.1.le, hw.2.le⟩
    · exact isClosed_Icc.preimage Complex.continuous_re
  have hd : DiffContOnCl ℂ F
      (HadamardThreeLines.verticalStrip (Real.log r) (Real.log R)) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    have hm := hmap w (hclosed hw).2
    have hm' : c + Complex.exp w ∈ ball c S :=
      closedBall_subset_ball hRS hm
    exact ((hg _ hm').differentiableAt (isOpen_ball.mem_nhds hm')).comp w
      ((differentiableAt_const c).add (Complex.differentiable_exp w)) |>.differentiableWithinAt
  have hbound : BddAbove ((norm ∘ F) ''
      HadamardThreeLines.verticalClosedStrip (Real.log r) (Real.log R)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hb _ (hmap w hw.2)
  have hzn : 0 < ‖z - c‖ := hr.trans_le hzr
  have hz0 : z - c ≠ 0 := norm_pos_iff.mp hzn
  have hw : Complex.log (z - c) ∈
      HadamardThreeLines.verticalClosedStrip (Real.log r) (Real.log R) := by
    change Real.log r ≤ (Complex.log (z - c)).re ∧
      (Complex.log (z - c)).re ≤ Real.log R
    simp only [Complex.log_re]
    exact ⟨Real.log_le_log hr hzr, Real.log_le_log hzn hzR⟩
  have h := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    hlog hw hd hbound (a := A) (b := B) ?_ ?_
  · simpa [F, Complex.exp_log hz0, Complex.log_re] using h
  · intro w hw
    apply ha
    simp only [mem_preimage, mem_singleton_iff] at hw
    simp [mem_closedBall, dist_eq_norm, hw, Complex.norm_exp, Real.exp_log hr]
  · intro w hw
    exact hb _ (hmap w (le_of_eq hw))

theorem three_circles_power_bound {g : ℂ → ℂ} {c z : ℂ} {r ρ R S A B T : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ < R) (hRS : R < S)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hg : DifferentiableOn ℂ g (ball c S))
    (ha : ∀ w ∈ closedBall c r, ‖g w‖ ≤ A)
    (hb : ∀ w ∈ closedBall c R, ‖g w‖ ≤ B * T)
    (hz : z ∈ closedBall c ρ) :
    ‖g z‖ ≤ A * B * T ^ ((Real.log ρ - Real.log r) /
      (Real.log R - Real.log r)) := by
  let θ := (Real.log ρ - Real.log r) / (Real.log R - Real.log r)
  have hlogR : 0 < Real.log R - Real.log r :=
    sub_pos.mpr (Real.log_lt_log hr (hrρ.trans hρR))
  have hθ0 : 0 ≤ θ := div_nonneg
    (sub_nonneg.mpr (Real.log_le_log hr hrρ.le)) hlogR.le
  have hθ1 : θ ≤ 1 := (div_le_one hlogR).mpr (by
    linarith [Real.log_le_log (hr.trans hrρ) hρR.le])
  have hzn : ‖z - c‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hAp : 0 ≤ A := zero_le_one.trans hA
  have hBp : 0 ≤ B := zero_le_one.trans hB
  have hTp : 0 ≤ T := zero_le_one.trans hT
  have hp1 : 1 ≤ T ^ θ := Real.one_le_rpow hT hθ0
  by_cases hzr : ‖z - c‖ ≤ r
  · have hgz := ha z (by simpa [mem_closedBall, dist_eq_norm] using hzr)
    exact hgz.trans (by nlinarith [mul_le_mul hB hp1 zero_le_one hBp])
  · have hzr' : r ≤ ‖z - c‖ := (lt_of_not_ge hzr).le
    have hzx : 0 < ‖z - c‖ := hr.trans_le hzr'
    let x := (Real.log ‖z - c‖ - Real.log r) / (Real.log R - Real.log r)
    have hx0 : 0 ≤ x := div_nonneg
      (sub_nonneg.mpr (Real.log_le_log hr hzr')) hlogR.le
    have hxθ : x ≤ θ := (div_le_div_iff_of_pos_right hlogR).mpr (by
      linarith [Real.log_le_log hzx hzn])
    have hx1 : x ≤ 1 := hxθ.trans hθ1
    have h := three_circles hr (hrρ.trans hρR) hRS hg ha hb hzr' (hzn.trans hρR.le)
    have hAa : A ^ (1 - x) ≤ A := by
      simpa using Real.rpow_le_rpow_of_exponent_le hA (show 1 - x ≤ 1 by linarith)
    have hBb : B ^ x ≤ B := by
      simpa using Real.rpow_le_rpow_of_exponent_le hB hx1
    have hTT : T ^ x ≤ T ^ θ := Real.rpow_le_rpow_of_exponent_le hT hxθ
    calc
      ‖g z‖ ≤ A ^ (1 - x) * (B * T) ^ x := h
      _ = A ^ (1 - x) * (B ^ x * T ^ x) := by rw [Real.mul_rpow hBp hTp]
      _ ≤ A * (B * T ^ θ) := mul_le_mul hAa
        (mul_le_mul hBb hTT (Real.rpow_nonneg hTp _) hBp)
        (by positivity) hAp
      _ = A * B * T ^ θ := by ring

theorem exp_sublinear_le {θ K ε : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 1 ≤ x →
      Real.exp (K * x ^ θ) ≤ D * Real.exp (ε * x) := by
  have ht : Tendsto (fun x : ℝ ↦ K * x ^ (-(1 - θ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ)).const_mul K
  obtain ⟨X, hX⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  let Y := max 1 X
  refine ⟨Real.exp (K * Y ^ θ), Real.exp_pos _, ?_⟩
  intro x hx
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hYp : 0 < Y := zero_lt_one.trans_le (le_max_left _ _)
  by_cases hxy : x ≤ Y
  · have h1 : Real.exp (K * x ^ θ) ≤ Real.exp (K * Y ^ θ) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxp.le hxy hθ) hK
    exact h1.trans (le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_exp (by positivity)))
  · have hlarge := hX x ((le_max_right 1 X).trans (lt_of_not_ge hxy).le)
    have heq : K * x ^ θ = (K * x ^ (-(1 - θ))) * x := by
      have hp := Real.rpow_add hxp (-(1 - θ)) 1
      rw [Real.rpow_one] at hp
      rw [mul_assoc, ← hp]
      congr 2
      ring
    have hlin : K * x ^ θ ≤ ε * x := by
      rw [heq]
      exact mul_le_mul_of_nonneg_right hlarge.le hxp.le
    exact (Real.exp_le_exp.mpr hlin).trans (le_mul_of_one_le_left
      (Real.exp_pos _).le (Real.one_le_exp (mul_nonneg hK (Real.rpow_nonneg hYp.le _))))

/-- A bound for the principal logarithm near `1`. -/
theorem norm_log_le_of_norm_sub_one_le {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) :
    ‖Complex.log w‖ ≤ 1 + Real.pi := by
  have h1 : 1 / 2 ≤ ‖w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, ← norm_neg (1 - w), neg_sub] at this
    linarith
  have h2 : ‖w‖ ≤ 3 / 2 := by
    have := norm_le_norm_add_norm_sub' w 1
    rw [norm_one] at this
    linarith
  have hpos : 0 < ‖w‖ := by linarith
  have hre : |(Complex.log w).re| ≤ 1 := by
    rw [Complex.log_re]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have := Real.one_sub_inv_le_log_of_pos hpos
      have hinv : ‖w‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      linarith
    · have := Real.log_le_sub_one_of_pos hpos
      linarith
  have him : |(Complex.log w).im| ≤ Real.pi := by
    rw [Complex.log_im]; exact Complex.abs_arg_le_pi w
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-! ## 2. Elementary bounds for `riemannZeta` -/

theorem norm_zeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ (Real.pi ^ 2 / 6 - 1) * (2 : ℝ) ^ (2 - s.re) := by
  have hs1 : 1 < s.re := by linarith
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
    have := (Complex.summable_one_div_nat_cpow.mpr hs1)
    exact (summable_nat_add_iff 1).mpr this |>.congr (fun n ↦ by push_cast; ring_nf)
  have hz : riemannZeta s - 1 = ∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one, add_sub_cancel_left]
    congr 1
    ext n
    push_cast
    ring_nf
  rw [hz]
  have h2 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_add] at this
    norm_num at this
    convert this using 2 with n
    push_cast
    ring_nf
  refine tsum_of_norm_bounded (h2.mul_right ((2 : ℝ) ^ (2 - s.re))) (fun n ↦ ?_)
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
  rw [norm_div, norm_one]
  have hcast : ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, norm_cpow_eq_rpow_re_of_pos hn]
  have key : ((n : ℝ) + 2) ^ (2 - s.re) ≤ (2 : ℝ) ^ (2 - s.re) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hn2 (by linarith)
  have hsplit : ((n : ℝ) + 2) ^ s.re = ((n : ℝ) + 2) ^ (2 : ℝ) * ((n : ℝ) + 2) ^ (s.re - 2) := by
    rw [← Real.rpow_add hn]; ring_nf
  have hneg : ((n : ℝ) + 2) ^ (s.re - 2) = (((n : ℝ) + 2) ^ (2 - s.re))⁻¹ := by
    rw [← Real.rpow_neg hn.le]; ring_nf
  rw [hsplit, hneg, Real.rpow_two]
  have hp : 0 < ((n : ℝ) + 2) ^ (2 - s.re) := Real.rpow_pos_of_pos hn _
  rw [one_div, mul_inv, inv_inv, ← one_div]
  exact mul_le_mul_of_nonneg_left key (by positivity)

theorem pi_sq_div_six_sub_one_le : Real.pi ^ 2 / 6 - 1 ≤ 1 := by
  have := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

theorem norm_zeta_sub_one_le_one {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s - 1‖ ≤ 1 := by
  refine (norm_zeta_sub_one_le hs).trans ?_
  have h1 : (2 : ℝ) ^ (2 - s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by linarith)
  have h0 : 0 ≤ Real.pi ^ 2 / 6 - 1 := by
    have := Real.pi_gt_three; nlinarith
  calc _ ≤ 1 * 1 := mul_le_mul pi_sq_div_six_sub_one_le h1 (by positivity) zero_le_one
    _ = 1 := by norm_num

theorem norm_zeta_le_two {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 2 := by
  have := norm_zeta_sub_one_le_one hs
  have h := norm_le_norm_add_norm_sub' (riemannZeta s) 1
  rw [norm_one] at h
  linarith

theorem norm_zeta_sub_one_le_half {s : ℂ} (hs : 3 ≤ s.re) : ‖riemannZeta s - 1‖ ≤ 1 / 2 := by
  refine (norm_zeta_sub_one_le (by linarith)).trans ?_
  have h1 : (2 : ℝ) ^ (2 - s.re) ≤ 1 / 2 := by
    calc (2 : ℝ) ^ (2 - s.re) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have h0 : 0 ≤ Real.pi ^ 2 / 6 - 1 := by
    have := Real.pi_gt_three; nlinarith
  calc _ ≤ 1 * (1 / 2) := mul_le_mul pi_sq_div_six_sub_one_le h1 (by positivity) zero_le_one
    _ = 1 / 2 := by norm_num


/-! ## 3. Polynomial growth of `ζ` in `1/4 ≤ Re s ≤ 6`, `|Im s| ≥ 1` (Mathlib only)

For `Re s > 1`, Abel summation (`LSeries_eq_mul_integral`) gives
`ζ s = s / (s - 1) - s * ∫_{1}^{∞} {t} t^{-(s+1)} dt`. The integral is a Mellin transform, hence
holomorphic for `Re s > 0`; the identity theorem on the convex set `{Re s > 0, Im s > 0}` extends
the formula, and the trivial bound `‖∫ …‖ ≤ 1 / Re s` gives `‖ζ s‖ ≤ 35 |Im s|`. -/

/-- `∫_{1}^{∞} {t} t^{-(s+1)} dt`. -/
def fracIntegral (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))

theorem norm_fract_mul_cpow_le (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-(s.re + 1)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
  have h1 : ‖((Int.fract t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  have hre : (-(s + 1)).re = -(s.re + 1) := by simp
  rw [hre]
  calc _ ≤ 1 * t ^ (-(s.re + 1)) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht.le _)
    _ = _ := one_mul _

theorem measurable_fract_mul_cpow (s : ℂ) :
    Measurable (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  apply Measurable.mul
  · exact Complex.measurable_ofReal.comp measurable_fract
  · exact Complex.measurable_ofReal.pow_const _

theorem integrableOn_fract_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine MeasureTheory.Integrable.mono'
    (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos)
    (measurable_fract_mul_cpow s).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_fract_mul_cpow_le s (zero_lt_one.trans ht)

theorem norm_fracIntegral_le {s : ℂ} (hs : 0 < s.re) : ‖fracIntegral s‖ ≤ 1 / s.re := by
  unfold fracIntegral
  have hI := integral_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos
  calc _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(s.re + 1)) :=
        MeasureTheory.norm_integral_le_of_norm_le
          (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
          (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
              exact norm_fract_mul_cpow_le s (zero_lt_one.trans ht))
    _ = 1 / s.re := by
        rw [hI, Real.one_rpow]
        have : -(s.re + 1) + 1 = -s.re := by ring
        rw [this, neg_div_neg_eq]

theorem zeta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * fracIntegral s := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    simp
  have h := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hs
    (LSeriesSummable_one_iff.mpr hs) hO
  rw [LSeries_one_eq_riemannZeta hs] at h
  rw [h]
  have hs0 : 0 < s.re := by linarith
  have hfloor : EqOn (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)))
      (fun t : ℝ ↦ (t : ℂ) ^ (-s) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hsum : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℝ) : ℂ) := by simp
    have hfl : ((⌊t⌋₊ : ℝ)) = t - Int.fract t := by
      rw [← Int.self_sub_floor, sub_sub_cancel]
      exact_mod_cast (Int.natCast_floor_eq_floor ht0.le)
    have hpow : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      conv_lhs => rw [show -s = 1 + (-(s + 1)) by ring]
      rw [Complex.cpow_add _ _ ht', Complex.cpow_one]
    simp only
    rw [hsum, hfl, hpow]
    push_cast
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfloor]
  have hint1 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  rw [MeasureTheory.integral_sub hint1 (integrableOn_fract_mul_cpow hs0)]
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
  unfold fracIntegral
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hneg : -((1 : ℝ) : ℂ) ^ (-s + 1) / (-s + 1) = 1 / (s - 1) := by
    rw [Complex.ofReal_one, Complex.one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
  rw [hneg]
  field_simp

/-- The fractional part, cut off to `(1, ∞)`. -/
def fracInd : ℝ → ℂ := Set.indicator (Ioi (1 : ℝ)) (fun t ↦ ((Int.fract t : ℝ) : ℂ))

theorem norm_fracInd_le (t : ℝ) : ‖fracInd t‖ ≤ 1 := by
  unfold fracInd
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · simp [ht]

theorem fracIntegral_eq_mellin (s : ℂ) : fracIntegral s = mellin fracInd (-s) := by
  unfold fracIntegral mellin fracInd
  have : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • Set.indicator (Ioi (1 : ℝ)) (fun t ↦ ((Int.fract t : ℝ) : ℂ)) t
      = Set.indicator (Ioi (1 : ℝ)) (fun t ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [Set.indicator_of_mem ht, smul_eq_mul]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · simp [Set.indicator_of_notMem ht]
  simp_rw [this]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi]
  have hset : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)
  rw [hset]

theorem locallyIntegrableOn_fracInd : MeasureTheory.LocallyIntegrableOn fracInd (Ioi 0) := by
  have hm0 : Measurable (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_fract
  have hmeas : Measurable fracInd := hm0.indicator measurableSet_Ioi
  have hloc : MeasureTheory.LocallyIntegrable fracInd := by
    rw [MeasureTheory.locallyIntegrable_iff]
    intro k hk
    exact MeasureTheory.Measure.integrableOn_of_bounded hk.measure_lt_top.ne
      hmeas.aestronglyMeasurable (MeasureTheory.ae_of_all _ norm_fracInd_le)
  exact hloc.locallyIntegrableOn _

theorem differentiableAt_fracIntegral {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ fracIntegral s := by
  have hfun : fracIntegral = fun z ↦ mellin fracInd (-z) := funext fracIntegral_eq_mellin
  rw [hfun]
  have hm : DifferentiableAt ℂ (mellin fracInd) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1)
      locallyIntegrableOn_fracInd ?_ (by rw [Complex.neg_re]; linarith) ?_
      (by rw [Complex.neg_re]; linarith)
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
      simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
      exact norm_fracInd_le t
    · have h0 : fracInd =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
        have : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
        filter_upwards [this] with t ht
        unfold fracInd
        exact Set.indicator_of_notMem (by simp only [mem_Ioi, not_lt]; exact ht.le) _
      exact (Asymptotics.isBigO_zero _ _).congr' h0.symm EventuallyEq.rfl
  exact hm.comp s differentiableAt_fun_id.neg

/-- The analytic continuation formula `s / (s - 1) - s * ∫_{1}^{∞} {t} t^{-(s+1)} dt`. -/
def zetaRepr (s : ℂ) : ℂ := s / (s - 1) - s * fracIntegral s

theorem zeta_eq_zetaRepr_of_im_pos {s : ℂ} (hs : 0 < s.re) (hs' : 0 < s.im) :
    riemannZeta s = zetaRepr s := by
  let U : Set ℂ := {z | 0 < z.re} ∩ {z | 0 < z.im}
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : Convex ℝ U := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
  have hne : ∀ z ∈ U, z ≠ 1 := by
    rintro z ⟨-, hz⟩ rfl
    simp at hz
  have hζ : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_riemannZeta (hne z hz)).differentiableWithinAt) hUo
  have hF : AnalyticOnNhd ℂ zetaRepr U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hne z hz)
    have hz0 : 0 < z.re := hz.1
    have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) z := differentiableAt_fun_id.sub_const 1
    have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ w / (w - 1)) z :=
      differentiableAt_fun_id.div hd1 hz1
    have hd3 : DifferentiableAt ℂ (fun w : ℂ ↦ w * fracIntegral w) z :=
      differentiableAt_fun_id.mul (differentiableAt_fracIntegral hz0)
    have hd4 : DifferentiableAt ℂ zetaRepr z := hd2.sub hd3
    exact hd4.differentiableWithinAt
  have h0 : (2 + I : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp
  have hev : riemannZeta =ᶠ[𝓝 (2 + I)] zetaRepr := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 + I) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    exact zeta_eq_of_one_lt_re hz
  exact hζ.eqOn_of_preconnected_of_eventuallyEq hF hUc.isPreconnected h0 hev ⟨hs, hs'⟩

theorem norm_zeta_le_of_im_pos {s : ℂ} (hs : 1 / 4 ≤ s.re) (hs' : s.re ≤ 6) (him : 1 ≤ s.im) :
    ‖riemannZeta s‖ ≤ 35 * s.im := by
  have hs0 : 0 < s.re := by linarith
  rw [zeta_eq_zetaRepr_of_im_pos hs0 (by linarith)]
  unfold zetaRepr
  have hn1 : s.im ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
    exact (le_abs_self _).trans this
  have hns : ‖s‖ ≤ 7 * s.im := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0, abs_of_pos (by linarith : 0 < s.im)] at this
    linarith
  have hfi := norm_fracIntegral_le hs0
  have h1 : ‖s / (s - 1)‖ ≤ 7 * s.im := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : ‖s * fracIntegral s‖ ≤ 28 * s.im := by
    rw [norm_mul]
    have h4 : 1 / s.re ≤ 4 := by rw [div_le_iff₀ hs0]; linarith
    calc ‖s‖ * ‖fracIntegral s‖ ≤ (7 * s.im) * 4 :=
          mul_le_mul hns (hfi.trans h4) (norm_nonneg _) (by linarith)
      _ = 28 * s.im := by ring
  calc _ ≤ ‖s / (s - 1)‖ + ‖s * fracIntegral s‖ := norm_sub_le _ _
    _ ≤ 35 * s.im := by linarith

/-- **Polynomial growth** of `ζ` (Mathlib only): `‖ζ s‖ ≤ 35 |Im s|` for
`1/4 ≤ Re s ≤ 6`, `|Im s| ≥ 1`. -/
theorem norm_zeta_le_growth {s : ℂ} (hs : 1 / 4 ≤ s.re) (hs' : s.re ≤ 6) (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 35 * |s.im| := by
  rcases le_or_gt 0 s.im with h | h
  · rw [abs_of_nonneg h] at him ⊢
    exact norm_zeta_le_of_im_pos hs hs' him
  · rw [abs_of_neg h] at him ⊢
    have hc := norm_zeta_le_of_im_pos (s := (starRingEnd ℂ) s) (by simpa using hs)
      (by simpa using hs') (by simpa using him)
    rw [riemannZeta_conj, Complex.norm_conj] at hc
    simpa using hc

/-! ## 4. Borel–Carathéodory + three circles: logarithmic control in a zero-free disc -/

theorem re_im_of_mem_ball {w c : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    |w.re - c.re| < R ∧ |w.im - c.im| < R := by
  rw [mem_ball, dist_eq_norm] at hw
  refine ⟨lt_of_le_of_lt ?_ hw, lt_of_le_of_lt ?_ hw⟩
  · simpa using Complex.abs_re_le_norm (w - c)
  · simpa using Complex.abs_im_le_norm (w - c)

theorem re_im_of_mem_closedBall {w c : ℂ} {R : ℝ} (hw : w ∈ closedBall c R) :
    |w.re - c.re| ≤ R ∧ |w.im - c.im| ≤ R := by
  rw [mem_closedBall, dist_eq_norm] at hw
  refine ⟨le_trans ?_ hw, le_trans ?_ hw⟩
  · simpa using Complex.abs_re_le_norm (w - c)
  · simpa using Complex.abs_im_le_norm (w - c)

/-- **Logarithmic control.** Let `f` be holomorphic and zero-free on `B(c, 5/2)`, with
`‖f‖ ≤ 2` on `B(c, 1)`, `‖f c - 1‖ ≤ 1/2` and `‖f‖ ≤ K T` on `B(c, 5/2 - η/4)`. Then
`‖f‖ ≤ D T^ε` on `B̄(c, 5/2 - η)`, with `D` depending only on `η, K, ε`. -/
theorem log_control {η K ε : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (f : ℂ → ℂ) (c : ℂ) (T : ℝ), Real.exp 1 ≤ T →
      DifferentiableOn ℂ f (ball c (5 / 2)) →
      (∀ z ∈ ball c (5 / 2), f z ≠ 0) →
      (∀ z ∈ ball c 1, ‖f z‖ ≤ 2) →
      ‖f c - 1‖ ≤ 1 / 2 →
      (∀ z ∈ ball c (5 / 2 - η / 4), ‖f z‖ ≤ K * T) →
      ∀ z ∈ closedBall c (5 / 2 - η), ‖f z‖ ≤ D * T ^ ε := by
  set A0 : ℝ := 1 + Real.pi with hA0def
  set A1 : ℝ := 2 + 3 * A0 with hA1def
  set B : ℝ := 20 * (Real.log K + 1 + A0) / η with hBdef
  set θ : ℝ := (Real.log (5 / 2 - η) - Real.log (1 / 2)) /
    (Real.log (5 / 2 - η / 2) - Real.log (1 / 2)) with hθdef
  have hA0 : 1 ≤ A0 := by have := Real.pi_pos; linarith
  have hA1 : 1 ≤ A1 := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hB : 1 ≤ B := by
    rw [hBdef, le_div_iff₀ hη]
    nlinarith
  have hden : 0 < Real.log (5 / 2 - η / 2) - Real.log (1 / 2) :=
    sub_pos.mpr (Real.log_lt_log (by norm_num) (by linarith))
  have hθ0 : 0 ≤ θ :=
    div_nonneg (sub_nonneg.mpr (Real.log_le_log (by norm_num) (by linarith))) hden.le
  have hθ1 : θ < 1 := (div_lt_one hden).mpr (by
    linarith [Real.log_lt_log (by linarith : (0 : ℝ) < 5 / 2 - η)
      (by linarith : 5 / 2 - η < 5 / 2 - η / 2)])
  obtain ⟨D, hD, hDb⟩ := exp_sublinear_le hθ0 hθ1 (by positivity : 0 ≤ A1 * B) hε
  refine ⟨D, hD, ?_⟩
  intro f c T hT hf h0 hsmall hc hbig z hz
  have hTpos : 0 < T := (Real.exp_pos 1).trans_le hT
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hT
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hfc0 : f c ≠ 0 := h0 c (mem_ball_self (by norm_num))
  obtain ⟨g, hg, hge, hgc⟩ := exists_holomorphic_log_normalized (by norm_num : (0 : ℝ) < 5 / 2)
    hf h0 (Complex.exp_log hfc0)
  have hre : ∀ w ∈ ball c (5 / 2), Real.exp (g w).re = ‖f w‖ := by
    intro w hw
    rw [← Complex.norm_exp]
    exact congrArg norm (hge hw)
  have hgc_le : ‖g c‖ ≤ A0 := by rw [hgc]; exact norm_log_le_of_norm_sub_one_le hc
  -- the small disc: `|g| ≤ A1`
  have hsmallg : ∀ w ∈ closedBall c (1 / 2), ‖g w‖ ≤ A1 := by
    intro w hw
    have hb := borel_caratheodory_closedBall (r := 1 / 2) (R := 1) (M := 1) (A := A0)
      (by norm_num) (by norm_num) one_pos (by linarith)
      (hg.mono (ball_subset_ball (by norm_num))) ?_ hgc_le hw
    · calc ‖g w‖ ≤ _ := hb
        _ = A1 := by rw [hA1def]; ring
    · intro u hu
      have hu' : u ∈ ball c (5 / 2) := ball_subset_ball (by norm_num) hu
      have h2 := hsmall u hu
      rw [← hre u hu'] at h2
      by_contra hcon
      push Not at hcon
      have : Real.exp 1 < Real.exp (g u).re := Real.exp_lt_exp.mpr hcon
      linarith
  -- the big disc: `|g| ≤ B log T`
  have hbigg : ∀ w ∈ closedBall c (5 / 2 - η / 2), ‖g w‖ ≤ B * Real.log T := by
    intro w hw
    have hKT : 1 < K * T := by nlinarith
    have hM : 0 < Real.log (K * T) := Real.log_pos hKT
    have hb := borel_caratheodory_closedBall (r := 5 / 2 - η / 2) (R := 5 / 2 - η / 4)
      (M := Real.log (K * T)) (A := A0) (by linarith) (by linarith) hM (by linarith)
      (hg.mono (ball_subset_ball (by linarith))) ?_ hgc_le hw
    · refine hb.trans ?_
      have hRr : (5 / 2 - η / 4) - (5 / 2 - η / 2) = η / 4 := by ring
      rw [hRr]
      have hMle : Real.log (K * T) ≤ (Real.log K + 1) * Real.log T := by
        rw [Real.log_mul (by linarith) hTpos.ne']
        nlinarith [mul_le_mul_of_nonneg_left hL hlogK]
      have e1 : 2 * Real.log (K * T) * (5 / 2 - η / 2) / (η / 4) ≤
          20 * ((Real.log K + 1) * Real.log T) / η := by
        have : 2 * Real.log (K * T) * (5 / 2 - η / 2) / (η / 4) =
            (8 * Real.log (K * T) * (5 / 2 - η / 2)) / η := by
          field_simp
          ring
        rw [this]
        apply (div_le_div_iff_of_pos_right hη).mpr
        nlinarith [mul_le_mul_of_nonneg_left (show 5 / 2 - η / 2 ≤ 5 / 2 by linarith) hM.le]
      have e2 : A0 * ((5 / 2 - η / 4) + (5 / 2 - η / 2)) / (η / 4) ≤
          20 * (A0 * Real.log T) / η := by
        have : A0 * ((5 / 2 - η / 4) + (5 / 2 - η / 2)) / (η / 4) =
            (4 * A0 * ((5 / 2 - η / 4) + (5 / 2 - η / 2))) / η := by
          field_simp
        rw [this]
        apply (div_le_div_iff_of_pos_right hη).mpr
        nlinarith [mul_le_mul_of_nonneg_left (show (5 / 2 - η / 4) + (5 / 2 - η / 2) ≤ 5 by
          linarith) (show 0 ≤ A0 by linarith), mul_le_mul_of_nonneg_left hL
          (show 0 ≤ A0 by linarith)]
      calc _ ≤ 20 * ((Real.log K + 1) * Real.log T) / η + 20 * (A0 * Real.log T) / η :=
            add_le_add e1 e2
        _ = B * Real.log T := by rw [hBdef]; ring
    · intro u hu
      have hu' : u ∈ ball c (5 / 2) := ball_subset_ball (by linarith) hu
      have h2 := hbig u hu
      rw [← hre u hu'] at h2
      rw [← Real.log_exp (g u).re]
      exact Real.log_le_log (Real.exp_pos _) h2
  -- three circles
  have h3 := three_circles_power_bound (r := 1 / 2) (ρ := 5 / 2 - η) (R := 5 / 2 - η / 2)
    (S := 5 / 2) (A := A1) (B := B) (T := Real.log T) (by norm_num) (by linarith) (by linarith)
    (by linarith) hA1 hB hL hg hsmallg hbigg hz
  have hz' : z ∈ ball c (5 / 2) := closedBall_subset_ball (by linarith) hz
  rw [← hre z hz']
  calc Real.exp (g z).re ≤ Real.exp (A1 * B * Real.log T ^ θ) :=
        Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans h3)
    _ ≤ D * Real.exp (ε * Real.log T) := hDb _ hL
    _ = D * T ^ ε := by rw [Real.rpow_def_of_pos hTpos, mul_comm ε]

/-! ## 5. Under RH: `ζ(s) ≪_{η,ε} |t|^ε` for `Re s ≥ 1/2 + η` -/

theorem zeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  intro hz
  by_cases h1 : s = 1
  · subst h1; exact riemannZeta_one_ne_zero hz
  · have h := hRH s hz ?_ h1
    · linarith
    · rintro ⟨n, rfl⟩
      have h2 : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [h2] at hs
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith

theorem offline_bound (hRH : RiemannHypothesis) {η ε : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hε : 0 < ε) :
    ∃ D : ℝ, 2 ≤ D ∧ ∀ s : ℂ, 1 / 2 + η ≤ s.re → 8 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ D * |s.im| ^ ε := by
  obtain ⟨D, hD, hDb⟩ := log_control hη hη' (by norm_num : (1 : ℝ) ≤ 70) hε
  refine ⟨max D 2, le_max_right _ _, ?_⟩
  intro s hs ht
  have hpow : 1 ≤ |s.im| ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hDm : 0 ≤ max D 2 := by positivity
  rcases le_or_gt 3 s.re with h3 | h3
  · calc ‖riemannZeta s‖ ≤ 2 := norm_zeta_le_two (by linarith)
      _ ≤ max D 2 * 1 := by simp
      _ ≤ max D 2 * |s.im| ^ ε := mul_le_mul_of_nonneg_left hpow hDm
  · set c : ℂ := 3 + s.im * I with hc
    have hcre : c.re = 3 := by simp [hc]
    have hcim : c.im = s.im := by simp [hc]
    have hT : Real.exp 1 ≤ |s.im| := by
      have := Real.exp_one_lt_d9; linarith
    have hD' := hDb riemannZeta c |s.im| hT ?_ ?_ ?_ ?_ ?_ s ?_
    · exact hD'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro w hw
      obtain ⟨-, h2⟩ := re_im_of_mem_ball hw
      have hw1 : w ≠ 1 := by
        rintro rfl
        rw [hcim] at h2
        simp only [Complex.one_im, zero_sub, abs_neg] at h2
        linarith
      exact (differentiableAt_riemannZeta hw1).differentiableWithinAt
    · intro w hw
      obtain ⟨h1, -⟩ := re_im_of_mem_ball hw
      rw [hcre] at h1
      exact zeta_ne_zero_of_RH hRH (by linarith [(abs_lt.mp h1).1])
    · intro w hw
      obtain ⟨h1, -⟩ := re_im_of_mem_ball hw
      rw [hcre] at h1
      exact norm_zeta_le_two (by linarith [(abs_lt.mp h1).1])
    · exact norm_zeta_sub_one_le_half (by rw [hcre])
    · intro w hw
      obtain ⟨h1, h2⟩ := re_im_of_mem_ball hw
      rw [hcre] at h1
      rw [hcim] at h2
      have h1' := abs_lt.mp h1
      have hA := abs_sub_abs_le_abs_sub w.im s.im
      have hB := abs_sub_abs_le_abs_sub s.im w.im
      rw [abs_sub_comm] at hB
      have him1 : 1 ≤ |w.im| := by linarith
      calc ‖riemannZeta w‖ ≤ 35 * |w.im| :=
            norm_zeta_le_growth (by linarith) (by linarith) him1
        _ ≤ 70 * |s.im| := by linarith
    · rw [mem_closedBall, dist_eq_norm]
      have : s - c = ((s.re - 3 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hc]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith

/-! ## 6. Down to the critical line: three circles for `ζ` itself -/

theorem uniform_bound_of_RH (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ ε := by
  set r : ℝ := min (1 / 8) (Real.exp (-(2 / ε)) / 4) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr8 : r ≤ 1 / 8 := min_le_left _ _
  have hr4 : 4 * r ≤ Real.exp (-(2 / ε)) := by
    have := min_le_right (1 / 8 : ℝ) (Real.exp (-(2 / ε)) / 4); linarith
  obtain ⟨D, hD2, hD⟩ := offline_bound hRH hr0 (by linarith) (half_pos hε)
  set C3 : ℝ := D * (2 : ℝ) ^ (ε / 2) * (70 : ℝ) ^ (ε / 2) with hC3
  refine ⟨max (max 2 315) C3, by positivity, ?_⟩
  intro s hs ht
  have hpow : 1 ≤ |s.im| ^ ε := Real.one_le_rpow ht hε.le
  have hCnn : 0 ≤ max (max 2 315) C3 := by positivity
  rcases le_or_gt 3 s.re with h3 | h3
  · calc ‖riemannZeta s‖ ≤ 2 := norm_zeta_le_two (by linarith)
      _ ≤ max (max 2 315) C3 * 1 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hCnn
  rcases le_or_gt |s.im| 9 with h9 | h9
  · calc ‖riemannZeta s‖ ≤ 35 * |s.im| := norm_zeta_le_growth (by linarith) (by linarith) ht
      _ ≤ 315 := by linarith
      _ ≤ max (max 2 315) C3 * 1 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hCnn
  -- the main case: three circles centred at `s + 2r`
  set c : ℂ := s + ((2 * r : ℝ) : ℂ) with hc
  have hcre : c.re = s.re + 2 * r := by simp [hc]
  have hcim : c.im = s.im := by simp [hc]
  have hsc : ‖s - c‖ = 2 * r := by
    rw [hc, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  set A : ℝ := D * (2 * |s.im|) ^ (ε / 2) with hAdef
  set B : ℝ := 70 * |s.im| with hBdef
  have htpos : 0 < |s.im| := by linarith
  have hA1 : 1 ≤ A := by
    have : 1 ≤ (2 * |s.im|) ^ (ε / 2) := Real.one_le_rpow (by linarith) (by linarith)
    rw [hAdef]; nlinarith
  have hB1 : 1 ≤ B := by rw [hBdef]; linarith
  have key := three_circles (g := riemannZeta) (c := c) (z := s) (r := r) (R := 1 / 4)
    (S := 1 / 2) (A := A) (B := B) hr0 (by linarith) (by norm_num) ?_ ?_ ?_
    (by rw [hsc]; linarith) (by rw [hsc]; linarith)
  rotate_left
  · intro w hw
    obtain ⟨-, h2⟩ := re_im_of_mem_ball hw
    have hw1 : w ≠ 1 := by
      rintro rfl
      rw [hcim] at h2
      simp only [Complex.one_im, zero_sub, abs_neg] at h2
      linarith
    exact (differentiableAt_riemannZeta hw1).differentiableWithinAt
  · intro w hw
    obtain ⟨h1, h2⟩ := re_im_of_mem_closedBall hw
    rw [hcre] at h1
    rw [hcim] at h2
    have h1' := abs_le.mp h1
    have hA' := abs_sub_abs_le_abs_sub w.im s.im
    have hB' := abs_sub_abs_le_abs_sub s.im w.im
    rw [abs_sub_comm] at hB'
    have hw8 : 8 ≤ |w.im| := by linarith
    calc ‖riemannZeta w‖ ≤ D * |w.im| ^ (ε / 2) := hD w (by linarith) hw8
      _ ≤ A := by
        rw [hAdef]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by linarith)
  · intro w hw
    obtain ⟨h1, h2⟩ := re_im_of_mem_closedBall hw
    rw [hcre] at h1
    rw [hcim] at h2
    have h1' := abs_le.mp h1
    have hA' := abs_sub_abs_le_abs_sub w.im s.im
    have hB' := abs_sub_abs_le_abs_sub s.im w.im
    rw [abs_sub_comm] at hB'
    calc ‖riemannZeta w‖ ≤ 35 * |w.im| :=
          norm_zeta_le_growth (by linarith) (by linarith) (by linarith)
      _ ≤ B := by rw [hBdef]; linarith
  -- the exponent
  set x : ℝ := (Real.log ‖s - c‖ - Real.log r) / (Real.log (1 / 4) - Real.log r) with hxdef
  have hlog2 : Real.log (2 * r) - Real.log r = Real.log 2 := by
    rw [Real.log_mul (by norm_num) hr0.ne']; ring
  have hden : 2 / ε ≤ Real.log (1 / 4) - Real.log r := by
    have h4 : Real.log (4 * r) ≤ -(2 / ε) := by
      rw [← Real.log_exp (-(2 / ε))]
      exact Real.log_le_log (by positivity) hr4
    rw [Real.log_mul (by norm_num) hr0.ne'] at h4
    have : Real.log (1 / 4) = -Real.log 4 := by
      rw [one_div, Real.log_inv]
    linarith
  have hdenpos : 0 < Real.log (1 / 4) - Real.log r := lt_of_lt_of_le (by positivity) hden
  have hx0 : 0 ≤ x := by
    rw [hxdef, hsc, hlog2]
    exact div_nonneg (Real.log_nonneg (by norm_num)) hdenpos.le
  have hxε : x ≤ ε / 2 := by
    rw [hxdef, hsc, hlog2, div_le_iff₀ hdenpos]
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have : ε / 2 * (2 / ε) = 1 := by field_simp
    nlinarith
  -- combine
  have hAx : A ^ (1 - x) ≤ A := by
    simpa using Real.rpow_le_rpow_of_exponent_le hA1 (show 1 - x ≤ 1 by linarith)
  have hBx : B ^ x ≤ B ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le hB1 hxε
  have hfinal : A * B ^ (ε / 2) = C3 * |s.im| ^ ε := by
    rw [hAdef, hBdef, hC3, Real.mul_rpow (by norm_num) htpos.le,
      Real.mul_rpow (by norm_num) htpos.le]
    have : |s.im| ^ ε = |s.im| ^ (ε / 2) * |s.im| ^ (ε / 2) := by
      rw [← Real.rpow_add htpos]; ring_nf
    rw [this]; ring
  calc ‖riemannZeta s‖ ≤ A ^ (1 - x) * B ^ x := key
    _ ≤ A * B ^ (ε / 2) := mul_le_mul hAx hBx (by positivity) (by linarith)
    _ = C3 * |s.im| ^ ε := hfinal
    _ ≤ max (max 2 315) C3 * |s.im| ^ ε :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ## 7. Main theorems -/

/-- **RH implies Lindelöf, uniformly in `σ ≥ 1/2`** (Mathlib-only statement and proof). -/
theorem lindelof_uniform_of_RH (h : RiemannHypothesis) :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ σ t : ℝ, 1 / 2 ≤ σ → 1 ≤ |t| →
      ‖riemannZeta (σ + t * Complex.I)‖ ≤ C * |t| ^ ε := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := uniform_bound_of_RH h hε
  refine ⟨C, hC, fun σ t hσ ht ↦ ?_⟩
  have := hb (σ + t * Complex.I) (by simpa using hσ) (by simpa using ht)
  simpa using this

/-- **RH implies the Lindelöf hypothesis** (Mathlib-only statement and proof). -/
theorem lindelof_of_RH (h : RiemannHypothesis) :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t : ℝ, 1 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ C * |t| ^ ε := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := lindelof_uniform_of_RH h ε hε
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have := hb (1 / 2) t le_rfl ht
  simpa using this

/-! ## 8. Unconditional versions, using OpenAI's kernel-checked proof of RH -/

/-- **The Lindelöf hypothesis** (unconditional, via `OAI`'s proof of Mathlib's
`RiemannHypothesis`). -/
theorem lindelof :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t : ℝ, 1 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ C * |t| ^ ε :=
  lindelof_of_RH OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- **The Lindelöf hypothesis, uniformly in `σ ≥ 1/2`** (unconditional, via `OAI`'s RH). -/
theorem lindelof_uniform :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ σ t : ℝ, 1 / 2 ≤ σ → 1 ≤ |t| →
      ‖riemannZeta (σ + t * Complex.I)‖ ≤ C * |t| ^ ε :=
  lindelof_uniform_of_RH OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- Statement sanity check: `ε` and `C` are real numbers and `|t| ^ ε` is `Real.rpow`. -/
example (h : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ |t| →
      ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ C * Real.rpow |t| ε :=
  lindelof_of_RH h ε hε

end G9Derived.Lindelof

#print axioms G9Derived.Lindelof.norm_zeta_le_growth
#print axioms G9Derived.Lindelof.log_control
#print axioms G9Derived.Lindelof.offline_bound
#print axioms G9Derived.Lindelof.lindelof_uniform_of_RH
#print axioms G9Derived.Lindelof.lindelof_of_RH
#print axioms G9Derived.Lindelof.lindelof
#print axioms G9Derived.Lindelof.lindelof_uniform
