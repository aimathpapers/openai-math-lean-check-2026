import Mathlib
import OAI.NumberTheory.JointDickman.PaperMain

/-!
# Deriving the independent phrasing `G9JDStmt.Statement` from the OpenAI joint Dickman theorems

The definitions of `Check/JdStatementOnly.lean` are copied verbatim below (that file is not built,
so it cannot be imported).  The derivation is first proved for an abstract function `R` with the three
characterizing properties of the Dickman function and an abstract density functional `dens` agreeing
with the empirical proportions at integer endpoints; it is then instantiated with OpenAI's
`Dickman.rho` (via its lemmas `rho_continuous`, `rho_initial`, `rho_integral`) and `realDensity`.
-/

open Filter Topology
open scoped Finset

namespace G9JDStmt

/-! ### Verbatim copy of the definitions of `Check/JdStatementOnly.lean` -/

/-- The largest prime factor of `n` (`0` if `n ≤ 1`). -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- `f` is the Dickman function on `[0, ∞)`: continuous, `1` on `[0, 1]`, and
`f u = 1 - ∫_1^u f(t-1)/t dt` for `u ≥ 1`. -/
def DickmanLike (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, f u = 1) ∧
    ∀ u : ℝ, 1 ≤ u → f u = 1 - ∫ t in (1 : ℝ)..u, f (t - 1) / t

/-- The joint Dickman law and the two order laws, in independent phrasing.  (Since `gpf : ℕ → ℕ`,
the counting variable `n` ranges over `ℕ`.) -/
def Statement : Prop :=
  (∀ f, DickmanLike f → ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
    Tendsto (fun N : ℕ =>
        ((#{n ∈ Finset.Icc 2 N | (gpf n : ℝ) ≤ (n : ℝ) ^ a ∧ (gpf (n + 1) : ℝ) ≤ (n : ℝ) ^ b}
          : ℕ) : ℝ) / N)
      atTop (𝓝 (f (1 / a) * f (1 / b)))) ∧
  Tendsto (fun N : ℕ => ((#{n ∈ Finset.Icc 2 N | gpf n < gpf (n + 1)} : ℕ) : ℝ) / N)
    atTop (𝓝 (1 / 2)) ∧
  Tendsto (fun N : ℕ => ((#{n ∈ Finset.Icc 2 N | gpf (n + 1) < gpf n} : ℕ) : ℝ) / N)
    atTop (𝓝 (1 / 2))

/-! ### Bridge: `gpf` agrees with Mathlib's `Nat.maxPrimeFac` for `n ≥ 2` -/

theorem gpf_eq_maxPrimeFac {n : ℕ} (hn : 2 ≤ n) : gpf n = n.maxPrimeFac := by
  have h1 : 1 < n := by omega
  apply le_antisymm
  · refine Finset.sup_le fun p hp => ?_
    rw [Nat.mem_primeFactors] at hp
    exact Nat.le_maxPrimeFac hp.2.2 hp.1 hp.2.1
  · have hmem : n.maxPrimeFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr
        ⟨Nat.prime_maxPrimeFac_of_one_lt h1, Nat.maxPrimeFac_dvd, by omega⟩
    exact Finset.le_sup (f := id) hmem

/-! ### Bridge: uniqueness of `DickmanLike` functions on `[0, ∞)` -/

theorem DickmanLike.eq_of_le {f g : ℝ → ℝ} (hf : DickmanLike f) (hg : DickmanLike g) :
    ∀ n : ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ (n : ℝ) + 1 → f u = g u := by
  intro n
  induction n with
  | zero =>
      intro u hu0 hu1
      have hu1' : u ≤ 1 := by simpa using hu1
      rw [hf.2.1 u ⟨hu0, hu1'⟩, hg.2.1 u ⟨hu0, hu1'⟩]
  | succ n ih =>
      intro u hu0 hun
      by_cases hu1 : u ≤ 1
      · rw [hf.2.1 u ⟨hu0, hu1⟩, hg.2.1 u ⟨hu0, hu1⟩]
      · have hu1' : 1 ≤ u := (lt_of_not_ge hu1).le
        rw [hf.2.2 u hu1', hg.2.2 u hu1']
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hu1'] at ht
        change f (t - 1) / t = g (t - 1) / t
        rw [ih (t - 1) (by linarith [ht.1]) (by push_cast at hun; linarith [ht.2])]

theorem DickmanLike.eq {f g : ℝ → ℝ} (hf : DickmanLike f) (hg : DickmanLike g) {u : ℝ}
    (hu : 0 ≤ u) : f u = g u :=
  hf.eq_of_le hg ⌈u⌉₊ u hu (by linarith [Nat.le_ceil u])

/-- A function with the three properties proved for OpenAI's `Dickman.rho` is `DickmanLike`. -/
theorem dickmanLike_of {R : ℝ → ℝ} (hRc : Continuous R) (hRi : ∀ u : ℝ, u ≤ 1 → R u = 1)
    (hRint : ∀ u : ℝ, 1 ≤ u → R u = 1 - ∫ t in (1 : ℝ)..u, R (t - 1) / t) : DickmanLike R :=
  ⟨hRc.continuousOn, fun u hu => hRi u hu.2, hRint⟩

/-! ### The derivation (abstract form) -/

/-- Transfer of a density law along the `ℕ`-endpoints, replacing `maxPrimeFac` by `gpf`. -/
theorem tendsto_count_of {dens : (ℕ → Prop) → ℝ → ℝ}
    (hdens : ∀ (P : ℕ → Prop) [DecidablePred P] (N : ℕ),
      dens P N = ((#{n ∈ Finset.Icc 2 N | P n} : ℕ) : ℝ) / N)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ n : ℕ, 2 ≤ n → (P n ↔ Q n)) {L : ℝ} (hP : Tendsto (dens P) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => ((#{n ∈ Finset.Icc 2 N | Q n} : ℕ) : ℝ) / N) atTop (𝓝 L) := by
  refine (hP.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
  rw [Function.comp_apply, hdens P N]
  congr 3
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hn, hp⟩; exact ⟨hn, (hPQ n hn.1).mp hp⟩
  · rintro ⟨hn, hq⟩; exact ⟨hn, (hPQ n hn.1).mpr hq⟩

theorem statement_of_laws (R : ℝ → ℝ) (hR : DickmanLike R)
    (dens : (ℕ → Prop) → ℝ → ℝ)
    (hdens : ∀ (P : ℕ → Prop) [DecidablePred P] (N : ℕ),
      dens P N = ((#{n ∈ Finset.Icc 2 N | P n} : ℕ) : ℝ) / N)
    (hjoint : ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
      Tendsto (dens (fun n =>
        (n.maxPrimeFac : ℝ) ≤ (n : ℝ) ^ a ∧ ((n + 1).maxPrimeFac : ℝ) ≤ (n : ℝ) ^ b))
        atTop (𝓝 (R (1 / a) * R (1 / b))))
    (hinc : Tendsto (dens (fun n => n.maxPrimeFac < (n + 1).maxPrimeFac)) atTop (𝓝 (1 / 2)))
    (hdec : Tendsto (dens (fun n => (n + 1).maxPrimeFac < n.maxPrimeFac)) atTop (𝓝 (1 / 2))) :
    Statement := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro f hf a b ha ha1 hb hb1
    have hfa : f (1 / a) = R (1 / a) := hf.eq hR (by positivity)
    have hfb : f (1 / b) = R (1 / b) := hf.eq hR (by positivity)
    rw [hfa, hfb]
    refine tendsto_count_of hdens _ _ (fun n hn => ?_) (hjoint a b ha ha1 hb hb1)
    rw [gpf_eq_maxPrimeFac hn, gpf_eq_maxPrimeFac (by omega : 2 ≤ n + 1)]
  · refine tendsto_count_of hdens _ _ (fun n hn => ?_) hinc
    rw [gpf_eq_maxPrimeFac hn, gpf_eq_maxPrimeFac (by omega : 2 ≤ n + 1)]
  · refine tendsto_count_of hdens _ _ (fun n hn => ?_) hdec
    rw [gpf_eq_maxPrimeFac hn, gpf_eq_maxPrimeFac (by omega : 2 ≤ n + 1)]

end G9JDStmt

/-! ### Closing with the OpenAI theorems -/

namespace G9JDStmt

/-- OpenAI's `Dickman.rho` is `DickmanLike` (so the first conjunct of `Statement` is not vacuous). -/
theorem oai_rho_dickmanLike : DickmanLike OAI.Erdos970.NumberTheoryLean.Dickman.rho :=
  dickmanLike_of OAI.Erdos970.NumberTheoryLean.Dickman.rho_continuous
    (fun _ hu => OAI.Erdos970.NumberTheoryLean.Dickman.rho_initial hu)
    (fun _ hu => OAI.Erdos970.NumberTheoryLean.Dickman.rho_integral hu)

/-- OpenAI's `realDensity` at an integer endpoint is the empirical proportion. -/
theorem oai_realDensity_natCast (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    OAI.JointDickman.realDensity P N = ((#{n ∈ Finset.Icc 2 N | P n} : ℕ) : ℝ) / N := by
  unfold OAI.JointDickman.realDensity OAI.JointDickman.empiricalCount
  rw [Nat.floor_natCast]
  congr 3
  ext n
  simp only [Finset.mem_filter]

/-- The independent phrasing, closed using `OAI.JointDickmanPaper.joint_law`,
`increasing_order` and `decreasing_order`. -/
theorem jd_closed : Statement :=
  statement_of_laws _ oai_rho_dickmanLike _ oai_realDensity_natCast
    OAI.JointDickmanPaper.joint_law OAI.JointDickmanPaper.increasing_order
    OAI.JointDickmanPaper.decreasing_order

/-- info: 'G9JDStmt.jd_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jd_closed

end G9JDStmt
