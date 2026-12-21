import Mathlib
import OAI.NumberTheory.PowerFree.Main

/-!
# Deriving the independent phrasing `G9PFStmt.Statement` from `OAI.QuarticPowerFree.allDegrees`

The definitions of `Check/PfStatementOnly.lean` are copied verbatim below (that file is not built,
so it cannot be imported).  We prove bridges between the two phrasings and then derive
`G9PFStmt.Statement` from the OpenAI theorem.
-/

open Polynomial Filter Topology
open scoped Polynomial Finset

namespace G9PFStmt

/-! ### Verbatim copy of the definitions of `Check/PfStatementOnly.lean` -/

/-- `a` is `k`-free: it is nonzero and no `m ^ k` with `m ≥ 2` divides it. -/
def KFree (k : ℕ) (a : ℤ) : Prop :=
  a ≠ 0 ∧ ∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ k ∣ a)

/-- Number of roots of `f` in `ℤ / q ℤ`. -/
noncomputable def rootsMod (f : ℤ[X]) (q : ℕ) : ℕ :=
  Nat.card {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).eval x = 0}

open scoped Classical in
/-- The power-free-values density theorem, in independent phrasing. -/
def Statement : Prop :=
  -- (the ascription `(n : ℕ)` below makes the counting variable range over `ℕ`, not `ℤ`)
  ∀ f : ℤ[X], Irreducible (f.map (Int.castRingHom ℚ)) → 4 ≤ f.natDegree →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ^ (f.natDegree - 2) ∣ f.eval n)) →
    ∃ c : ℝ, 0 < c ∧
      HasProd (fun p : Nat.Primes =>
        1 - (rootsMod f (p.val ^ (f.natDegree - 2)) : ℝ) / (p.val : ℝ) ^ (f.natDegree - 2)) c ∧
      Tendsto (fun N : ℕ =>
          ((#{n ∈ Finset.Icc 1 N | KFree (f.natDegree - 2) (f.eval ((n : ℕ) : ℤ))} : ℕ) : ℝ) / N)
        atTop (𝓝 c)

/-! ### Bridges to the OpenAI definitions -/

/-- `k`-free (all `m ≥ 2`) is the same as OpenAI's `PowerFree` (primes only); for every `k`. -/
theorem kFree_iff_powerFree (k : ℕ) (a : ℤ) :
    KFree k a ↔ OAI.QuarticPowerFree.PowerFree k a := by
  constructor
  · rintro ⟨-, h⟩ p hp
    exact h p hp.two_le
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact h 2 Nat.prime_two (dvd_zero _)
    · intro m hm hdvd
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      exact h p hp (dvd_trans (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpm) k) hdvd)

/-- Evaluating the reduction of `f` mod `q` at an integer is reducing the integer value. -/
theorem eval_map_intCast (f : ℤ[X]) (q : ℕ) (z : ℤ) :
    (f.map (Int.castRingHom (ZMod q))).eval (z : ZMod q) = ((f.eval z : ℤ) : ZMod q) := by
  rw [eval_intCast_map]
  rfl

theorem root_iff_dvd (f : ℤ[X]) (q : ℕ) (z : ℤ) :
    (f.map (Int.castRingHom (ZMod q))).eval (z : ZMod q) = 0 ↔ (q : ℤ) ∣ f.eval z := by
  rw [eval_map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- OpenAI's residue count `rho` equals the number of roots in `ZMod q`, for `q > 0`. -/
theorem rho_eq_rootsMod (f : ℤ[X]) (q : ℕ) (hq : 0 < q) :
    OAI.QuarticPowerFree.rho f q = rootsMod f q := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  unfold OAI.QuarticPowerFree.rho rootsMod
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_nbij' (fun a : ℕ => (a : ZMod q)) (fun x : ZMod q => x.val) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
      true_and] at ha ⊢
    have h := (root_iff_dvd f q (a : ℤ)).mpr ha.2
    rwa [Int.cast_natCast] at h
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
      true_and] at hx ⊢
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← root_iff_dvd, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hx
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha.1]
  · intro x _
    simp only [ZMod.natCast_zmod_val]

/-- "Some value of `f` escapes `p ^ k`" implies OpenAI's `LocallyAdmissible f k`. -/
theorem locallyAdmissible_of_exists (f : ℤ[X]) (k : ℕ)
    (h : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval n)) :
    OAI.QuarticPowerFree.LocallyAdmissible f k := by
  intro p hp
  obtain ⟨n, hn⟩ := h p hp
  have hq : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨hq.ne'⟩
  rw [rho_eq_rootsMod f _ hq, rootsMod]
  calc Nat.card {x : ZMod (p ^ k) // (f.map (Int.castRingHom (ZMod (p ^ k)))).eval x = 0}
      < Nat.card (ZMod (p ^ k)) := by
        refine Finite.card_subtype_lt (x := ((n : ℤ) : ZMod (p ^ k))) ?_
        rw [root_iff_dvd]
        push_cast
        exact hn
    _ = p ^ k := Nat.card_zmod _

/-- Counting function bridge: OpenAI's `count f k N` is our count of `k`-free values. -/
theorem count_natCast_eq (f : ℤ[X]) (k N : ℕ)
    [DecidablePred fun n : ℕ => KFree k (f.eval (n : ℤ))] :
    OAI.QuarticPowerFree.count f k (N : ℝ) =
      #{n ∈ Finset.Icc 1 N | KFree k (f.eval ((n : ℕ) : ℤ))} := by
  unfold OAI.QuarticPowerFree.count
  rw [Nat.floor_natCast]
  refine congrArg Finset.card (Finset.ext fun n => ?_)
  simp only [Finset.mem_filter, kFree_iff_powerFree]

/-! ### The derivation -/

/-- `G9PFStmt.Statement` follows from (the statement of) `OAI.QuarticPowerFree.allDegrees`. -/
theorem statement_of_allDegrees
    (hA : ∀ f : Polynomial ℤ, Irreducible (f.map (Int.castRingHom ℚ)) → 4 ≤ f.natDegree →
      OAI.QuarticPowerFree.LocallyAdmissible f (f.natDegree - 2) →
      OAI.QuarticPowerFree.DensityStatement f (f.natDegree - 2)) :
    Statement := by
  classical
  intro f hirr hdeg hloc
  obtain ⟨hmul, hpos, hlo⟩ :=
    hA f hirr hdeg (locallyAdmissible_of_exists f _ hloc)
  set k := f.natDegree - 2 with hk
  set c := OAI.QuarticPowerFree.densityConstant f k with hc
  refine ⟨c, hpos, ?_, ?_⟩
  · have hfun : (fun p : Nat.Primes => 1 - (rootsMod f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k) =
        OAI.QuarticPowerFree.localFactor f k := by
      funext p
      rw [OAI.QuarticPowerFree.localFactor, rho_eq_rootsMod f _ (pow_pos p.prop.pos k)]
    rw [hfun]
    exact hmul.hasProd
  · have h1 : Tendsto (fun X : ℝ => ((OAI.QuarticPowerFree.count f k X : ℝ) - c * X) / X)
        atTop (𝓝 0) := hlo.tendsto_div_nhds_zero
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).add_const c
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply, count_natCast_eq]
    rw [sub_div, mul_div_cancel_right₀ _ hN', sub_add_cancel]

/-- The independent phrasing, closed using the OpenAI theorem
`OAI.QuarticPowerFree.allDegrees`. -/
theorem pf_closed : Statement :=
  statement_of_allDegrees OAI.QuarticPowerFree.allDegrees

/-- info: 'G9PFStmt.pf_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pf_closed

end G9PFStmt
