/-
Written by the checking session (not part of the repository under test).

# The exponential tower `e, e^e, e^(e^e), …` is algebraically independent, from Schanuel

What is proved.  Let `tower 0 = 1` and `tower (k + 1) = exp (tower k)` in `ℂ`, so `tower 1 = e`,
`tower 2 = e^e`, `tower 3 = e^(e^e)`.  For every `n`, the `n` numbers `tower 1, …, tower n` are
algebraically independent over `ℚ` (`tower_algebraicIndependent`).  In particular
`e, e^e, e^(e^e)` are algebraically independent over `ℚ`, both as complex numbers
(`e_tower3`, stated with `Complex.exp`) and as real numbers (`e_tower3_real`, stated with
`Real.exp`); likewise `e, e^e, e^(e^e), e^(e^(e^e))` (`e_tower4`, `e_tower4_real`).
The real tower `towerReal` of every height (`towerReal_algebraicIndependent`), and the tower over
`π`: `piTower 0 = π`, `piTower (k + 1) = exp (piTower k)`, so that `π, e^π, e^(e^π), …` (any
height) are algebraically independent (`piTower_algebraicIndependent`, `pi_tower3`).

Status without Schanuel (RECALLED from the literature, not checked in this session): open.  `e` is
transcendental (Hermite), but it is not known whether `e^e` is irrational, let alone whether
`e` and `e^e` are algebraically independent.  For the `π` tower, `π, e^π` are known to be
algebraically independent (Nesterenko 1996); `e^(e^π)` is not known to be irrational.

Proof for the `π` tower (`piTower_step_of_schanuel`): Schanuel on
`z = (π i, π, e^π, …, piTower (n-1))`, `exp z = (-1, e^π, …, piTower n)`, through the membership
transfer lemma (`ℚ(i, π, …, piTower n)` contains every `z k` and `exp (z k)`).  `z` is linearly
independent: the imaginary part kills the coefficient of `π i`, and the real entries
`piTower 0, …, piTower (n-1)` are linearly independent by the previous step (algebraic
independence implies linear independence).

Proof (induction on `n`).  Apply Schanuel to `z = (tower 0, …, tower (n-1)) = (1, e, …)`, whose
exponentials are `y = (tower 1, …, tower n)`.  Every `z k` is `1` or some `y j`, and every
`exp (z k)` is `y k`, so the transfer lemma `algebraicIndependent_of_schanuel` (from
`Check/Derived/SchanuelConstants.lean`) gives the algebraic independence of `y` once `z` is
`ℚ`-linearly independent.  For `n = m + 1`, `z = (1, tower 1, …, tower m)`, and by induction
`tower 1, …, tower m` are algebraically independent, so `z` is linearly independent
(`linearIndependent_cons_one`: `aeval` is injective and sends the distinct monomials
`1, X 0, …, X (m-1)` to `z`).  For `n = 3` this is the standard argument: Schanuel on `(1, e)`
gives `e, e^e` independent; then `1, e, e^e` are linearly independent and Schanuel on
`(1, e, e^e)` gives the claim.

Structure (as in `SchanuelConstants.lean`).
* `SchanuelHyp` and the transfer lemmas are imported from `Check/Derived/SchanuelConstants.lean`
  (Mathlib-only statement of Schanuel; Mathlib-only proofs).
* The `…_of_schanuel` theorems take `SchanuelHyp` as a hypothesis and use Mathlib only.
* `schanuelHyp` (OpenAI's `OAI.NumberTheory.Transcendence.schanuel`) discharges it.
-/
import Mathlib
import Check.Derived.SchanuelConstants

namespace G9Derived.SchanuelTower

open G9Derived.SchanuelConstants

/-- The exponential tower in `ℂ`: `tower 0 = 1`, `tower (k + 1) = exp (tower k)`. -/
noncomputable def tower : ℕ → ℂ
  | 0 => 1
  | k + 1 => Complex.exp (tower k)

/-- The exponential tower in `ℝ`: `towerReal 0 = 1`, `towerReal (k + 1) = exp (towerReal k)`. -/
noncomputable def towerReal : ℕ → ℝ
  | 0 => 1
  | k + 1 => Real.exp (towerReal k)

lemma ofReal_towerReal (k : ℕ) : ((towerReal k : ℝ) : ℂ) = tower k := by
  induction k with
  | zero => simp [towerReal, tower]
  | succ k ih => rw [towerReal, tower, Complex.ofReal_exp, ih]

/-! ### Conditional results (Mathlib only) -/

/-- If `x 0, …, x (m-1)` are algebraically independent over `ℚ`, then `1, x 0, …, x (m-1)` are
linearly independent over `ℚ`: they are the images of the distinct monomials `1, X 0, …, X (m-1)`
under the injective map `aeval x`. -/
theorem linearIndependent_cons_one {m : ℕ} {x : Fin m → ℂ} (hx : AlgebraicIndependent ℚ x) :
    LinearIndependent ℚ (Fin.cons 1 x : Fin (m + 1) → ℂ) := by
  let f : Fin (m + 1) → (Fin m →₀ ℕ) := Fin.cons 0 (fun i => Finsupp.single i 1)
  have hf : Function.Injective f := by
    refine Fin.cons_injective_iff.2 ⟨?_, Finsupp.single_left_injective one_ne_zero⟩
    rintro ⟨i, hi⟩
    exact Finsupp.single_ne_zero.2 one_ne_zero hi
  have hmono := (MvPolynomial.basisMonomials (Fin m) ℚ).linearIndependent.comp f hf
  have himg := hmono.map' (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 hx)
  convert himg using 1
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [f, ← MvPolynomial.one_def]
  · simp only [Fin.cons_succ, Function.comp_apply, MvPolynomial.coe_basisMonomials, f,
      AlgHom.toLinearMap_apply]
    rw [← MvPolynomial.X, MvPolynomial.aeval_X]

/-- **The exponential tower** `e, e^e, …` (of any height `n`) is algebraically independent over
`ℚ`, under Schanuel.  Schanuel is applied to `z = (1, e, …, tower (n-1))`, `exp z = y`. -/
theorem tower_algebraicIndependent_of_schanuel (hS : SchanuelHyp) (n : ℕ) :
    AlgebraicIndependent ℚ (fun k : Fin n => tower ((k : ℕ) + 1)) := by
  induction n with
  | zero => exact algebraicIndependent_empty_type
  | succ m ih =>
    set y : Fin (m + 1) → ℂ := fun k => tower ((k : ℕ) + 1) with hy
    set F := IntermediateField.adjoin ℚ (Set.range y)
    have hmemF : ∀ v : ℂ, v ∈ F → IsAlgebraic F v := fun v hv =>
      isAlgebraic_algebraMap (⟨v, hv⟩ : F)
    have hyF : ∀ j, y j ∈ F := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
    refine algebraicIndependent_of_schanuel hS (fun k : Fin (m + 1) => tower (k : ℕ)) y
      ?_ ?_ ?_
    · have hz : (fun k : Fin (m + 1) => tower (k : ℕ)) =
          (Fin.cons 1 (fun k : Fin m => tower ((k : ℕ) + 1)) : Fin (m + 1) → ℂ) := by
        funext k
        refine Fin.cases ?_ (fun i => ?_) k
        · simp [tower]
        · simp
      rw [hz]
      exact linearIndependent_cons_one ih
    · intro k
      refine hmemF _ ?_
      refine Fin.cases ?_ (fun i => ?_) k
      · simp [tower]
      · have := hyF (Fin.castSucc i)
        simpa [hy] using this
    · intro k
      exact hmemF _ (hyF k)

/-- **e, e^e, e^(e^e)** are algebraically independent over `ℚ` (as complex numbers), under
Schanuel. -/
theorem e_tower3_of_schanuel (hS : SchanuelHyp) :
    AlgebraicIndependent ℚ ![Complex.exp 1, Complex.exp (Complex.exp 1),
      Complex.exp (Complex.exp (Complex.exp 1))] := by
  convert tower_algebraicIndependent_of_schanuel hS 3 using 1
  funext k
  fin_cases k <;> simp [tower]

/-- **e, e^e, e^(e^e)** are algebraically independent over `ℚ` (as real numbers), under
Schanuel. -/
theorem e_tower3_real_of_schanuel (hS : SchanuelHyp) :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.exp (Real.exp 1),
      Real.exp (Real.exp (Real.exp 1))] := by
  apply algebraicIndependent_real
  convert e_tower3_of_schanuel hS using 1
  funext k
  fin_cases k <;> simp

/-- **e, e^e, e^(e^e), e^(e^(e^e))** are algebraically independent over `ℚ` (complex), under
Schanuel. -/
theorem e_tower4_of_schanuel (hS : SchanuelHyp) :
    AlgebraicIndependent ℚ ![Complex.exp 1, Complex.exp (Complex.exp 1),
      Complex.exp (Complex.exp (Complex.exp 1)),
      Complex.exp (Complex.exp (Complex.exp (Complex.exp 1)))] := by
  convert tower_algebraicIndependent_of_schanuel hS 4 using 1
  funext k
  fin_cases k <;> simp [tower]

/-- **e, e^e, e^(e^e), e^(e^(e^e))** are algebraically independent over `ℚ` (real), under
Schanuel. -/
theorem e_tower4_real_of_schanuel (hS : SchanuelHyp) :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.exp (Real.exp 1),
      Real.exp (Real.exp (Real.exp 1)), Real.exp (Real.exp (Real.exp (Real.exp 1)))] := by
  apply algebraicIndependent_real
  convert e_tower4_of_schanuel hS using 1
  funext k
  fin_cases k <;> simp

/-- The real tower of any height is algebraically independent over `ℚ`, under Schanuel. -/
theorem towerReal_algebraicIndependent_of_schanuel (hS : SchanuelHyp) (n : ℕ) :
    AlgebraicIndependent ℚ (fun k : Fin n => towerReal ((k : ℕ) + 1)) := by
  apply algebraicIndependent_real
  simpa only [ofReal_towerReal] using tower_algebraicIndependent_of_schanuel hS n

/-! ### The tower over `π` (Mathlib only, conditional) -/

/-- The exponential tower over `π` in `ℝ`: `piTower 0 = π`, `piTower (k + 1) = exp (piTower k)`,
so `piTower 1 = e^π`, `piTower 2 = e^(e^π)`. -/
noncomputable def piTower : ℕ → ℝ
  | 0 => Real.pi
  | k + 1 => Real.exp (piTower k)

/-- One step of the `π` tower, under Schanuel: if `piTower 0, …, piTower (n-1)` are `ℚ`-linearly
independent, then `piTower 0, …, piTower n` are algebraically independent.  Schanuel is applied to
`z = (π i, piTower 0, …, piTower (n-1))` with `exp z = (-1, piTower 1, …, piTower n)`; `z` is
linearly independent because `π i` is purely imaginary and the other entries are real. -/
theorem piTower_step_of_schanuel (hS : SchanuelHyp) (n : ℕ)
    (hlin : LinearIndependent ℚ (fun k : Fin n => piTower (k : ℕ))) :
    AlgebraicIndependent ℚ (fun k : Fin (n + 1) => piTower (k : ℕ)) := by
  apply algebraicIndependent_real
  set y : Fin (n + 1) → ℂ := fun k => ((piTower (k : ℕ) : ℝ) : ℂ) with hy
  set G := IntermediateField.adjoin ℚ (insert Complex.I (Set.range y))
  have hI : Complex.I ∈ G := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hmem : ∀ k, y k ∈ G := fun k =>
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  refine algebraicIndependent_of_schanuel_of_mem hS
    (Fin.cons ((Real.pi : ℂ) * Complex.I) (fun k : Fin n => ((piTower (k : ℕ) : ℝ) : ℂ))) y
    ?_ ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    simp only [Fin.cons_zero, Fin.cons_succ, Rat.smul_def] at hg
    have h1 := congrArg Complex.re hg
    have h2 := congrArg Complex.im hg
    simp [Complex.re_sum, Complex.im_sum] at h1 h2
    have hsucc : ∀ i : Fin n, g i.succ = 0 :=
      Fintype.linearIndependent_iff.1 hlin (fun i => g i.succ) (by simpa [Rat.smul_def] using h1)
    intro i
    refine Fin.cases ?_ hsucc i
    exact h2
  · intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · show (Real.pi : ℂ) * Complex.I ∈ G
      exact G.mul_mem (hmem 0) hI
    · show ((piTower (i : ℕ) : ℝ) : ℂ) ∈ G
      exact hmem (Fin.castSucc i)
  · intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · show Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ G
      rw [Complex.exp_pi_mul_I]
      exact G.neg_mem G.one_mem
    · show Complex.exp ((piTower (i : ℕ) : ℝ) : ℂ) ∈ G
      rw [← Complex.ofReal_exp]
      exact hmem (Fin.succ i)

/-- **The `π` tower** `π, e^π, e^(e^π), …` (any height `n + 1`) is algebraically independent over
`ℚ`, under Schanuel (induction with `piTower_step_of_schanuel`). -/
theorem piTower_algebraicIndependent_of_schanuel (hS : SchanuelHyp) (n : ℕ) :
    AlgebraicIndependent ℚ (fun k : Fin (n + 1) => piTower (k : ℕ)) := by
  induction n with
  | zero => exact piTower_step_of_schanuel hS 0 linearIndependent_empty_type
  | succ m ih => exact piTower_step_of_schanuel hS (m + 1) ih.linearIndependent

/-- **π, e^π, e^(e^π)** are algebraically independent over `ℚ`, under Schanuel. -/
theorem pi_tower3_of_schanuel (hS : SchanuelHyp) :
    AlgebraicIndependent ℚ ![Real.pi, Real.exp Real.pi, Real.exp (Real.exp Real.pi)] := by
  convert piTower_algebraicIndependent_of_schanuel hS 2 using 1
  funext k
  fin_cases k <;> simp [piTower]

/-! ### Unconditional versions (via OpenAI's Schanuel proof) -/

/-- **The exponential tower of any height is algebraically independent** (unconditional, via
OpenAI's Schanuel proof). -/
theorem tower_algebraicIndependent (n : ℕ) :
    AlgebraicIndependent ℚ (fun k : Fin n => tower ((k : ℕ) + 1)) :=
  tower_algebraicIndependent_of_schanuel schanuelHyp n

/-- **The real exponential tower of any height is algebraically independent** (unconditional). -/
theorem towerReal_algebraicIndependent (n : ℕ) :
    AlgebraicIndependent ℚ (fun k : Fin n => towerReal ((k : ℕ) + 1)) :=
  towerReal_algebraicIndependent_of_schanuel schanuelHyp n

/-- **e, e^e, e^(e^e) are algebraically independent over `ℚ`** (complex; unconditional). -/
theorem e_tower3 :
    AlgebraicIndependent ℚ ![Complex.exp 1, Complex.exp (Complex.exp 1),
      Complex.exp (Complex.exp (Complex.exp 1))] :=
  e_tower3_of_schanuel schanuelHyp

/-- **e, e^e, e^(e^e) are algebraically independent over `ℚ`** (real; unconditional). -/
theorem e_tower3_real :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.exp (Real.exp 1),
      Real.exp (Real.exp (Real.exp 1))] :=
  e_tower3_real_of_schanuel schanuelHyp

/-- **e, e^e, e^(e^e), e^(e^(e^e)) are algebraically independent over `ℚ`** (complex;
unconditional). -/
theorem e_tower4 :
    AlgebraicIndependent ℚ ![Complex.exp 1, Complex.exp (Complex.exp 1),
      Complex.exp (Complex.exp (Complex.exp 1)),
      Complex.exp (Complex.exp (Complex.exp (Complex.exp 1)))] :=
  e_tower4_of_schanuel schanuelHyp

/-- **e, e^e, e^(e^e), e^(e^(e^e)) are algebraically independent over `ℚ`** (real;
unconditional). -/
theorem e_tower4_real :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.exp (Real.exp 1),
      Real.exp (Real.exp (Real.exp 1)), Real.exp (Real.exp (Real.exp (Real.exp 1)))] :=
  e_tower4_real_of_schanuel schanuelHyp

/-- **The `π` tower of any height is algebraically independent** (unconditional). -/
theorem piTower_algebraicIndependent (n : ℕ) :
    AlgebraicIndependent ℚ (fun k : Fin (n + 1) => piTower (k : ℕ)) :=
  piTower_algebraicIndependent_of_schanuel schanuelHyp n

/-- **π, e^π, e^(e^π) are algebraically independent over `ℚ`** (unconditional). -/
theorem pi_tower3 :
    AlgebraicIndependent ℚ ![Real.pi, Real.exp Real.pi, Real.exp (Real.exp Real.pi)] :=
  pi_tower3_of_schanuel schanuelHyp

/-! ### Sanity checks -/

/-- The tower starts `1, e, e^e, e^(e^e)`. -/
example : tower 0 = 1 ∧ tower 1 = Complex.exp 1 ∧ tower 2 = Complex.exp (Complex.exp 1) ∧
    tower 3 = Complex.exp (Complex.exp (Complex.exp 1)) := by
  simp [tower]

/-- Consequence: `e^e` is irrational (indeed transcendental), unconditionally via OpenAI's
Schanuel proof.  (Not known without Schanuel.) -/
example : Irrational (Real.exp (Real.exp 1)) := by
  have h := (e_tower3_real.transcendental 1)
  intro ⟨q, hq⟩
  apply h
  rw [show ((![Real.exp 1, Real.exp (Real.exp 1), Real.exp (Real.exp (Real.exp 1))] : Fin 3 → ℝ) 1)
    = Real.exp (Real.exp 1) from rfl, ← hq]
  exact isAlgebraic_algebraMap q

end G9Derived.SchanuelTower

/-! ### Axiom pins -/

/-- info: 'G9Derived.SchanuelTower.linearIndependent_cons_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.linearIndependent_cons_one

/--
info: 'G9Derived.SchanuelTower.tower_algebraicIndependent_of_schanuel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms G9Derived.SchanuelTower.tower_algebraicIndependent_of_schanuel

/-- info: 'G9Derived.SchanuelTower.e_tower3_of_schanuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.e_tower3_of_schanuel

/-- info: 'G9Derived.SchanuelTower.e_tower3_real_of_schanuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.e_tower3_real_of_schanuel

/-- info: 'G9Derived.SchanuelTower.e_tower4_of_schanuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.e_tower4_of_schanuel

/-- info: 'G9Derived.SchanuelTower.e_tower4_real_of_schanuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.e_tower4_real_of_schanuel

/--
info: 'G9Derived.SchanuelTower.towerReal_algebraicIndependent_of_schanuel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms G9Derived.SchanuelTower.towerReal_algebraicIndependent_of_schanuel

/-- info: 'G9Derived.SchanuelTower.tower_algebraicIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.tower_algebraicIndependent

/-- info: 'G9Derived.SchanuelTower.towerReal_algebraicIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.towerReal_algebraicIndependent

/-- info: 'G9Derived.SchanuelTower.e_tower3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.e_tower3

/-- info: 'G9Derived.SchanuelTower.e_tower3_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.e_tower3_real

/-- info: 'G9Derived.SchanuelTower.e_tower4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.e_tower4

/-- info: 'G9Derived.SchanuelTower.e_tower4_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.e_tower4_real

/--
info: 'G9Derived.SchanuelTower.piTower_step_of_schanuel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms G9Derived.SchanuelTower.piTower_step_of_schanuel

/--
info: 'G9Derived.SchanuelTower.piTower_algebraicIndependent_of_schanuel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms G9Derived.SchanuelTower.piTower_algebraicIndependent_of_schanuel

/-- info: 'G9Derived.SchanuelTower.pi_tower3_of_schanuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.pi_tower3_of_schanuel

/-- info: 'G9Derived.SchanuelTower.piTower_algebraicIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.piTower_algebraicIndependent

/-- info: 'G9Derived.SchanuelTower.pi_tower3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelTower.pi_tower3
