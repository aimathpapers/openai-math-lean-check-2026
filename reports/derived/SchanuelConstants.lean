/-
Written by the checking session (not part of the repository under test).

# Eight classical constants are algebraically independent, from Schanuel's conjecture

What is proved.  Over `ℚ`, the eight real numbers
  `e, π, log π, e^π, e^e, π^e, π^π, e^(π²)`
are algebraically independent (`eight`).  Hence so are the five numbers `e, π, log π, e^π, π^e`
(`five`, the corollary stated in the Schanuel write-up), the three numbers `e, π, log π`
(`e_pi_logpi`) and the pair `e, π` (`e_pi`).  Also `π, log 2, 2^π` are algebraically independent
(`pi_log2_two_pow_pi`).

Status without Schanuel (RECALLED from the literature, not checked in this session): none of these
statements is known unconditionally.  Known results include the transcendence of `e` (Hermite) and
of `π` (Lindemann), of `e^π` (Gelfond, since `e^π = (-1)^(-i)`), and the algebraic independence of
`π, e^π, Γ(1/4)` (Nesterenko, 1996).  The algebraic independence of `e` and `π` is open; it is not
even known whether `e + π`, `e·π`, `π^e`, `e^e`, `π^π` or `log π` is irrational.

Structure.
* `SchanuelHyp` is Schanuel's conjecture written with Mathlib only (a copy of `G9Stmt.Schanuel`).
* The transfer lemmas `algebraicIndependent_of_schanuel(_of_mem)` and the conditional theorems
  `e_pi_of_schanuel`, `e_pi_logpi_of_schanuel`, `eight_of_schanuel`, `five_of_schanuel`,
  `pi_log2_two_pow_pi_of_schanuel` use Mathlib only and take `SchanuelHyp` as a hypothesis; they
  depend on nothing from the library under test.  (`log_pi_ne_ratCast`: if `e, π` are algebraically
  independent then `log π` is irrational; Mathlib only.)
* `schanuelHyp` discharges the hypothesis with OpenAI's `OAI.NumberTheory.Transcendence.schanuel`,
  and `e_pi`, `e_pi_logpi`, `eight`, `five`, `pi_log2_two_pow_pi` are the unconditional versions.
* The `#guard_msgs` blocks at the end pin the axioms of every conditional and unconditional theorem
  to `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib
import OAI.NumberTheory.Transcendence.Schanuel

namespace G9Derived.SchanuelConstants

/-! ### Conditional results (Mathlib only) -/

/-- **Schanuel's conjecture**, written with Mathlib only (a copy of `G9Stmt.Schanuel` in
`Check/SchanuelStatementOnly.lean`): if `z 0, ..., z (n-1)` are linearly independent over `ℚ`, then
`ℚ(z, exp z)` has transcendence degree at least `n` over `ℚ`. -/
def SchanuelHyp : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- **Transfer lemma** (Mathlib only).  If `z` is `ℚ`-linearly independent and every `z k` and
`exp (z k)` is algebraic over `ℚ(y)`, where `y` has the same length `n`, then Schanuel's conjecture
forces `y` to be algebraically independent over `ℚ`.

Proof: let `A` be the algebraic closure of `ℚ(y)` in `ℂ`.  Then `ℚ(z, exp z) ≤ A`, so
`n ≤ trdeg ℚ(z, exp z) ≤ trdeg A`.  Every element of `A` is algebraic over `ℚ[y]`, so the
`n`-element family `y` (viewed in `A`) is a transcendence basis of `A`
(`Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite`), hence algebraically
independent, and this transfers back to `ℂ` along the injection `A → ℂ`. -/
theorem algebraicIndependent_of_schanuel (hS : SchanuelHyp) {n : ℕ} (z y : Fin n → ℂ)
    (hz : LinearIndependent ℚ z)
    (hzy : ∀ k, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) (z k))
    (hey : ∀ k, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) (Complex.exp (z k))) :
    AlgebraicIndependent ℚ y := by
  set F := IntermediateField.adjoin ℚ (Set.range y)
  let A : IntermediateField ℚ ℂ := (algebraicClosure F ℂ).restrictScalars ℚ
  have hmemA : ∀ x : ℂ, IsAlgebraic F x → x ∈ A := fun x hx =>
    (mem_algebraicClosure_iff (F := F) (E := ℂ)).mpr hx
  have hKA : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) ≤ A := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact hmemA _ (hzy k)
    · exact hmemA _ (hey k)
  have htr : (n : Cardinal) ≤ Algebra.trdeg ℚ A :=
    (hS n z hz).trans (trdeg_le_of_injective (IntermediateField.inclusion hKA)
      (IntermediateField.inclusion_injective hKA))
  have hyA : ∀ k, y k ∈ A := fun k => hmemA _
    (isAlgebraic_algebraMap (⟨y k, IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩⟩ : F))
  let y' : Fin n → A := fun k => ⟨y k, hyA k⟩
  have hval : A.val ∘ y' = y := rfl
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y')) A := by
    refine ⟨fun a => ?_⟩
    have h1 : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (a : ℂ) := by
      have : IsAlgebraic F (a : ℂ) := (mem_algebraicClosure_iff (F := F) (E := ℂ)).mp a.2
      exact (IntermediateField.isAlgebraic_adjoin_iff).mp this
    have h2 : (Algebra.adjoin ℚ (Set.range y')).map A.val = Algebra.adjoin ℚ (Set.range y) := by
      rw [AlgHom.map_adjoin, ← Set.range_comp, hval]
    rw [← h2] at h1
    exact h1.of_ringHom_of_comp_eq (A.val.subalgebraMap (Algebra.adjoin ℚ (Set.range y'))) A.val
      (AlgHom.subalgebraMap_surjective _ _) Subtype.val_injective (RingHom.ext fun _ => rfl)
  have hT := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ y'
    (by simpa using htr)
  have := hT.1.map' (f := A.val) Subtype.val_injective
  rwa [hval] at this

/-- Variant of the transfer lemma: it suffices that every `z k` and `exp (z k)` lies in the field
`ℚ(i, y)` (since `i` is algebraic, that field is algebraic over `ℚ(y)`). -/
theorem algebraicIndependent_of_schanuel_of_mem (hS : SchanuelHyp) {n : ℕ} (z y : Fin n → ℂ)
    (hz : LinearIndependent ℚ z)
    (hzy : ∀ k, z k ∈ IntermediateField.adjoin ℚ (insert Complex.I (Set.range y)))
    (hey : ∀ k, Complex.exp (z k) ∈ IntermediateField.adjoin ℚ (insert Complex.I (Set.range y))) :
    AlgebraicIndependent ℚ y := by
  set F := IntermediateField.adjoin ℚ (Set.range y)
  have hle : IntermediateField.adjoin ℚ (insert Complex.I (Set.range y)) ≤
      (algebraicClosure F ℂ).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | ⟨k, rfl⟩)
    · exact (mem_algebraicClosure_iff (F := F) (E := ℂ)).mpr (Complex.isIntegral_I F).isAlgebraic
    · exact (mem_algebraicClosure_iff (F := F) (E := ℂ)).mpr
        (isAlgebraic_algebraMap (⟨y k, IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩⟩ : F))
  exact algebraicIndependent_of_schanuel hS z y hz
    (fun k => (mem_algebraicClosure_iff (F := F) (E := ℂ)).mp (hle (hzy k)))
    (fun k => (mem_algebraicClosure_iff (F := F) (E := ℂ)).mp (hle (hey k)))

/-- Algebraic independence of real numbers follows from that of their images in `ℂ`. -/
theorem algebraicIndependent_real {ι : Type*} {x : ι → ℝ}
    (h : AlgebraicIndependent ℚ (fun i => (x i : ℂ))) : AlgebraicIndependent ℚ x :=
  AlgebraicIndependent.of_comp Complex.ofRealHom.toRatAlgHom h

/-- **e and π** are algebraically independent, under Schanuel.
`z = (1, π i)`, `exp z = (e, -1)`. -/
theorem e_pi_of_schanuel (hS : SchanuelHyp) : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] := by
  apply algebraicIndependent_real
  set y : Fin 2 → ℂ := fun i => ((![Real.exp 1, Real.pi] : Fin 2 → ℝ) i : ℂ)
  set G := IntermediateField.adjoin ℚ (insert Complex.I (Set.range y))
  have hI : Complex.I ∈ G := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hmem : ∀ k, y k ∈ G := fun k =>
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  have he : ((Real.exp 1 : ℝ) : ℂ) ∈ G := hmem 0
  have hpi : ((Real.pi : ℝ) : ℂ) ∈ G := hmem 1
  refine algebraicIndependent_of_schanuel_of_mem hS ![1, (Real.pi : ℂ) * Complex.I] y ?_ ?_ ?_
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [Rat.smul_def, Rat.smul_def] at hst
    have h1 := congrArg Complex.re hst
    have h2 := congrArg Complex.im hst
    simp [-Complex.ofReal_exp] at h1 h2
    exact ⟨h1, h2⟩
  · intro k
    fin_cases k
    · show (1 : ℂ) ∈ G
      exact G.one_mem
    · show (Real.pi : ℂ) * Complex.I ∈ G
      exact G.mul_mem hpi hI
  · intro k
    fin_cases k
    · show Complex.exp 1 ∈ G
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
      exact he
    · show Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ G
      rw [Complex.exp_pi_mul_I]
      exact G.neg_mem G.one_mem

/-- If `e, π` are algebraically independent then `log π` is irrational: otherwise
`π ^ den = e ^ num`, but `π` is transcendental over `ℚ(e)`. -/
theorem log_pi_ne_ratCast (h : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]) (q : ℚ) :
    Real.log Real.pi ≠ q := by
  intro hq
  have hT : Transcendental (Algebra.adjoin ℚ ((![Real.exp 1, Real.pi] : Fin 2 → ℝ) '' {0}))
      ((![Real.exp 1, Real.pi] : Fin 2 → ℝ) 1) := h.transcendental_adjoin (by simp)
  have himg : ((![Real.exp 1, Real.pi] : Fin 2 → ℝ) '' {0}) = {Real.exp 1} := by simp
  rw [himg] at hT
  have hT' : Transcendental (IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ)) Real.pi :=
    IntermediateField.transcendental_adjoin_iff.mpr hT
  have hpi : Real.pi = Real.exp q := by rw [← hq, Real.exp_log Real.pi_pos]
  have hnum : ((q.den : ℝ) * (q : ℝ)) = (q.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num q
  have hpow : Real.pi ^ q.den = Real.exp 1 ^ q.num := by
    rw [hpi, ← Real.exp_nat_mul, hnum, ← Real.rpow_intCast, Real.exp_one_rpow]
  apply hT'.pow q.den_pos
  rw [hpow]
  exact isAlgebraic_algebraMap (⟨_, zpow_mem (IntermediateField.subset_adjoin ℚ _
    (Set.mem_singleton _)) _⟩ : IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ))

/-- **e, π, log π** are algebraically independent, under Schanuel.
`z = (1, π i, log π)`, `exp z = (e, -1, π)`; linear independence uses `log_pi_ne_ratCast`. -/
theorem e_pi_logpi_of_schanuel (hS : SchanuelHyp) :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.pi, Real.log Real.pi] := by
  have hep := e_pi_of_schanuel hS
  apply algebraicIndependent_real
  set y : Fin 3 → ℂ := fun i => ((![Real.exp 1, Real.pi, Real.log Real.pi] : Fin 3 → ℝ) i : ℂ)
  set G := IntermediateField.adjoin ℚ (insert Complex.I (Set.range y))
  have hI : Complex.I ∈ G := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hmem : ∀ k, y k ∈ G := fun k =>
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  have he : ((Real.exp 1 : ℝ) : ℂ) ∈ G := hmem 0
  have hpi : ((Real.pi : ℝ) : ℂ) ∈ G := hmem 1
  have hL : ((Real.log Real.pi : ℝ) : ℂ) ∈ G := hmem 2
  refine algebraicIndependent_of_schanuel_of_mem hS
    ![1, (Real.pi : ℂ) * Complex.I, ((Real.log Real.pi : ℝ) : ℂ)] y ?_ ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Rat.smul_def] at hg
    have h1 := congrArg Complex.re hg
    have h2 := congrArg Complex.im hg
    simp [-Complex.ofReal_exp] at h1 h2
    have hg2 : g 2 = 0 := by
      by_contra hne
      have hne' : (g 2 : ℝ) ≠ 0 := by exact_mod_cast hne
      apply log_pi_ne_ratCast hep (-(g 0) / g 2)
      push_cast
      rw [eq_div_iff hne']
      linear_combination h1
    have hg0 : g 0 = 0 := by
      rw [hg2] at h1
      simpa using h1
    intro i
    fin_cases i
    · exact hg0
    · exact h2
    · exact hg2
  · intro k
    fin_cases k
    · show (1 : ℂ) ∈ G
      exact G.one_mem
    · show (Real.pi : ℂ) * Complex.I ∈ G
      exact G.mul_mem hpi hI
    · show ((Real.log Real.pi : ℝ) : ℂ) ∈ G
      exact hL
  · intro k
    fin_cases k
    · show Complex.exp 1 ∈ G
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
      exact he
    · show Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ G
      rw [Complex.exp_pi_mul_I]
      exact G.neg_mem G.one_mem
    · show Complex.exp ((Real.log Real.pi : ℝ) : ℂ) ∈ G
      rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
      exact hpi

/-- **The eight constants** `e, π, log π, e^π, e^e, π^e, π^π, e^(π²)` are algebraically
independent, under Schanuel.  `z = (1, π i, π, π·π, e, log π, log π·e, log π·π)` with
`exp z = (e, -1, e^π, e^(π²), e^e, π, π^e, π^π)`.  Linear independence: the imaginary part kills
`π i`; the real part is the value at `(e, π, log π)` of a `ℚ`-polynomial with coefficients on the
monomials `1, Y, Y², X, Z, XZ, YZ`, which vanishes identically by `e_pi_logpi_of_schanuel`, and its
values at seven rational points force every coefficient to be `0`. -/
theorem eight_of_schanuel (hS : SchanuelHyp) :
    AlgebraicIndependent ℚ (![Real.exp 1, Real.pi, Real.log Real.pi, Real.exp Real.pi,
      Real.exp (Real.exp 1), Real.pi ^ Real.exp 1, Real.pi ^ Real.pi,
      Real.exp (Real.pi ^ 2)] : Fin 8 → ℝ) := by
  have h3 := e_pi_logpi_of_schanuel hS
  apply algebraicIndependent_real
  set y : Fin 8 → ℂ := fun i => ((![Real.exp 1, Real.pi, Real.log Real.pi, Real.exp Real.pi,
      Real.exp (Real.exp 1), Real.pi ^ Real.exp 1, Real.pi ^ Real.pi,
      Real.exp (Real.pi ^ 2)] : Fin 8 → ℝ) i : ℂ)
  set G := IntermediateField.adjoin ℚ (insert Complex.I (Set.range y))
  have hI : Complex.I ∈ G := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hmem : ∀ k, y k ∈ G := fun k =>
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  have he : ((Real.exp 1 : ℝ) : ℂ) ∈ G := hmem 0
  have hpi : ((Real.pi : ℝ) : ℂ) ∈ G := hmem 1
  have hL : ((Real.log Real.pi : ℝ) : ℂ) ∈ G := hmem 2
  have hepi : ((Real.exp Real.pi : ℝ) : ℂ) ∈ G := hmem 3
  have hee : ((Real.exp (Real.exp 1) : ℝ) : ℂ) ∈ G := hmem 4
  have hpie : ((Real.pi ^ Real.exp 1 : ℝ) : ℂ) ∈ G := hmem 5
  have hpipi : ((Real.pi ^ Real.pi : ℝ) : ℂ) ∈ G := hmem 6
  have hepi2 : ((Real.exp (Real.pi ^ 2) : ℝ) : ℂ) ∈ G := hmem 7
  have hmul : ∀ a b : ℝ, (a : ℂ) ∈ G → (b : ℂ) ∈ G → ((a * b : ℝ) : ℂ) ∈ G :=
    fun a b ha hb => by rw [Complex.ofReal_mul]; exact G.mul_mem ha hb
  refine algebraicIndependent_of_schanuel_of_mem hS
    ![1, (Real.pi : ℂ) * Complex.I, ((Real.pi : ℝ) : ℂ), ((Real.pi * Real.pi : ℝ) : ℂ),
      ((Real.exp 1 : ℝ) : ℂ), ((Real.log Real.pi : ℝ) : ℂ),
      ((Real.log Real.pi * Real.exp 1 : ℝ) : ℂ), ((Real.log Real.pi * Real.pi : ℝ) : ℂ)] y
    ?_ ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_eight, Rat.smul_def] at hg
    have h1 := congrArg Complex.re hg
    have h2 := congrArg Complex.im hg
    simp [-Complex.ofReal_exp] at h1 h2
    let P : MvPolynomial (Fin 3) ℚ := MvPolynomial.C (g 0) + MvPolynomial.C (g 2) * MvPolynomial.X 1
      + MvPolynomial.C (g 3) * (MvPolynomial.X 1 * MvPolynomial.X 1)
      + MvPolynomial.C (g 4) * MvPolynomial.X 0 + MvPolynomial.C (g 5) * MvPolynomial.X 2
      + MvPolynomial.C (g 6) * (MvPolynomial.X 2 * MvPolynomial.X 0)
      + MvPolynomial.C (g 7) * (MvPolynomial.X 2 * MvPolynomial.X 1)
    have hP : P = 0 := h3.eq_zero_of_aeval_eq_zero P (by
      simp [P]
      linear_combination h1)
    have hev : ∀ a : Fin 3 → ℚ, MvPolynomial.eval a P = 0 := fun a => by rw [hP, map_zero]
    have e000 := hev ![0, 0, 0]
    have e100 := hev ![1, 0, 0]
    have e010 := hev ![0, 1, 0]
    have e020 := hev ![0, 2, 0]
    have e001 := hev ![0, 0, 1]
    have e101 := hev ![1, 0, 1]
    have e011 := hev ![0, 1, 1]
    simp [P] at e000 e100 e010 e020 e001 e101 e011
    intro i
    fin_cases i
    · show g 0 = 0
      linarith
    · show g 1 = 0
      exact h2
    · show g 2 = 0
      linarith
    · show g 3 = 0
      linarith
    · show g 4 = 0
      linarith
    · show g 5 = 0
      linarith
    · show g 6 = 0
      linarith
    · show g 7 = 0
      linarith
  · intro k
    fin_cases k
    · show (1 : ℂ) ∈ G
      exact G.one_mem
    · show (Real.pi : ℂ) * Complex.I ∈ G
      exact G.mul_mem hpi hI
    · show ((Real.pi : ℝ) : ℂ) ∈ G
      exact hpi
    · show ((Real.pi * Real.pi : ℝ) : ℂ) ∈ G
      exact hmul _ _ hpi hpi
    · show ((Real.exp 1 : ℝ) : ℂ) ∈ G
      exact he
    · show ((Real.log Real.pi : ℝ) : ℂ) ∈ G
      exact hL
    · show ((Real.log Real.pi * Real.exp 1 : ℝ) : ℂ) ∈ G
      exact hmul _ _ hL he
    · show ((Real.log Real.pi * Real.pi : ℝ) : ℂ) ∈ G
      exact hmul _ _ hL hpi
  · intro k
    fin_cases k
    · show Complex.exp 1 ∈ G
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
      exact he
    · show Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ G
      rw [Complex.exp_pi_mul_I]
      exact G.neg_mem G.one_mem
    · show Complex.exp ((Real.pi : ℝ) : ℂ) ∈ G
      rw [← Complex.ofReal_exp]
      exact hepi
    · show Complex.exp ((Real.pi * Real.pi : ℝ) : ℂ) ∈ G
      rw [← Complex.ofReal_exp, ← pow_two]
      exact hepi2
    · show Complex.exp ((Real.exp 1 : ℝ) : ℂ) ∈ G
      rw [← Complex.ofReal_exp]
      exact hee
    · show Complex.exp ((Real.log Real.pi : ℝ) : ℂ) ∈ G
      rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
      exact hpi
    · show Complex.exp ((Real.log Real.pi * Real.exp 1 : ℝ) : ℂ) ∈ G
      rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos]
      exact hpie
    · show Complex.exp ((Real.log Real.pi * Real.pi : ℝ) : ℂ) ∈ G
      rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos]
      exact hpipi

/-- **The five constants** `e, π, log π, e^π, π^e` (the corollary stated in the Schanuel
write-up) are algebraically independent, under Schanuel: a subfamily of the eight. -/
theorem five_of_schanuel (hS : SchanuelHyp) :
    AlgebraicIndependent ℚ (![Real.exp 1, Real.pi, Real.log Real.pi, Real.exp Real.pi,
      Real.pi ^ Real.exp 1] : Fin 5 → ℝ) := by
  have h8 := (eight_of_schanuel hS).comp (![0, 1, 2, 3, 5] : Fin 5 → Fin 8) (by decide)
  convert h8 using 1
  funext k
  fin_cases k <;> rfl

/-- **π, log 2, 2^π** are algebraically independent, under Schanuel.
`z = (π i, log 2, log 2·π)`, `exp z = (-1, 2, 2^π)`; linear independence uses `log 2 ≠ 0` and the
irrationality of `π` (`irrational_pi`, in Mathlib). -/
theorem pi_log2_two_pow_pi_of_schanuel (hS : SchanuelHyp) :
    AlgebraicIndependent ℚ ![Real.pi, Real.log 2, (2 : ℝ) ^ Real.pi] := by
  apply algebraicIndependent_real
  set y : Fin 3 → ℂ := fun i => ((![Real.pi, Real.log 2, (2 : ℝ) ^ Real.pi] : Fin 3 → ℝ) i : ℂ)
  set G := IntermediateField.adjoin ℚ (insert Complex.I (Set.range y))
  have hI : Complex.I ∈ G := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hmem : ∀ k, y k ∈ G := fun k =>
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  have hpi : ((Real.pi : ℝ) : ℂ) ∈ G := hmem 0
  have hl2 : ((Real.log 2 : ℝ) : ℂ) ∈ G := hmem 1
  have h2pi : (((2 : ℝ) ^ Real.pi : ℝ) : ℂ) ∈ G := hmem 2
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine algebraicIndependent_of_schanuel_of_mem hS
    ![(Real.pi : ℂ) * Complex.I, ((Real.log 2 : ℝ) : ℂ), ((Real.log 2 * Real.pi : ℝ) : ℂ)] y
    ?_ ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Rat.smul_def] at hg
    generalize Real.log 2 = l at hg hlog2
    have h1 := congrArg Complex.re hg
    have h2 := congrArg Complex.im hg
    simp at h1 h2
    have h12 : (g 1 : ℝ) + g 2 * Real.pi = 0 := by
      have : ((g 1 : ℝ) + g 2 * Real.pi) * l = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_right hlog2
    have hg2 : g 2 = 0 := by
      by_contra hne
      have hne' : (g 2 : ℝ) ≠ 0 := by exact_mod_cast hne
      apply irrational_pi.ne_rat (-(g 1) / g 2)
      push_cast
      rw [eq_div_iff hne']
      linear_combination h12
    have hg1 : g 1 = 0 := by
      rw [hg2] at h12
      simpa using h12
    intro i
    fin_cases i
    · exact h2
    · exact hg1
    · exact hg2
  · intro k
    fin_cases k
    · show (Real.pi : ℂ) * Complex.I ∈ G
      exact G.mul_mem hpi hI
    · show ((Real.log 2 : ℝ) : ℂ) ∈ G
      exact hl2
    · show ((Real.log 2 * Real.pi : ℝ) : ℂ) ∈ G
      rw [Complex.ofReal_mul]
      exact G.mul_mem hl2 hpi
  · intro k
    fin_cases k
    · show Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ G
      rw [Complex.exp_pi_mul_I]
      exact G.neg_mem G.one_mem
    · show Complex.exp ((Real.log 2 : ℝ) : ℂ) ∈ G
      rw [← Complex.ofReal_exp, Real.exp_log two_pos, Complex.ofReal_ofNat]
      exact ofNat_mem G 2
    · show Complex.exp ((Real.log 2 * Real.pi : ℝ) : ℂ) ∈ G
      rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos two_pos]
      exact h2pi

/-! ### Discharging the hypothesis with OpenAI's theorem -/

/-- `SchanuelHyp` holds, by OpenAI's machine-checked `OAI.NumberTheory.Transcendence.schanuel`
(whose statement is literally `SchanuelHyp`). -/
theorem schanuelHyp : SchanuelHyp := fun n z hz =>
  OAI.NumberTheory.Transcendence.schanuel n z hz

/-- **e and π are algebraically independent** (unconditional, via OpenAI's Schanuel proof). -/
theorem e_pi : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] :=
  e_pi_of_schanuel schanuelHyp

/-- **e, π, log π are algebraically independent** (unconditional, via OpenAI's Schanuel proof). -/
theorem e_pi_logpi : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi, Real.log Real.pi] :=
  e_pi_logpi_of_schanuel schanuelHyp

/-- **The eight constants are algebraically independent** (unconditional, via OpenAI's Schanuel
proof). -/
theorem eight :
    AlgebraicIndependent ℚ (![Real.exp 1, Real.pi, Real.log Real.pi, Real.exp Real.pi,
      Real.exp (Real.exp 1), Real.pi ^ Real.exp 1, Real.pi ^ Real.pi,
      Real.exp (Real.pi ^ 2)] : Fin 8 → ℝ) :=
  eight_of_schanuel schanuelHyp

/-- **The five constants are algebraically independent** (unconditional, via OpenAI's Schanuel
proof). -/
theorem five :
    AlgebraicIndependent ℚ (![Real.exp 1, Real.pi, Real.log Real.pi, Real.exp Real.pi,
      Real.pi ^ Real.exp 1] : Fin 5 → ℝ) :=
  five_of_schanuel schanuelHyp

/-- **π, log 2, 2^π are algebraically independent** (unconditional, via OpenAI's Schanuel
proof). -/
theorem pi_log2_two_pow_pi : AlgebraicIndependent ℚ ![Real.pi, Real.log 2, (2 : ℝ) ^ Real.pi] :=
  pi_log2_two_pow_pi_of_schanuel schanuelHyp

end G9Derived.SchanuelConstants

/--
info: 'G9Derived.SchanuelConstants.algebraicIndependent_of_schanuel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.algebraicIndependent_of_schanuel

/--
info: 'G9Derived.SchanuelConstants.algebraicIndependent_of_schanuel_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.algebraicIndependent_of_schanuel_of_mem

/-- info: 'G9Derived.SchanuelConstants.e_pi_of_schanuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.e_pi_of_schanuel

/-- info: 'G9Derived.SchanuelConstants.e_pi_logpi_of_schanuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.e_pi_logpi_of_schanuel

/-- info: 'G9Derived.SchanuelConstants.eight_of_schanuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.eight_of_schanuel

/-- info: 'G9Derived.SchanuelConstants.five_of_schanuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.five_of_schanuel

/-- info: 'G9Derived.SchanuelConstants.pi_log2_two_pow_pi_of_schanuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.pi_log2_two_pow_pi_of_schanuel

/-- info: 'G9Derived.SchanuelConstants.schanuelHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.schanuelHyp

/-- info: 'G9Derived.SchanuelConstants.e_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.e_pi

/-- info: 'G9Derived.SchanuelConstants.e_pi_logpi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.e_pi_logpi

/-- info: 'G9Derived.SchanuelConstants.eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.eight

/-- info: 'G9Derived.SchanuelConstants.five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.five

/-- info: 'G9Derived.SchanuelConstants.pi_log2_two_pow_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.SchanuelConstants.pi_log2_two_pow_pi
