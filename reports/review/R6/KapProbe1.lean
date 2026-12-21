import Mathlib

/-! R6 statement-fidelity probes for family 197 (Kaplansky direct finiteness):
`KaplanskyFinitelyPresented.lean` and `OddKaplansky.lean`.
Mathlib only; challenge definitions are copied verbatim (renamed namespace). No sorry. -/

namespace R6KapProbe1

/-! ## Copies of challenge statements -/

/-- Verbatim body of `OAI.KaplanskyCounterexample.MainClaim` (KaplanskyDirectFiniteness.lean:7-10). -/
def KDF_MainClaim : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
      ∃ a b : MonoidAlgebra K G, a * b = 1 ∧ b * a ≠ 1

/-- Verbatim statement of `finitelyPresented_counterexample` (KaplanskyFinitelyPresented.lean:8-11). -/
def KFP_Claim : Prop :=
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
      ∃ (G : Type) (_ : Group G) (_ : Group.IsFinitelyPresented G),
        (∃ (ℓ : ℕ) (_ : ℓ.Prime) (_ : Odd ℓ) (g : G), orderOf g = ℓ) ∧
        ∃ a_out b_out : MonoidAlgebra K G, a_out * b_out = 1 ∧ b_out * a_out ≠ 1

/-! Verbatim copy of OddKaplansky.lean:7-24. -/

@[irreducible] def sourceM : ℕ := Nat.choose 1200 600
@[irreducible] def sourcePrime : ℕ := Nat.minFac ((Nat.factorial sourceM)^2 + 1)

noncomputable section

def cellular {K G : Type} [Field K] [Group G]
    (d : MonoidAlgebra K G) (x : G → K) (g : G) : K :=
  d.coeff.sum fun u c => c * x (g * u)

def MainClaim : Prop :=
  sourcePrime.Prime ∧ Odd sourcePrime ∧
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K sourcePrime),
    Fintype.card K = sourcePrime^4 ∧
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
      (∃ g : G, g ≠ 1 ∧ IsOfFinOrder g) ∧
      ∃ a b : MonoidAlgebra K G,
        a * b = 1 ∧ b * a ≠ 1 ∧
        Function.Injective (cellular b) ∧ ¬ Function.Surjective (cellular b)

end

/-! ## (K1) KaplanskyFinitelyPresented strictly strengthens KaplanskyDirectFiniteness -/

/-- Mathlib's `Group.IsFinitelyPresented` implies `Group.FG`. -/
theorem fg_of_isFinitelyPresented {G : Type} [Group G] (h : Group.IsFinitelyPresented G) :
    Group.FG G := by
  obtain ⟨n, φ, hφ, _⟩ := h
  exact Group.fg_of_surjective hφ

theorem kfp_implies_kdf : KFP_Claim → KDF_MainClaim := by
  rintro ⟨K, hK, hKf, hK2, G, hG, hfp, -, a, b, hab, hba⟩
  exact ⟨K, hK, hKf, hK2, G, hG, fg_of_isFinitelyPresented hfp, a, b, hab, hba⟩

/-- `orderOf g = ℓ` with `ℓ` prime forces `g ≠ 1` and finite order (not a junk `orderOf = 0`). -/
theorem torsion_clause_genuine {G : Type} [Group G] (g : G) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (h : orderOf g = ℓ) : g ≠ 1 ∧ IsOfFinOrder g := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [orderOf_one] at h
    exact hℓ.one_lt.ne h
  · exact orderOf_pos_iff.mp (h ▸ hℓ.pos)

/-! ## (K2) Any witness group must be infinite -/

/-- For a finite field and a finite group, `K[G]` is directly finite. So every witness `G`
in KFP / KDF / OddKaplansky is necessarily infinite. -/
theorem directlyFinite_of_finite {K G : Type} [Field K] [Finite K] [Group G] [Finite G]
    (a b : MonoidAlgebra K G) (h : a * b = 1) : b * a = 1 := by
  have : Finite (G →₀ K) := Finite.of_equiv (G → K) Finsupp.equivFunOnFinite.symm
  have : Finite (MonoidAlgebra K G) := Finite.of_equiv (G →₀ K) MonoidAlgebra.coeffEquiv.symm
  exact mul_eq_one_symm h

/-! ## (K3) OddKaplansky: the prime and oddness conjuncts are automatic -/

theorem sourceM_ge_two : 2 ≤ sourceM := by
  have h := Nat.choose_le_middle 1 1200
  rw [show (1200 : ℕ) / 2 = 600 by norm_num, Nat.choose_one_right] at h
  unfold sourceM
  omega

theorem sourcePrime_prime_odd : sourcePrime.Prime ∧ Odd sourcePrime := by
  have hm := sourceM_ge_two
  have h2f : 2 ∣ Nat.factorial sourceM := Nat.dvd_factorial (by norm_num) hm
  have hne : (Nat.factorial sourceM)^2 + 1 ≠ 1 := by
    have hpos : 0 < (Nat.factorial sourceM)^2 := pow_pos (Nat.factorial_pos _) 2
    omega
  have hp : sourcePrime.Prime := by
    unfold sourcePrime
    exact Nat.minFac_prime hne
  refine ⟨hp, hp.odd_of_ne_two ?_⟩
  intro h2
  have hd : sourcePrime ∣ (Nat.factorial sourceM)^2 + 1 := by
    unfold sourcePrime
    exact Nat.minFac_dvd _
  rw [h2] at hd
  have h2sq : 2 ∣ (Nat.factorial sourceM)^2 := dvd_pow h2f two_ne_zero
  have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2sq).mp hd
  omega

/-! ## (K4) OddKaplansky: the cellular-automaton clause follows from `ab = 1`, `ba ≠ 1`
with the challenge's multiplication convention `x ↦ (g ↦ Σ_u d(u) x(g u))`. -/

section Cellular

variable {K G : Type} [Field K] [Group G]

theorem cellular_zero (x : G → K) (g : G) : cellular (0 : MonoidAlgebra K G) x g = 0 := by
  unfold cellular
  rw [MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

theorem cellular_add (d e : MonoidAlgebra K G) (x : G → K) (g : G) :
    cellular (d + e) x g = cellular d x g + cellular e x g := by
  unfold cellular
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro u; exact zero_mul _
  · intro u c₁ c₂; exact add_mul _ _ _

theorem cellular_single (u : G) (c : K) (x : G → K) (g : G) :
    cellular (MonoidAlgebra.single u c) x g = c * x (g * u) := by
  unfold cellular
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  exact zero_mul _

/-- Covariance: `cellular (d * e) = cellular d ∘ cellular e`. -/
theorem cellular_mul (d e : MonoidAlgebra K G) (x : G → K) (g : G) :
    cellular (d * e) x g = cellular d (cellular e x) g := by
  induction d using MonoidAlgebra.induction_linear generalizing g with
  | zero => rw [zero_mul, cellular_zero, cellular_zero]
  | add d₁ d₂ h₁ h₂ => rw [add_mul, cellular_add, cellular_add, h₁, h₂]
  | single u c =>
    rw [cellular_single]
    induction e using MonoidAlgebra.induction_linear generalizing g with
    | zero => rw [mul_zero, cellular_zero, cellular_zero, mul_zero]
    | add e₁ e₂ h₁ h₂ => rw [mul_add, cellular_add, h₁, h₂, cellular_add, mul_add]
    | single v c' =>
      rw [MonoidAlgebra.single_mul_single, cellular_single, cellular_single, mul_assoc, mul_assoc]

theorem cellular_one (x : G → K) : cellular (1 : MonoidAlgebra K G) x = x := by
  funext g
  rw [MonoidAlgebra.one_def, cellular_single, one_mul, mul_one]

/-- Faithfulness: evaluating on the point indicator at `1` recovers the coefficients. -/
theorem cellular_indicator [DecidableEq G] (d : MonoidAlgebra K G) (g : G) :
    cellular d (fun h => if h = 1 then (1 : K) else 0) g = d.coeff g⁻¹ := by
  induction d using MonoidAlgebra.induction_linear with
  | zero => rw [cellular_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  | add d₁ d₂ h₁ h₂ =>
    rw [cellular_add, h₁, h₂, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  | single u c =>
    rw [cellular_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hu : u = g⁻¹
    · subst hu
      simp
    · have : g * u ≠ 1 := by
        intro h
        exact hu (eq_inv_of_mul_eq_one_right h)
      simp [this, hu]

theorem cellular_injective_algebra {d e : MonoidAlgebra K G}
    (h : ∀ x g, cellular d x g = cellular e x g) : d = e := by
  classical
  apply MonoidAlgebra.ext
  ext g
  have := h (fun h => if h = 1 then (1 : K) else 0) g⁻¹
  rwa [cellular_indicator, cellular_indicator, inv_inv] at this

/-- The CA clause of OddKaplansky's `MainClaim` is a consequence of the algebraic clause. -/
theorem ca_of_not_directlyFinite (a b : MonoidAlgebra K G) (hab : a * b = 1) (hba : b * a ≠ 1) :
    Function.Injective (cellular b) ∧ ¬ Function.Surjective (cellular b) := by
  have hcomp : ∀ x, cellular a (cellular b x) = x := by
    intro x
    funext g
    rw [← cellular_mul, hab, cellular_one]
  refine ⟨fun x y hxy => by rw [← hcomp x, ← hcomp y, hxy], fun hsurj => hba ?_⟩
  apply cellular_injective_algebra
  intro y g
  obtain ⟨z, rfl⟩ := hsurj y
  rw [cellular_mul, hcomp z, cellular_one]

end Cellular

/-- OddKaplansky's `MainClaim` is equivalent to the bare algebraic counterexample: the prime,
oddness and cellular-automaton conjuncts carry no additional content. -/
theorem mainClaim_iff_bare : MainClaim ↔
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K sourcePrime),
      Fintype.card K = sourcePrime^4 ∧
      ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
        (∃ g : G, g ≠ 1 ∧ IsOfFinOrder g) ∧
        ∃ a b : MonoidAlgebra K G, a * b = 1 ∧ b * a ≠ 1 := by
  constructor
  · rintro ⟨-, -, K, hK, hKf, hKc, hcard, G, hG, hfg, htor, a, b, hab, hba, -, -⟩
    exact ⟨K, hK, hKf, hKc, hcard, G, hG, hfg, htor, a, b, hab, hba⟩
  · rintro ⟨K, hK, hKf, hKc, hcard, G, hG, hfg, htor, a, b, hab, hba⟩
    obtain ⟨hp, hodd⟩ := sourcePrime_prime_odd
    exact ⟨hp, hodd, K, hK, hKf, hKc, hcard, G, hG, hfg, htor, a, b, hab, hba,
      ca_of_not_directlyFinite a b hab hba⟩

end R6KapProbe1

#print axioms R6KapProbe1.kfp_implies_kdf
#print axioms R6KapProbe1.torsion_clause_genuine
#print axioms R6KapProbe1.directlyFinite_of_finite
#print axioms R6KapProbe1.sourcePrime_prime_odd
#print axioms R6KapProbe1.cellular_mul
#print axioms R6KapProbe1.ca_of_not_directlyFinite
#print axioms R6KapProbe1.mainClaim_iff_bare
