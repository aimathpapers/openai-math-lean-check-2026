import ComparatorChallenges.PeriodicGroup

/-! Statement-fidelity probes for `OAI.SourceBurnside.thm_main` (PeriodicGroup).
No `sorry`. -/

namespace R3Probe.PeriodicGroup

open OAI.SourceBurnside

/-- (P1) Every finite group is periodic in the challenge's sense. -/
theorem periodic_of_finite (G : Type) [Group G] [Finite G] : Periodic G :=
  fun g => ⟨orderOf g, orderOf_pos g, pow_orderOf_eq_one g⟩

/-- (P2) `ℤ` is not periodic: the definition is not all-encompassing. -/
theorem not_periodic_int : ¬ Periodic (Multiplicative ℤ) := by
  intro h
  obtain ⟨m, hm, hpow⟩ := h (Multiplicative.ofAdd 1)
  have := congrArg Multiplicative.toAdd hpow
  simp [toAdd_pow] at this
  omega

/-- (P3) Mathlib's `Group.IsFinitelyPresented` is satisfied by `ℤ` and by free groups of
finite rank (instances), and is presentation-independent (an abstract property of `G`). -/
example : Group.IsFinitelyPresented (Multiplicative ℤ) := inferInstance
example : Group.IsFinitelyPresented (FreeGroup (Fin 2)) := inferInstance

/-- (P4) A witness of `BurnsideStatement` cannot be finite (trivially, by `Infinite G`). -/
theorem burnside_witness_not_finite (G : Type) [Group G] [Finite G] : ¬ Infinite G :=
  fun h => (not_finite G)

/-- (P5) Sanity check of the encoded Steinberg relations: over a ring in which `a + a = 0`,
the `add` relations force every root generator `x_p(a)` to square to `1`
(first `x_p(0) = 1`, then `x_p(a)^2 = x_p(a + a) = x_p(0)`). -/
theorem steinberg_gen_sq (n : ℕ) (R : Type) [Ring R] (p : Root n) (a : R) (ha : a + a = 0) :
    (PresentedGroup.mk {r | SteinbergRel n R r} (letter p a)) ^ 2 = 1 := by
  set rels := {r | SteinbergRel n R r}
  have hadd : ∀ b c : R, PresentedGroup.mk rels (letter p (b + c)) =
      PresentedGroup.mk rels (letter p b) * PresentedGroup.mk rels (letter p c) := by
    intro b c
    have := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels)
      (x := letter p (b + c)) (y := letter p b * letter p c) (SteinbergRel.add p b c)
    simpa [map_mul] using this
  have h0 : PresentedGroup.mk rels (letter p (0 : R)) = 1 := by
    have := hadd 0 0
    simp only [add_zero] at this
    exact left_eq_mul.mp this
  rw [sq, ← hadd, ha, h0]

end R3Probe.PeriodicGroup
