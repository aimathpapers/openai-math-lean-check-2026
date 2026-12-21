import ComparatorChallenges.TorsionFreeHyperbolic

/-! Statement-fidelity probes for `OAI.Release075.main` (TorsionFreeHyperbolic).
No `sorry`. Each `example`/`theorem` is a sanity check of the challenge definitions. -/

namespace R3Probe.TorsionFreeHyperbolic

open OAI.Release075

/-- (P1) `ℤ` is torsion-free in the challenge's sense. -/
theorem torsionFree_int : TorsionFree (Multiplicative ℤ) := by
  intro g n hn h
  have h' : n • Multiplicative.toAdd g = 0 := by
    have := congrArg Multiplicative.toAdd h
    simpa [toAdd_pow] using this
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have : Multiplicative.toAdd g = 0 := by
    rw [nsmul_eq_mul] at h'
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hn'
    · exact h0
  simpa using congrArg Multiplicative.ofAdd this

/-- (P2) `ℤ/2` is not torsion-free: the definition is not all-encompassing. -/
theorem not_torsionFree_zmod2 : ¬ TorsionFree (Multiplicative (ZMod 2)) := by
  intro h
  have := h (Multiplicative.ofAdd 1) 2 (by norm_num) (by decide)
  exact absurd this (by decide)

/-- (P3) `ℤ` is residually finite (Mathlib's `Group.ResiduallyFinite`), so the negated
conjunct `¬ Group.ResiduallyFinite G` is a genuine restriction. -/
theorem residuallyFinite_int : Group.ResiduallyFinite (Multiplicative ℤ) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  set k : ℤ := Multiplicative.toAdd g with hk
  have hk0 : k ≠ 0 := by
    intro h0; apply hg; simp [hk] at h0; simpa using congrArg Multiplicative.ofAdd h0
  haveI : NeZero (k.natAbs + 1) := ⟨Nat.succ_ne_zero _⟩
  refine ⟨Multiplicative (ZMod (k.natAbs + 1)), inferInstance, inferInstance,
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (k.natAbs + 1))), ?_⟩
  intro h1
  have h2 : ((k : ℤ) : ZMod (k.natAbs + 1)) = 0 := by
    have := congrArg Multiplicative.toAdd h1
    simpa [hk] using this
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  have h3 : (k.natAbs + 1) ∣ k.natAbs := Int.natCast_dvd.mp h2
  have h4 := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) h3
  omega

/-- (P4) Every finite group is residually finite (Mathlib instance), hence any witness of the
challenge's `¬ Group.ResiduallyFinite G` is infinite: no finite/trivial witness is possible. -/
theorem witness_infinite (G : Type) [Group G] (h : ¬ Group.ResiduallyFinite G) : Infinite G := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact h inferInstance

/-- (P5) The trivial group satisfies `WordHyperbolic` (finite groups are hyperbolic), so the
definition is satisfiable; S = ∅, δ = 0. -/
theorem wordHyperbolic_unit : WordHyperbolic Unit := by
  refine ⟨∅, Set.finite_empty, ?_, 0, ?_⟩
  · exact ⟨fun u v => by cases u; cases v; exact SimpleGraph.Reachable.refl _⟩
  · intro x y z p q r _ _ _
    refine ⟨?_, ?_, ?_⟩ <;>
    · intro a _
      exact ⟨_, Or.inl (SimpleGraph.Walk.start_mem_support _),
        Nat.le_zero.mpr (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr
          (Or.inl (Subsingleton.elim _ _)))⟩

/-- Vertices reachable from a vertex of `closure S` in the Cayley graph stay in `closure S`. -/
theorem walk_mem_closure {G : Type} [Group G] (S : Set G) {u v : G}
    (p : (SimpleGraph.mulCayley S).Walk u v) (hu : u ∈ Subgroup.closure S) :
    v ∈ Subgroup.closure S := by
  induction p with
  | nil => exact hu
  | @cons a b c hadj p ih =>
    apply ih
    rw [SimpleGraph.mulCayley_adj'] at hadj
    obtain ⟨-, s, hs, h | h⟩ := hadj
    · rw [← h]
      exact Subgroup.mul_mem _ hu (Subgroup.subset_closure hs)
    · have hb : b = a * s⁻¹ := by rw [h]; group
      rw [hb]
      exact Subgroup.mul_mem _ hu (Subgroup.inv_mem _ (Subgroup.subset_closure hs))

/-- (P6) The challenge's `WordHyperbolic` includes finite generation (connectedness of the
Cayley graph of the finite set `S`), so e.g. infinitely generated groups are excluded. -/
theorem fg_of_wordHyperbolic (G : Type) [Group G] (h : WordHyperbolic G) : Group.FG G := by
  obtain ⟨S, hS, hconn, -⟩ := h
  refine Group.fg_iff.mpr ⟨S, ?_, hS⟩
  rw [eq_top_iff]
  intro g _
  obtain ⟨p⟩ := hconn.preconnected 1 g
  exact walk_mem_closure S p (Subgroup.one_mem _)

end R3Probe.TorsionFreeHyperbolic
