import ComparatorChallenges.Rokhlin

/-! Statement-fidelity probes for `OAI.Rokhlin.mixing_all_finite_orders`. No `sorry`. -/

namespace R3Probe.Rokhlin

open OAI.Rokhlin MeasureTheory Filter
open scoped Topology

/-- (P1) The filter used in `MixingOfOrder` is not `⊥` (else the conclusion would be vacuous). -/
example (k : ℕ) : (atTop : Filter (Fin (k - 1) → ℕ+)).NeBot := inferInstance

/-- (P2) The filter used in `IsMixing` is not `⊥` (else the hypothesis would be vacuous). -/
instance natAbs_neBot : (comap Int.natAbs (atTop : Filter ℕ)).NeBot :=
  NeBot.comap_of_surj atTop_neBot Int.natAbs_surjective

/-- (P3) Under `atTop` on `Fin (k-1) → ℕ+`, every individual gap tends to infinity ... -/
example (k : ℕ) (i : Fin (k - 1)) :
    Tendsto (fun g : Fin (k - 1) → ℕ+ => g i) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨fun _ => b, fun _ ha => ha i⟩

/-- (P3') ... and conversely, requiring *all* gaps to be large is enough to be eventually in any
`atTop`-set: `atTop` on the product is the "all gaps → ∞" filter (not something finer). -/
example (k : ℕ) (s : Set (Fin (k - 1) → ℕ+)) (hs : s ∈ (atTop : Filter (Fin (k - 1) → ℕ+))) :
    ∃ N : Fin (k - 1) → ℕ+, ∀ g, (∀ i, N i ≤ g i) → g ∈ s := by
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 hs
  exact ⟨N, fun g hg => hN g hg⟩

/-- (P4) For `k = 3`, the times are `0, g₀, g₀ + g₁`: the three sets are
`A₀ ∩ T^{-g₀} A₁ ∩ T^{-(g₀+g₁)} A₂`, the standard 3-fold mixing correlation. -/
example (g : Fin (3 - 1) → ℕ+) :
    layoutTime g (0 : Fin 3) = 0 ∧ layoutTime g (1 : Fin 3) = g 0 ∧
      layoutTime g (2 : Fin 3) = g 0 + g 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [layoutTime, Fin.sum_univ_two]

/-- `timeMap` of the identity is the identity. -/
theorem timeMap_refl {Ω : Type*} [MeasurableSpace Ω] (n : ℤ) :
    timeMap (MeasurableEquiv.refl Ω) n = id := by
  unfold timeMap
  have : ((MeasurableEquiv.refl Ω).toEquiv : Equiv.Perm Ω) = 1 := rfl
  rw [this, one_zpow]
  rfl

/-- (P5) `IsMixing` is a genuine restriction: the identity on the two-point space with the
uniform probability measure is not mixing. -/
theorem not_mixing_id_bool :
    ¬ IsMixing (PMF.uniformOfFintype Bool).toMeasure (MeasurableEquiv.refl Bool) := by
  intro h
  have hA : (PMF.uniformOfFintype Bool).toMeasure {true} = 2⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply]
    simp
  have ht := h {true} {true} (measurableSet_singleton _) (measurableSet_singleton _)
  simp only [timeMap_refl, Set.preimage_id, Set.inter_self] at ht
  have heq := tendsto_nhds_unique tendsto_const_nhds ht
  rw [hA] at heq
  have h2 : (2 : ENNReal)⁻¹ * 1 = 2⁻¹ * 2⁻¹ := by simpa using heq
  rw [ENNReal.mul_right_inj (by simp) (by simp)] at h2
  have : (2 : ENNReal) = 1 := by
    have := congrArg (·⁻¹) h2
    simpa using this.symm
  norm_num at this

/-- (P7) Consistency of the order-`k` definition with the hypothesis: `IsMixing` implies
`MixingOfOrder μ T 2` (times `0, g₀`), i.e. `MixingOfOrder` at `k = 2` is ordinary mixing, and the
theorem's restriction to `k ≥ 3` is exactly the non-trivial part (Rokhlin's question). -/
theorem order_two_of_mixing {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω ≃ᵐ Ω)
    (h : IsMixing μ T) : MixingOfOrder μ T 2 := by
  intro A hA
  have hg : Tendsto (fun g : Fin (2 - 1) → ℕ+ => (((g 0 : ℕ+) : ℕ) : ℤ)) atTop
      (comap Int.natAbs atTop) := by
    rw [tendsto_comap_iff]
    refine tendsto_atTop_atTop.2 fun b => ⟨fun _ => ⟨b + 1, Nat.succ_pos b⟩, fun a ha => ?_⟩
    have h0 : b + 1 ≤ ((a 0 : ℕ+) : ℕ) := (PNat.coe_le_coe _ _).mpr (ha 0)
    show b ≤ (((a 0 : ℕ+) : ℕ) : ℤ).natAbs
    rw [Int.natAbs_natCast]
    omega
  have key := (h (A 0) (A 1) (hA 0) (hA 1)).comp hg
  have hT0 : timeMap T 0 = id := by
    unfold timeMap
    rw [zpow_zero]
    rfl
  have hfun : (fun g : Fin (2 - 1) → ℕ+ =>
      μ (⋂ i : Fin 2, timeMap T (layoutTime g i : ℤ) ⁻¹' A i)) =
      (fun n : ℤ => μ (A 0 ∩ timeMap T n ⁻¹' A 1)) ∘
        (fun g : Fin (2 - 1) → ℕ+ => (((g 0 : ℕ+) : ℕ) : ℤ)) := by
    funext g
    simp only [Function.comp]
    congr 1
    ext x
    simp [Fin.forall_fin_two, layoutTime, hT0]
  have hprod : (∏ i : Fin 2, μ (A i)) = μ (A 0) * μ (A 1) := Fin.prod_univ_two _
  rw [hfun, hprod]
  exact key

/-- (P6) The hypotheses of the theorem are satisfiable (trivial system on `Unit`). -/
example : MeasurePreserving (MeasurableEquiv.refl Unit) (Measure.dirac ()) (Measure.dirac ()) :=
  MeasurePreserving.id _

end R3Probe.Rokhlin
