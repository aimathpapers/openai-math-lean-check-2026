import ComparatorChallenges.CannonGeometricAction

/-! Statement-fidelity probes for `OAI.CannonRelease.cannon`. No `sorry`. -/

namespace R3Probe.CannonGeometricAction

open OAI.CannonRelease

/-- (P1) Based rays are injective (they are geodesic, so distinct times give distinct vertices). -/
theorem ray_injective {G : Type} [Group G] (D : CayleyData G) (r : BasedRay D) :
    Function.Injective r.val := by
  intro i j hij
  have h := r.2.2 i j
  rw [hij, SimpleGraph.dist_self] at h
  exact Nat.eq_of_dist_eq_zero h.symm

/-- A point of `S²`. -/
noncomputable def northPole : SphereTwo :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- (P2) For a finite group there are no based rays, so the challenge's `Boundary` is empty and
cannot be homeomorphic to `S²`: the boundary hypothesis excludes finite groups (for which the
conclusion — a cocompact action on `ℍ³` — would be false). -/
theorem finite_boundary_not_sphere {G : Type} [Group G] [TopologicalSpace G] [Finite G]
    (D : CayleyData G) : ¬ Nonempty (Boundary D ≃ₜ SphereTwo) := by
  rintro ⟨e⟩
  obtain ⟨r, -⟩ := Quotient.exists_rep (s := raySetoid D) (e.symm northPole)
  exact not_injective_infinite_finite r.val (ray_injective D r)

/-- (P3) The hyperbolic distance vanishes on the diagonal. -/
example (x : HyperbolicThree) : hyperbolicDist x x = 0 := by
  simp [hyperbolicDist, Real.arcosh_zero]

/-- (P4) On the vertical geodesic, `d((0,0,1),(0,0,e^t)) = t` for `t ≥ 0`: the formula is the
upper-half-space metric (curvature −1). -/
example (t : ℝ) (ht : 0 ≤ t) :
    hyperbolicDist ⟨![0, 0, 1], by simp⟩ ⟨![0, 0, Real.exp t], by simp [Real.exp_pos]⟩ = t := by
  unfold hyperbolicDist
  have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have key : 1 + (∑ i : Fin 3, ((![0, 0, 1] : Fin 3 → ℝ) i - (![0, 0, Real.exp t] : Fin 3 → ℝ) i) ^ 2)
      / (2 * (![0, 0, 1] : Fin 3 → ℝ) 2 * (![0, 0, Real.exp t] : Fin 3 → ℝ) 2) = Real.cosh t := by
    simp [Fin.sum_univ_three, Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  simp only at key ⊢
  rw [key, Real.arcosh_cosh ht]

/-- (P5) The trivial action of an infinite group is not proper: `ProperAction` is a genuine
restriction (it forces finite point stabilisers, in particular finite kernel). -/
theorem trivial_not_proper (G : Type) [Group G] [Infinite G] :
    ¬ ProperAction (1 : G →* H3Isom) := by
  intro h
  let x0 : HyperbolicThree := ⟨![0, 0, 1], by simp⟩
  have hfin := h {x0} isCompact_singleton
  have hset : {g : G | ∃ x ∈ ({x0} : Set HyperbolicThree),
      ((1 : G →* H3Isom) g).val x ∈ ({x0} : Set HyperbolicThree)} = Set.univ := by
    ext g
    simp
  rw [hset] at hfin
  exact Set.infinite_univ hfin

/-- (P6) The trivial action is never cocompact: `ℍ³` is not compact, so `CocompactAction` is a
genuine restriction. -/
theorem trivial_not_cocompact (G : Type) [Group G] : ¬ CocompactAction (1 : G →* H3Isom) := by
  rintro ⟨K, hK, hcov⟩
  have hcont : Continuous (fun x : HyperbolicThree => x.val 2) :=
    (continuous_apply 2).comp continuous_subtype_val
  obtain ⟨M, hM⟩ := (hK.image hcont).bddAbove
  have hpos : (0 : ℝ) < max M 0 + 1 := by positivity
  let x : HyperbolicThree := ⟨![0, 0, max M 0 + 1], by simpa using hpos⟩
  obtain ⟨g, y, hy, hyx⟩ := hcov x
  have hyx' : y = x := by simpa using hyx
  subst hyx'
  have h1 := hM ⟨_, hy, rfl⟩
  have h2 : (max M 0 + 1 : ℝ) ≤ M := by simpa [x] using h1
  linarith [le_max_left M 0]

/-- (P7) For a finite group every action is proper. -/
example (G : Type) [Group G] [Finite G] (ρ : G →* H3Isom) : ProperAction ρ :=
  fun _ _ => Set.toFinite _

end R3Probe.CannonGeometricAction
