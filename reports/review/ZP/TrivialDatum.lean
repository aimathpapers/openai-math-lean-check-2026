import ComparatorChallenges.EffectiveZilberPink

/-! ZP partial satisfiability: the `Datum` structure of
`ComparatorChallenges/EffectiveZilberPink.lean` is inhabited, by the (degenerate)
Shimura datum of the trivial group acting on a point (`n = Fin 0`).
This shows the datum axioms are jointly consistent; it does NOT give a `System`
(which needs algebraic models for every datum and level).
No `sorry`, no `axiom`, no `native_decide`; no challenge theorem is used. -/

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.Effective
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink.Pink (QGrp Hodge SDel iDel)
open Matrix

namespace ZPReview

noncomputable section

instance glFin0Subsingleton : Subsingleton (GL (Fin 0) ℂ) :=
  ⟨fun _ _ => Units.ext (Subsingleton.elim _ _)⟩

/-- The trivial linear algebraic group over `ℚ`. -/
def trivQ : QGrp where
  n := Fin 0
  sub := ⊤
  closed := by
    show @IsClosed _ (zariski _) _
    rw [Subgroup.coe_top]
    exact @isClosed_univ _ (zariski _)
  rational := fun _ _ _ _ => Subgroup.mem_top _

instance glTrivSub : Subsingleton (GL trivQ.n ℂ) := glFin0Subsingleton

instance trivQSub : Subsingleton (trivQ.sub) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

instance trivMatSub : Subsingleton trivQ.Mat :=
  ⟨fun _ _ => Matrix.ext fun i => Fin.elim0 (show Fin 0 from i)⟩

/-- On a one-point type every function is a constant, so all subalgebras agree. -/
theorem subalg_eq_bot {T : Type} [Subsingleton T] (x₀ : T) (A : Subalgebra ℂ (T → ℂ)) :
    A = ⊥ := by
  refine le_antisymm (fun f _ => ?_) bot_le
  have : f = algebraMap ℂ (T → ℂ) (f x₀) := funext fun x => by
    rw [Subsingleton.elim x x₀]; rfl
  rw [this]
  exact Subalgebra.algebraMap_mem _ _

theorem regular_of_trivial_target {X : Type} [Preaffine X] (f : X → trivQ) :
    Regular f := by
  intro g _
  have : g ∘ f = algebraMap ℂ (X → ℂ) (g 1) := funext fun x => by
    simp only [Function.comp_apply]
    rw [Subsingleton.elim (f x) 1]; rfl
  rw [this]
  exact Subalgebra.algebraMap_mem _ _

theorem conn_trivQ : ZConnected (trivQ.sub : Set (GL trivQ.n ℂ)) :=
  ⟨⟨1, Subgroup.one_mem _⟩,
    @Set.Subsingleton.isPreconnected _ (zariski _) _ (Set.subsingleton_of_subsingleton)⟩

theorem torus_trivQ : Torus trivQ.sub := by
  refine ⟨trivQ.closed, conn_trivQ, ?_⟩
  rw [subalg_eq_bot (1 : trivQ.sub) (Algebra.adjoin ℂ _),
    subalg_eq_bot (1 : trivQ.sub) (coords _)]

/-- The identity homomorphism of the trivial group. -/
def idHom : trivQ.Hom trivQ := ⟨MonoidHom.id _, regular_of_trivial_target _,
  fun _ _ => Subsingleton.elim _ _⟩

theorem mixedTorus_trivQ : GroupsOverQ.MixedTorus trivQ := by
  refine ⟨torus_trivQ, trivQ, trivQ, idHom, idHom, ⟨torus_trivQ, ?_⟩, torus_trivQ, ?_,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
    fun g => ⟨1, 1, Subsingleton.elim _ _⟩, Set.toFinite _⟩
  · intro χ _ σ g
    rw [Subsingleton.elim (trivQ.gal σ g) 1, Subsingleton.elim g 1, map_one]
    exact (map_one (Units.map σ.toRingHom.toMonoidHom)).symm
  · exact (Set.subsingleton_of_subsingleton).isCompact

/-- `Through` holds for the trivial group with the trivial torus. -/
theorem through_trivQ (N K : Subgroup (GL trivQ.n ℂ)) : GroupsOverQ.Through trivQ N K := by
  intro R Z H B q j ι p _ _ _ hι _ _ _
  refine ⟨trivQ, ⟨1, regular_of_trivial_target _, fun _ _ => Subsingleton.elim _ _⟩,
    ⟨1, ?_, ?_⟩, mixedTorus_trivQ, ?_⟩
  · intro g hg
    have : g ∘ Function.uncurry (fun (t : trivQ) b => (1 : trivQ →* MulAut B) t b) =
        functionPull Prod.snd g := funext fun x => by
      simp [functionPull]
      try rfl
    rw [this]
    exact (le_sup_right : _ ≤ (coords trivQ).map (functionPull Prod.fst) ⊔
      (coords B).map (functionPull Prod.snd)) (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩)
  · intro σ t b
    simp
  · intro z g _ h h' _
    have : h = h' := hι (Subsingleton.elim _ _)
    subst this
    simp

/-- The trivial Hodge cocharacter. -/
def trivHodge : Hodge trivQ := ⟨1, regular_of_trivial_target _⟩

theorem submodule_subsingleton : Subsingleton (Submodule ℂ trivQ.Mat) :=
  (Submodule.subsingleton_iff ℂ).mpr inferInstance

theorem good_triv : Good trivHodge ⊤ := by
  have hs := submodule_subsingleton
  refine ⟨fun _ => Subgroup.mem_top _, fun g z => ?_, ⟨fun n σ _ x hx => ?_, fun n p => ?_⟩,
    fun p q hpq => ?_, fun n => Subsingleton.elim _ _, fun R A q a hq ha => ?_⟩
  · rw [Subsingleton.elim (trivHodge (z, z) * g * (trivHodge (z, z))⁻¹ * g⁻¹) 1]
    exact Subgroup.one_mem _
  · rw [Subsingleton.elim (twist σ x) x]; exact hx
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · exact absurd (Subsingleton.elim _ _) hpq
  · have hA : Subsingleton A := ⟨fun x y => by
      obtain ⟨x', rfl⟩ := ha.1 x
      obtain ⟨x'', rfl⟩ := hq.1 x'
      obtain ⟨y', rfl⟩ := ha.1 y
      obtain ⟨y'', rfl⟩ := hq.1 y'
      rw [Subsingleton.elim x'' y'']⟩
    refine ⟨⟨?_, (Set.subsingleton_of_subsingleton).isCompact⟩, ?_⟩
    · rw [Subsingleton.elim (_ * _) 1]; exact Subgroup.one_mem _
    · intro H q' ι hqι _ _
      exact ⟨fun x y => by rw [← hqι x, ← hqι y, Subsingleton.elim (ι x) (ι y)]⟩

/-- A Pink mixed Shimura datum in the statement's encoding (degenerate: a point). -/
def trivDatum : Datum where
  P := trivQ
  conn := conn_trivQ
  U := ⊤
  closedU := trivQ.closed
  ratU := trivQ.rational
  normalU := fun g _ => (Subsingleton.elim g 1) ▸ Subgroup.one_mem _
  leU := fun g _ => (Subsingleton.elim g 1) ▸ Subgroup.one_mem _
  X := Unit
  transitive := fun _ _ => ⟨1, Subsingleton.elim _ _⟩
  h := fun _ => trivHodge
  equivariant := fun _ _ _ => Subsingleton.elim _ _
  finite := fun _ => Set.toFinite _
  good := ⟨(), good_triv⟩
  throughU := through_trivQ _ _
  throughV := through_trivQ _ _
  quotient := fun x =>
    { isCoinducing := Topology.isCoinducing_iff.mpr fun s => by
        refine iff_of_true ?_ (isOpen_discrete s)
        rcases Set.eq_empty_or_nonempty s with hs | ⟨y, hy⟩
        · simp [hs]
        · have : s = Set.univ := Set.eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy
          simp [this]
      surjective := fun _ => ⟨1, Subsingleton.elim _ _⟩ }

end

end ZPReview

#print axioms ZPReview.trivDatum
