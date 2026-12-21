/-
R4 review probe for ComparatorChallenges/SmoothPoincare.lean.
Imports only Mathlib. The challenge definition is copied verbatim (namespace changed).
-/
import Mathlib

universe u

namespace R4Probe.SmoothPoincare

open scoped Manifold ContDiff ContinuousMap

local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

local macro:max "𝕊" noWs n:superscript(term) : term =>
  `(Metric.sphere (0 : EuclideanSpace ℝ (Fin ($(⟨n.raw[0]⟩) + 1))) 1)

/-- Copied verbatim from the challenge. -/
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)

#check @SmoothConjectureFor
#print SmoothConjectureFor

/-! ## 1. What the definition elaborates to (structural, not just defeq) -/

open Lean in
/-- First pair of differing subterms (alpha-equivalence, ignoring mdata). -/
partial def firstDiff (a b : Expr) : Option (Expr × Expr) :=
  if a == b then none else
  match a, b with
  | .mdata _ e1, _ => firstDiff e1 b
  | _, .mdata _ e2 => firstDiff a e2
  | .app f1 x1, .app f2 x2 =>
    match firstDiff f1 f2 with
    | some d => some d
    | none => firstDiff x1 x2
  | .lam _ t1 b1 _, .lam _ t2 b2 _ =>
    match firstDiff t1 t2 with
    | some d => some d
    | none => firstDiff b1 b2
  | .forallE _ t1 b1 _, .forallE _ t2 b2 _ =>
    match firstDiff t1 t2 with
    | some d => some d
    | none => firstDiff b1 b2
  | _, _ => some (a, b)

/-- The intended statement written with no notation at all: model `modelWithCornersSelf ℝ ℝⁿ`,
smoothness `((⊤ : ℕ∞) : WithTop ℕ∞)` (C^∞; not `ω = ⊤`, not `0`), the unit sphere in
`EuclideanSpace ℝ (Fin (n + 1))`, `ContinuousMap.HomotopyEquiv`, `Diffeomorph … ((⊤ : ℕ∞) : …)`. -/
def explicitBody : ℕ → Prop := fun (n : ℕ) =>
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ((⊤ : ℕ∞) : WithTop ℕ∞) M],
    ContinuousMap.HomotopyEquiv M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
    Nonempty (Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ((⊤ : ℕ∞) : WithTop ℕ∞))

open Lean Meta Elab Term Command in
/-- Throws unless the values of the two constants are alpha-equivalent after level
normalisation; on failure prints the first differing subterms and whether they are defeq. -/
elab "#values_struct_eq " a:ident b:ident : command => liftTermElabM do
  let norm (e : Expr) : Expr := e.replaceLevel fun l => some l.normalize
  let ca ← getConstInfo (← realizeGlobalConstNoOverload a)
  let cb ← getConstInfo (← realizeGlobalConstNoOverload b)
  let ea := norm ca.value!
  let eb := norm (cb.value!.instantiateLevelParams cb.levelParams
    (ca.levelParams.map Level.param))
  if ea == eb then logInfo m!"structurally equal (alpha-equivalent, levels normalised)"
  else
    let dd ← isDefEq ea eb
    match firstDiff ea eb with
    | some (x, y) =>
      throwError m!"defeq = {dd}; first structural difference:\n{x}\n---\n{y}\n(raw)\n{repr x}\n---\n{repr y}"
    | none => throwError m!"defeq = {dd}; difference only in mdata"

#values_struct_eq SmoothConjectureFor explicitBody

example : @SmoothConjectureFor.{u} = @explicitBody.{u} := rfl

/-! Negative controls: the structural check does distinguish plausible mis-encodings. -/

open Lean Meta Elab Term Command in
elab "#values_struct_ne " a:ident b:ident : command => liftTermElabM do
  let norm (e : Expr) : Expr := e.replaceLevel fun l => some l.normalize
  let ca ← getConstInfo (← realizeGlobalConstNoOverload a)
  let cb ← getConstInfo (← realizeGlobalConstNoOverload b)
  let ea := norm ca.value!
  let eb := norm (cb.value!.instantiateLevelParams cb.levelParams
    (ca.levelParams.map Level.param))
  if ea == eb then throwError m!"unexpectedly structurally equal"
  else match firstDiff ea eb with
    | some (x, y) => logInfo m!"differs as expected; first difference:\n{x}\n---\n{y}"
    | none => logInfo m!"differs only in mdata"

/-- Control: analytic (`ω`) manifold hypothesis. -/
def ctrlOmegaHyp (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ω M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)
/-- Control: only `C^0` diffeomorphism (= homeomorphism) in the conclusion. -/
def ctrlZeroDiffeo (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ^0⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)
/-- Control: no Hausdorff hypothesis. -/
def ctrlNoT2 (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)

#values_struct_ne SmoothConjectureFor ctrlOmegaHyp
#values_struct_ne SmoothConjectureFor ctrlZeroDiffeo
#values_struct_ne SmoothConjectureFor ctrlNoT2

-- `∞` (ContDiff scope) is the coercion of `⊤ : ℕ∞`; it differs from `ω` and from `0`.
example : (∞ : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
example : (∞ : WithTop ℕ∞) ≠ ω := WithTop.coe_ne_top
example : (∞ : WithTop ℕ∞) ≠ 0 := by decide
example : (∞ : WithTop ℕ∞) < ω := WithTop.coe_lt_top _

/-! ## 2. Instances on `𝕊⁴` -/

#synth ChartedSpace (ℝ^4) 𝕊⁴
#synth IsManifold (𝓡 4) ∞ 𝕊⁴
#synth IsManifold (𝓡 4) ω 𝕊⁴
#synth T2Space 𝕊⁴
#synth CompactSpace 𝕊⁴

-- The charted-space instance found for `𝕊⁴` is Mathlib's stereographic atlas.
theorem fact5 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

example : (inferInstance : ChartedSpace (ℝ^4) 𝕊⁴) =
    haveI := fact5; EuclideanSpace.instChartedSpaceSphere (E := EuclideanSpace ℝ (Fin (4 + 1))) (n := 4) := rfl

-- The preferred chart at `v` is stereographic projection from the antipode `-v`.
example (v : 𝕊⁴) : chartAt (ℝ^4) v =
    haveI := fact5; stereographic' (E := EuclideanSpace ℝ (Fin (4 + 1))) 4 (-v) := rfl

-- The atlas is exactly the stereographic projections from all points.
example : atlas (ℝ^4) 𝕊⁴ =
    {f | ∃ v : 𝕊⁴, f = haveI := fact5; stereographic' (E := EuclideanSpace ℝ (Fin (4 + 1))) 4 v} := rfl

-- The C^∞ instance on `𝕊⁴` is the analytic one weakened (ω ≥ ∞).
example : (inferInstance : IsManifold (𝓡 4) ∞ 𝕊⁴) =
    IsManifold.of_le (n := ω) le_top := rfl

-- The conclusion type is inhabited for `𝕊⁴` itself (identity diffeomorphism).
example : Nonempty (𝕊⁴ ≃ₘ⟮𝓡 4, 𝓡 4⟯ 𝕊⁴) := ⟨Diffeomorph.refl (𝓡 4) 𝕊⁴ ∞⟩

-- `𝕊⁴` with its standard instances satisfies every hypothesis of the conjecture
-- (so all binders are instantiable by the standard sphere).
example (h : SmoothConjectureFor.{0} 4) : Nonempty (𝕊⁴ ≃ₘ⟮𝓡 4, 𝓡 4⟯ 𝕊⁴) :=
  h 𝕊⁴ (ContinuousMap.HomotopyEquiv.refl _)

/-! ## 3. Hypotheses on `M`: homotopy equivalence to `𝕊⁴` forces nonempty + path-connected -/

theorem pathConnectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace Y] (e : X ≃ₕ Y) : PathConnectedSpace X := by
  obtain ⟨y⟩ := (PathConnectedSpace.nonempty : Nonempty Y)
  obtain ⟨H⟩ := e.left_inv
  refine ⟨⟨e.invFun y⟩, fun x x' => ?_⟩
  have h1 : Joined (e.invFun (e.toFun x)) x := ⟨H.evalAt x⟩
  have h2 : Joined (e.invFun (e.toFun x')) x' := ⟨H.evalAt x'⟩
  have h3 : Joined (e.invFun (e.toFun x)) (e.invFun (e.toFun x')) :=
    (PathConnectedSpace.joined (e.toFun x) (e.toFun x')).map e.invFun.continuous
  exact h1.symm.trans (h3.trans h2)

instance pathConnectedSpace_sphere4 : PathConnectedSpace 𝕊⁴ := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hr 0 zero_le_one)

/-- Any `M` admissible in the conjecture with `M ≃ₕ 𝕊⁴` is nonempty and path-connected,
hence connected: the empty type and disconnected spaces are excluded. -/
example (M : Type u) [TopologicalSpace M] (e : M ≃ₕ 𝕊⁴) :
    Nonempty M ∧ PathConnectedSpace M ∧ ConnectedSpace M := by
  have := pathConnectedSpace_of_homotopyEquiv e
  exact ⟨PathConnectedSpace.nonempty, this, inferInstance⟩

/-! ## 4. Relation to Mathlib's `ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere` -/

#check @ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere
#print ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere

/-- The challenge's conjecture is exactly Mathlib's statement restricted to Hausdorff `M`
in universe `u` (same atlas/smoothness/sphere/diffeo notation, up to binder style). -/
theorem conj_iff_mathlib (n : ℕ) :
    SmoothConjectureFor.{u} n ↔
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M],
        ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M n :=
  ⟨fun h M _ _ c m e => @h M _ _ c m e, fun h M _ _ c m e => h M c m e⟩

/-- Hence Mathlib's (non-Hausdorff) version implies the challenge's: the challenge's conjecture
is weaker, and its negation (the challenge theorem) is stronger than `¬` Mathlib's version. -/
example (n : ℕ)
    (h : ∀ (M : Type u) [TopologicalSpace M],
      ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M n) :
    SmoothConjectureFor.{u} n :=
  (conj_iff_mathlib n).2 fun M _ _ => h M

end R4Probe.SmoothPoincare
