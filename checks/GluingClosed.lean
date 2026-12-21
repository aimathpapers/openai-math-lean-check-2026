import Check.GluingStatementOnly
import OAI.Probability.CriticalZ3.HyperedgeComparison

/-!
# The joint-connection inequality, proved from OpenAI's `joint_comparison`

`G9GluingStmt.Statement` (phrased in `Check/GluingStatementOnly.lean` with Mathlib only) follows from
`OAI.HyperedgeComparison.joint_comparison`. Written by the checking session.
-/

open MeasureTheory ProbabilityTheory

namespace G9GluingStmt

theorem openAdj_eq {V E : Type} (H : E → Set V) (ω : E → Bool) :
    OpenAdj H ω = OAI.HyperedgeComparison.Adj H ω ∅ := by
  funext x y
  simp [OpenAdj, OAI.HyperedgeComparison.Adj]

theorem reaches_iff {V E : Type} (H : E → Set V) (ω : E → Bool) (x : V) (S : Set V) :
    Reaches H ω x S ↔ OAI.HyperedgeComparison.Meets H ω ∅ x S := by
  simp only [Reaches, OAI.HyperedgeComparison.Meets, OAI.HyperedgeComparison.Connected,
    openAdj_eq]

theorem statement : Statement := by
  intro V E _ _ H p o A T b hb
  have hlaw : bits p = OAI.HyperedgeComparison.law p := rfl
  have hs : ∀ (x : V) (S : Set V),
      {ω | Reaches H ω x S} = {ω | OAI.HyperedgeComparison.Meets H ω ∅ x S} :=
    fun x S => Set.ext fun ω => reaches_iff H ω x S
  have hs2 : {ω | Reaches H ω o A ∧ Reaches H ω o T} =
      {ω | OAI.HyperedgeComparison.Meets H ω ∅ o A ∧ OAI.HyperedgeComparison.Meets H ω ∅ o T} :=
    Set.ext fun ω => and_congr (reaches_iff H ω o A) (reaches_iff H ω o T)
  have h := OAI.HyperedgeComparison.joint_comparison H p o A T b (by
    intro a ha
    rw [OAI.HyperedgeComparison.eventProb_eq_real, ← hlaw, ← hs]
    exact hb a ha)
  rw [OAI.HyperedgeComparison.eventProb_eq_real, OAI.HyperedgeComparison.eventProb_eq_real,
    ← hlaw] at h
  rw [hs, hs2]
  exact h

end G9GluingStmt

/-- info: 'G9GluingStmt.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms G9GluingStmt.statement
