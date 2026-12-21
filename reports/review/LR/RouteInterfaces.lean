import OAI.NumberTheory.ABC.Main
import OAI.NumberTheory.ABC.Cost.Main
import OAI.NumberTheory.ABC.HeightPrice.Close
import OAI.NumberTheory.ABC.Assembly.Reduction
import OAI.NumberTheory.ABC.Rational.Reduction
import OAI.NumberTheory.ABC.Cost.Copy

open OAI.NumberTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis

-- The four reduction levels, composed by hand.
example : ABC.FiniteObstruction := ABC.Assembly.reduction ABC.Cost.no_transport
example : ABC.Cost.NoTransport :=
  ABC.Cost.noTransport_of ABC.Cost.prices ABC.Cost.boundSpec ABC.Cost.price_jump

-- The whole price input enters through one interface: a cold price with
-- an archimedean-only obstruction and the per-test product formula.
example
    (hp : ∀ (K : Type) [Field K] [NumberField K],
      ∃ H : ColdPrice K, Price.Height.ArchOnly H ∧ H.ProductFormulaAt (RingHom.id K)) :
    ABC.Conjecture := by
  refine ABC.Rational.reduction (ABC.Assembly.reduction
    (ABC.Cost.noTransport_of ?_ ABC.Cost.boundSpec ABC.Cost.price_jump))
  intro K _ _
  obtain ⟨H, ha, pf⟩ := hp K
  exact ⟨H, ABC.HeightPrice.menu ha, ABC.Cost.recovery_of_productFormulaAt H pf⟩

-- Even weaker interface: Menu and Recovery are all that §§10-12 consume.
example
    (hp : ∀ (K : Type) [Field K] [NumberField K],
      ∃ H : ColdPrice K, ABC.HeightPrice.Menu H ∧ ABC.Cost.Recovery H) :
    ABC.Conjecture :=
  ABC.Rational.reduction (ABC.Assembly.reduction
    (ABC.Cost.noTransport_of hp ABC.Cost.boundSpec ABC.Cost.price_jump))

#check @ABC.Cost.copy_filter_bound
#print Price.Height.ArchOnly
#print ABC.Cost.Recovery
#print axioms ABC.abc
#print axioms ABC.Rational.reduction
#print axioms ABC.Assembly.reduction
#print axioms ABC.Cost.no_transport
#print axioms ABC.HeightPrice.menu
#print axioms ABC.Cost.recovery_of_productFormulaAt
#print axioms ABC.Cost.copy_filter_bound
