import OAI.NumberTheory.ABC.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global

/-! Review check: formal Theorem A.1 (adelic comparison) and its use in abc. -/

open OAI.NumberTheory.ExtendedRiemannHypothesis

-- Formal statement over an algebraic extension of Q (ERH `r:input`, finite form)
#check @ColdPrice.exists_pf
#print axioms ColdPrice.exists_pf

-- The per-field statement actually used by abc
#check @OAI.NumberTheory.ABC.HeightPrice.exists_price
#print axioms OAI.NumberTheory.ABC.HeightPrice.exists_price
#print OAI.NumberTheory.ABC.HeightPrice.HasPrice
#print ColdPrice.ProductFormulaAt
#print ColdPrice.Sample
#print ColdPrice
#print Price.arch
#check @Envelope.thermalize
#check @Price.Height.exists_of_heightObstruction
#check @Price.Height.heightObstruction

open Lean Elab Command in
/-- Does the transitive constant closure of `start` contain `target`? -/
def reachesConst (env : Environment) (start target : Name) : Bool := Id.run do
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[start]
  while 0 < stack.size do
    let n := stack.back!
    stack := stack.pop
    if n == target then return true
    if visited.contains n then continue
    visited := visited.insert n
    match env.find? n with
    | some ci =>
      for m in ci.getUsedConstantsAsSet.toList do
        if !visited.contains m then stack := stack.push m
    | none => pure ()
  return false

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let start := `OAI.NumberTheory.ABC.abc
  let targets : List Name := [
    `OAI.NumberTheory.ABC.HeightPrice.exists_price,
    `OAI.NumberTheory.ABC.Cost.recovery_of_productFormulaAt,
    `OAI.NumberTheory.ABC.HeightPrice.menu,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.thermalize,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_of_heightObstruction,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.archOnly_height,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt.from_subfield,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.LocalProductFormula.global,
    `OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep,
    `OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep,
    `OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock,
    `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep,
    `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep,
    `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction.of_estimates]
  for t in targets do
    logInfo m!"{t}: exists={(env.find? t).isSome}, abc reaches it={reachesConst env start t}"
