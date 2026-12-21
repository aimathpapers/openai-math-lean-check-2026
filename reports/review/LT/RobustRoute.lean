import OAI.NumberTheory.ABC.Main

/-! Review probe (LT): statements, axioms and abc-reachability of the tensor-geometry route
(`RobustPrice`, `Tight.overhead`). Read-only: #print / #check / #eval over the environment. -/

open OAI.NumberTheory.Transcendence.Tensor

-- Statements
#print RobustPrice
#print TP
#print ShortSupply
#print Supply
#print BlockObstruction
#print Diagonal.CrossingRule
#print Diagonal.NoCrossing
#print WireGeometry.MetricResults
#print WireGeometry.PriceGeometry
#print Flat.Profile.Tight
#check @Flat.Profile.Tight.overhead
#check @RobustPrice.assemblyStep
#check @Tropical.assemblyStepBlock
#check @Tropical.obstruction
#check @Robust.robustPrice
#check @Robust.Label.hasGrid
#check @WireGeometry.Family.cat
#check @WireGeometry.Family.plane
#check @Diagonal.NoCrossing.assemblyStep
#check @Diagonal.diagonal_impossible
-- (`Schanuel.TensorPrice.Square.far` / `.nonTree` are module-private, so not checkable here.)
#check @OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates
#check @tp_triple

-- Axioms
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction
#print axioms Flat.Profile.Tight.overhead
#print axioms RobustPrice.assemblyStep
#print axioms Tropical.assemblyStepBlock

open Lean Elab Command in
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
  let pre := `OAI.NumberTheory.Transcendence.Tensor
  let targets : List Name := [
    pre ++ `RobustPrice.assemblyStep,
    pre ++ `Tropical.assemblyStepBlock,
    pre ++ `Tropical.obstruction,
    pre ++ `Tropical.Stable.compare,
    pre ++ `Tropical.Compatible.extend,
    pre ++ `WireGeometry.MetricResults.assemblyStep,
    pre ++ `WireGeometry.PriceGeometry.assemblyStep,
    pre ++ `WireGeometry.Family.cat,
    pre ++ `WireGeometry.Family.plane,
    pre ++ `WireGeometry.extend,
    pre ++ `Diagonal.NoCrossing.assemblyStep,
    pre ++ `Diagonal.diagonal_impossible,
    pre ++ `Diagonal.CrossingImpliesPatch.assemblyStep,
    pre ++ `Diagonal.PatchImpliesCompression.assemblyStep,
    pre ++ `Diagonal.CompressionImpliesPhaseA.assemblyStep,
    pre ++ `Robust.robustPrice,
    pre ++ `Robust.Label.hasGrid,
    pre ++ `Flat.Profile.Tight.overhead,
    pre ++ `tp_triple,
    pre ++ `Flat.assemblyStepComplete,
    `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction]
  for t in targets do
    logInfo m!"{t}: inEnv={(env.find? t).isSome} reachedFromAbc={reachesConst env start t}"

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames.filter fun n =>
    (`OAI.NumberTheory.Transcendence.Tensor).isPrefixOf n ||
    (`OAI.NumberTheory.Transcendence.Shared.SpectralBooks).isPrefixOf n
  logInfo m!"count={mods.size}"
  logInfo m!"{mods.toList}"
