/-
Written by the checking session (not part of the repository under test).
`#g9_deps thm`: lists the modules outside Mathlib and its dependencies (Init, Lean, Std, Batteries,
Aesop, Qq, ProofWidgets, Plausible, ImportGraph, LeanSearchClient) from which any constant in the
full transitive closure (types and values) of `thm` comes. Used by DepsCheckAbc / DepsCheckSchanuel.
-/
import Lean

open Lean Elab Command

namespace G9DepsCheck

def baseRoots : List Name :=
  [`Mathlib, `Init, `Lean, `Std, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
    `ImportGraph, `LeanSearchClient]

/-- All constants reachable from `root` through types and values. -/
def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : List Name := [root]
  for _ in [0:10000000] do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for c in ci.getUsedConstantsAsSet do
          unless seen.contains c do stack := c :: stack
  return seen

/-- Modules (outside the base) that the closure of `root` draws constants from, with counts. -/
def foreignModules (env : Environment) (root : Name) : Nat × List (Name × Nat) := Id.run do
  let cl := closure env root
  let mut counts : Std.HashMap Name Nat := {}
  for c in cl do
    let mod := match env.getModuleIdxFor? c with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `«this file»
    unless baseRoots.contains mod.getRoot do
      counts := counts.insert mod (counts.getD mod 0 + 1)
  return (cl.size, counts.toList.mergeSort (fun a b => a.1.toString ≤ b.1.toString))

elab "#g9_deps " id:ident : command => do
  let env ← getEnv
  let n := id.getId
  unless env.contains n do throwError "unknown constant {n}"
  let (size, mods) := foreignModules env n
  let roots := (mods.map (·.1.getRoot)).eraseDups
  let summary := if roots.length ≤ 3 then mods.map (fun (m, k) => s!"{m} ({k})") else
    roots.map (fun r => s!"{r}.* ({(mods.filter (·.1.getRoot == r)).foldl (· + ·.2) 0})")
  logInfo m!"{n}: {size} constants; non-Mathlib sources: {summary}"

end G9DepsCheck
