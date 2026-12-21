/-
G9-H05 (written by the checking session; not part of the repository under test).

A statement comparison in the spirit of the `comparator` tool, reading compiled module data only.
For each theorem name it checks that
  * the theorem exists in the solution module's import closure, as a real theorem (not an axiom),
  * its type is identical to the type of the same-named theorem in the challenge module,
  * every constant that the statement refers to (transitively, through types and through the
    bodies of definitions) is either
      - declared in the challenge module and declared identically (same kind, type and, for
        definitions, body; for inductive types the same constructors) on the solution side, or
      - an outside constant (Mathlib / Lean) that both sides take from the same module.
The challenge module must import nothing from the library under test.

usage (inside `lake env`):  lean --run tools/Compare.lean CHALLENGE_MODULE SOLUTION_MODULE THEOREM...
-/
import Lean
open Lean

unsafe def readFullTable (module : Name) : IO (Std.HashMap Name ConstantInfo × Array Import) := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let full := parts[parts.size-1].1
  let mut tbl : Std.HashMap Name ConstantInfo := {}
  for name in full.constNames, ci in full.constants do
    tbl := tbl.insert name ci
  return (tbl, parts[0].1.imports)

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Rename universe parameters positionally, so that two declarations that differ only in the
(auto-generated) NAMES of their universe parameters compare equal. -/
def normLevels (ci : ConstantInfo) (e : Expr) : Expr :=
  e.instantiateLevelParams ci.levelParams
    ((List.range ci.levelParams.length).map fun i => mkLevelParam (Name.mkNum `_g9u i))

def sameUpToLevelNames (a b : ConstantInfo) (ea eb : Expr) : Bool :=
  a.levelParams.length == b.levelParams.length && normLevels a ea == normLevels b eb

/-- Constants a declaration's statement depends on: its type, and its body unless it is a theorem. -/
def depsOf (ci : ConstantInfo) : Array Name := Id.run do
  let mut s : NameSet := {}
  for n in ci.type.getUsedConstants do s := s.insert n
  match ci with
  | .defnInfo v => for n in v.value.getUsedConstants do s := s.insert n
  | .opaqueInfo v => for n in v.value.getUsedConstants do s := s.insert n
  | .inductInfo v => for n in v.ctors do s := s.insert n
  | .ctorInfo v => s := s.insert v.induct
  | _ => pure ()
  return s.toArray

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | chalS :: solS :: thms =>
    let chal := chalS.toName
    let sol := solS.toName
    let (ctbl, cimports) ← readFullTable chal
    IO.println s!"challenge module {chal}: {ctbl.size} constants; imports: {cimports.map (·.module)}"
    let badImports := cimports.filter fun i =>
      !(i.module == `Init || i.module == `Mathlib || i.module == `Lean || i.module == `Std ||
        (`Mathlib).isPrefixOf i.module || (`Lean).isPrefixOf i.module || (`Init).isPrefixOf i.module)
    if badImports.size > 0 then
      IO.println s!"FAIL: challenge module imports outside Mathlib/Lean: {badImports.map (·.module)}"
      return 1
    -- cache of full tables of solution-side defining modules
    let tablesRef ← IO.mkRef ({} : Std.HashMap Name (Std.HashMap Name ConstantInfo))
    let fullOf (mn : Name) : IO (Std.HashMap Name ConstantInfo) := do
      match (← tablesRef.get)[mn]? with
      | some t => pure t
      | none =>
        let (t, _) ← readFullTable mn
        tablesRef.modify (·.insert mn t)
        pure t
    let rc ← Lean.withImportModules #[{module := chal}] {} fun cenv => do
      Lean.withImportModules #[{module := sol}] {} fun senv => do
        let modOf (env : Environment) (n : Name) : Option Name :=
          (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!
        let mut problems : Array String := #[]
        let mut visited : NameSet := {}
        let mut queue : Array Name := #[]
        let mut nOwn := 0
        let mut nOutside := 0
        let mut renamed : Array Name := #[]
        -- 1. the theorems themselves
        for tS in thms do
          let t := tS.toName
          match ctbl[t]? with
          | none => problems := problems.push s!"theorem {t} not declared in the challenge module"
          | some cci =>
            match modOf senv t with
            | none => problems := problems.push s!"theorem {t} not found on the solution side"
            | some smod =>
              let stbl ← fullOf smod
              match stbl[t]? with
              | none => problems := problems.push s!"theorem {t}: missing from full data of {smod}"
              | some sci =>
                let okKind := match sci with | .thmInfo _ => true | _ => false
                let okType := sameUpToLevelNames cci sci cci.type sci.type
                IO.println s!"theorem {t}\n    solution side: {kindOf sci} in {smod}; statement identical to challenge: {okType}"
                unless okKind do problems := problems.push s!"theorem {t} is a {kindOf sci} on the solution side"
                unless okType do problems := problems.push s!"theorem {t}: statement differs"
                for n in cci.type.getUsedConstants do
                  unless visited.contains n do
                    visited := visited.insert n; queue := queue.push n
        -- 2. everything the statements refer to
        let mut i := 0
        while i < queue.size do
          let n := queue[i]!
          i := i + 1
          match ctbl[n]? with
          | some cci =>
            nOwn := nOwn + 1
            match modOf senv n with
            | none => problems := problems.push s!"{n}: declared by the challenge, absent on the solution side"
            | some smod =>
              let stbl ← fullOf smod
              match stbl[n]? with
              | none => problems := problems.push s!"{n}: missing from full data of {smod}"
              | some sci =>
                if kindOf cci != kindOf sci then
                  problems := problems.push s!"{n}: kind differs ({kindOf cci} vs {kindOf sci})"
                if cci.levelParams != sci.levelParams then renamed := renamed.push n
                if !sameUpToLevelNames cci sci cci.type sci.type then
                  problems := problems.push s!"{n}: type differs"
                match cci, sci with
                | .defnInfo a, .defnInfo b =>
                  if !sameUpToLevelNames cci sci a.value b.value then problems := problems.push s!"{n}: definition body differs"
                | .opaqueInfo a, .opaqueInfo b =>
                  if !sameUpToLevelNames cci sci a.value b.value then problems := problems.push s!"{n}: opaque body differs"
                | .inductInfo a, .inductInfo b =>
                  if a.ctors != b.ctors || a.numParams != b.numParams || a.numIndices != b.numIndices
                      || a.all != b.all then
                    problems := problems.push s!"{n}: inductive type differs"
                | .ctorInfo a, .ctorInfo b =>
                  if a.induct != b.induct || a.cidx != b.cidx || a.numFields != b.numFields then
                    problems := problems.push s!"{n}: constructor differs"
                | .axiomInfo _, _ => problems := problems.push s!"{n}: the challenge declares an AXIOM"
                | _, _ => pure ()
            for d in depsOf cci do
              unless visited.contains d do
                visited := visited.insert d; queue := queue.push d
          | none =>
            nOutside := nOutside + 1
            match modOf cenv n, modOf senv n with
            | some a, some b =>
              if a != b then
                problems := problems.push s!"{n}: outside constant comes from {a} (challenge) but {b} (solution)"
              else if (`OAI).isPrefixOf a || (`ComparatorChallenges).isPrefixOf a then
                problems := problems.push s!"{n}: 'outside' constant comes from {a}"
            | _, _ => problems := problems.push s!"{n}: outside constant not resolvable on both sides"
        IO.println s!"constants reached from the statements: {nOwn} declared by the challenge (each compared), {nOutside} from Mathlib/Lean (same source module on both sides)"
        IO.println s!"declarations whose universe-parameter NAMES differ (compared after positional renaming): {renamed.size} {renamed.toList.take 8}"
        if problems.isEmpty then
          IO.println "RESULT: MATCH"
          return (0 : UInt32)
        else
          IO.println s!"RESULT: {problems.size} PROBLEM(S)"
          for p in problems.toList.take 40 do IO.println s!"    {p}"
          return (1 : UInt32)
    return rc
  | _ =>
    IO.println "usage: Compare CHALLENGE_MODULE SOLUTION_MODULE THEOREM..."
    return 2
