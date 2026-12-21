/-
G9-H04 (written by the checking session; not part of the repository under test).

Reads the compiled module files directly (all parts: exported, server, private), as Lean's own
`leanchecker` does, and reports for every module whose name starts with one of the given prefixes:
  * how many theorems / definitions / axioms / opaque constants it declares,
  * every axiom it declares, every `unsafe` constant,
  * every constant from OUTSIDE those modules that their declarations refer to and that is an axiom.
It does not use `#print axioms` or any elaborator of the library under test.

usage (inside `lake env`):  lean --run tools/Audit.lean PREFIX [PREFIX ...]
-/
import Lean
open Lean

unsafe def readParts (module : Name) : IO (Array ModuleData) := do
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
  return parts.map (·.1)

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

unsafe def readFull (module : Name) : IO ModuleData := do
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
  return parts[parts.size-1].1

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let sp ← searchPathRef.get
  let prefixes := args.map String.toName
  let mut modSet : NameSet := {}
  for path in (← SearchPath.findAllWithExt sp "olean") do
    if let some m := (← searchModuleNameOfFileName path sp) then
      if prefixes.any (·.isPrefixOf m) then modSet := modSet.insert m
  let mods := modSet.toArray
  IO.println s!"modules audited: {mods.size}"
  let mut own : NameSet := {}
  let mut refs : NameSet := {}
  let mut nThm := 0
  let mut nDef := 0
  let mut nOpaque := 0
  let mut nOther := 0
  let mut axioms : Array (Name × Name) := #[]
  let mut unsafes : Array (Name × Name) := #[]
  let mut opaques : Array (Name × Name) := #[]
  -- exported-versus-full consistency
  let mut nExported := 0
  let mut typeMismatch : Array (Name × Name) := #[]
  let mut missingInFull : Array (Name × Name) := #[]
  let mut kindPairs : Std.HashMap String Nat := {}
  let mut valueMismatch : Array (Name × Name) := #[]
  let mut nMultiPart := 0
  for m in mods do
    let parts ← readParts m
    if parts.size > 1 then
      nMultiPart := nMultiPart + 1
      let full := parts[parts.size-1]!
      let mut tbl : Std.HashMap Name ConstantInfo := {}
      for name in full.constNames, ci in full.constants do
        tbl := tbl.insert name ci
      for i in [0:parts.size-1] do
        let part := parts[i]!
        for name in part.constNames, ci in part.constants do
          nExported := nExported + 1
          match tbl[name]? with
          | none => missingInFull := missingInFull.push (m, name)
          | some ci' =>
            if ci.type != ci'.type || ci.levelParams != ci'.levelParams then
              typeMismatch := typeMismatch.push (m, name)
            let key := s!"{kindOf ci} (exported) / {kindOf ci'} (full)"
            kindPairs := kindPairs.insert key (kindPairs.getD key 0 + 1)
            match ci.value? (allowOpaque := true), ci'.value? (allowOpaque := true) with
            | some v, some v' => if v != v' then valueMismatch := valueMismatch.push (m, name)
            | _, _ => pure ()
    let md ← readFull m
    for name in md.constNames, ci in md.constants do
      own := own.insert name
      match ci with
      | .axiomInfo _ => axioms := axioms.push (m, name)
      | .thmInfo _ => nThm := nThm + 1
      | .defnInfo _ => nDef := nDef + 1
      | .opaqueInfo _ => nOpaque := nOpaque + 1; opaques := opaques.push (m, name)
      | _ => nOther := nOther + 1
      if ci.isUnsafe then unsafes := unsafes.push (m, name)
      refs := ci.getUsedConstantsAsSet.foldl (fun s n => s.insert n) refs
  IO.println s!"declared in these modules: {nThm} theorems, {nDef} definitions, {nOpaque} opaque, {nOther} other (inductive types, constructors, recursors, ...)"
  IO.println s!"AXIOMS DECLARED in these modules: {axioms.size}"
  for (m, n) in axioms.toList.take 40 do IO.println s!"    {n}   (in {m})"
  IO.println s!"unsafe constants in these modules: {unsafes.size}"
  for (m, n) in unsafes.toList.take 20 do IO.println s!"    {n}   (in {m})"
  IO.println s!"opaque constants: {opaques.size}"
  for (m, n) in opaques.toList.take 100 do IO.println s!"    {n}   (in {m})"
  IO.println s!"modules with separate exported and private parts: {nMultiPart}"
  IO.println s!"exported constants compared with the full data: {nExported}"
  IO.println s!"    exported constant missing from full data: {missingInFull.size}"
  for (m, n) in missingInFull.toList.take 10 do IO.println s!"        {n}   (in {m})"
  IO.println s!"    exported TYPE differs from full type: {typeMismatch.size}"
  for (m, n) in typeMismatch.toList.take 10 do IO.println s!"        {n}   (in {m})"
  IO.println s!"    exported VALUE differs from full value (where both present): {valueMismatch.size}"
  for (m, n) in valueMismatch.toList.take 10 do IO.println s!"        {n}   (in {m})"
  for (k, v) in kindPairs.toList do IO.println s!"    kind pairing {k}: {v}"
  let ext := refs.toArray.filter (fun n => !own.contains n)
  IO.println s!"distinct outside constants referred to: {ext.size}"
  for bad in [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler, `Lean.reduceBool, `Lean.reduceNat] do
    IO.println s!"    refers to {bad}: {refs.contains bad}"
  for good in [`propext, `Classical.choice, `Quot.sound] do
    IO.println s!"    refers to {good}: {refs.contains good}"
  -- classify the outside constants using the defining modules' full data
  Lean.withImportModules #[{module := `Mathlib}, {module := `Lean}] {} fun env => do
    let mut missing : Array Name := #[]
    let mut byMod : NameMap (Array Name) := {}
    let mut pubAx := 0
    for n in ext do
      match env.find? n with
      | none => missing := missing.push n
      | some ci =>
        if let .axiomInfo _ := ci then pubAx := pubAx + 1
        match env.getModuleIdxFor? n with
        | none => missing := missing.push n
        | some idx =>
          let mn := env.header.moduleNames[idx.toNat]!
          byMod := byMod.insert mn ((byMod.getD mn #[]).push n)
    IO.println s!"outside constants not found in Mathlib/Lean environment: {missing.size}"
    for n in missing.toList.take 15 do IO.println s!"    {n}"
    IO.println s!"outside constants that LOOK like axioms at the exported level: {pubAx}"
    let mut trueAx : Array (Name × Name) := #[]
    let mut nMods := 0
    for (mn, names) in byMod.toList do
      nMods := nMods + 1
      let md ← readFull mn
      let mut tbl : NameMap ConstantInfo := {}
      for name in md.constNames, ci in md.constants do
        tbl := tbl.insert name ci
      for n in names do
        match tbl.find? n with
        | some (.axiomInfo _) => trueAx := trueAx.push (mn, n)
        | _ => pure ()
    IO.println s!"defining modules consulted: {nMods}"
    IO.println s!"OUTSIDE AXIOMS actually referred to (from full module data): {trueAx.size}"
    for (m, n) in trueAx.toList do IO.println s!"    {n}   (in {m})"
  return 0
