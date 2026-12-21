/-
G9-H10 (written by the checking session; not part of the repository under test).

Kernel replay of modules "as compiled".  For each module in the list it rebuilds the environment
the COMPILER had when it elaborated that module — imports loaded at the `exported` level for a
`module`-system file (Lean.Elab.processHeaderCore, v4.34.1), at the `private` level for a plain
file — and then re-checks every constant the module declares (from its most private data part,
i.e. including all proof terms) in the Lean kernel.

The toolchain's `leanchecker` instead loads every transitive import at the `private` level, which
makes bodies visible that the compiler never saw; that is still sound but can make the kernel's
definitional-equality search take vastly longer and use far more memory.

Modules are processed one at a time.  usage (LEAN_PATH set):  lean --run tools/Replay2.lean LISTFILE
-/
import Lean.CoreM
import Lean.Replay
open Lean

unsafe def replayAsCompiled (module : Name) : IO (Bool × Nat) := do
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
  let (mod, _) := parts[0]
  let level : OLeanLevel := if mod.isModule then .exported else .private
  let (_, s) ← importModulesCore mod.imports (globalLevel := level) |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (level := level)
  let mut newConstants := {}
  let mut n := 0
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
    n := n + 1
  discard <| env.toKernelEnv.replay newConstants
  env.freeRegions
  return (mod.isModule, n)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | listFile :: _ =>
    let mods := ((← IO.FS.lines listFile).filter (·.trimAscii.toString != "")).map (·.trimAscii.toString.toName)
    let out ← IO.getStdout
    let mut failed := 0
    let mut ok := 0
    for m in mods do
      IO.println s!"start {m}"
      out.flush
      let t0 ← IO.monoMsNow
      match (← (replayAsCompiled m).toBaseIO) with
      | .ok (isMod, n) =>
        ok := ok + 1
        IO.println s!"ok {m} [{if isMod then "module, imports as exported" else "plain file, imports in full"}; {n} constants; {(← IO.monoMsNow) - t0} ms]"
      | .error e =>
        failed := failed + 1
        IO.println s!"FAILED {m}: {e}"
      out.flush
    IO.println s!"REPLAY DONE: {ok} ok, {failed} failed, of {mods.size}"
    return (if failed == 0 then 0 else 1)
  | _ =>
    IO.println "usage: Replay2 LISTFILE"
    return 2
