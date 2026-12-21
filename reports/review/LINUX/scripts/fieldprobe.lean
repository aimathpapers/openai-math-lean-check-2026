import OAI.NumberTheory.Transcendence.IteratedPeriods.FrameComparison
/-! Read-only probe (2026-12-21): nanoda runs out of memory on
`OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFiber.field` (traced, EffectiveZilberPink export).
This is a plain (non-`module`) file, so its imports are loaded in full, with every definition body visible,
as in a lean4export of the solution. Lean's kernel checks a copy of the theorem under a new name in a scratch
environment that is thrown away. Then the same for its neighbour `along`, which uses it.
Nothing is added to any file. -/
open Lean Meta

set_option maxHeartbeats 0

/-- append a line to the trace file and flush, so it survives if the process is killed -/
def say (msg : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "$LINUX_WORK/probes/out/fieldprobe.trace" .append
  h.putStrLn s!"{← IO.monoMsNow} {msg}"
  h.flush

def target : Name := `OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFiber.field

def kernelCheck (label : String) (ci : ConstantInfo) : CoreM Unit := do
  let decl := Declaration.thmDecl
    { name := ci.name ++ `probe_copy, levelParams := ci.levelParams, type := ci.type,
      value := ci.value! (allowOpaque := true) }
  say s!"KERNEL {label}: start"
  let t0 ← IO.monoMsNow
  match (← getEnv).toKernelEnv.addDeclCore 0 512 decl none with
  | .ok _ => say s!"KERNEL {label}: accepted ({(← IO.monoMsNow) - t0} ms)"
  | .error ex =>
    let msg ← (ex.toMessageData {}).toString
    say s!"KERNEL {label}: REJECTED ({(← IO.monoMsNow) - t0} ms): {msg.take 2500}"

#eval show MetaM Unit from do
  let env ← getEnv
  let some ci := env.find? target | throwError "constant not found: {target}"
  let v := ci.value! (allowOpaque := true)
  say s!"CONST {ci.name} (theorem: {ci.isTheorem}); proof term: {v.approxDepth} depth, \
    {(v.getUsedConstants).size} constants used directly"
  -- direct constants that are definitions (could be unfolded by the kernel), with their reducibility hints
  for c in v.getUsedConstants do
    if let some (.defnInfo d) := env.find? c then
      let h := match d.hints with | .opaque => "opaque" | .abbrev => "abbrev" | .regular n => s!"regular {n}"
      say s!"  uses definition {c}  hints={h}"
  kernelCheck "field (full bodies)" ci
