import OAI.Geometry.ExoticSphere.SlotAction.BaseChange
/-! Read-only probe (2026-12-19): why does nanoda reject `PolynomialAction.baseChange_fixed`?
1. list the `let`s in its stored proof term (declared type vs the value's own type);
2. ask Lean's kernel (`Lean.Kernel.isDefEq`) about `s.obj`, `j.obj` and `fun i => i`;
3. have Lean's kernel check two copies of the theorem under a new name, in a scratch environment that is
   thrown away: the stored proof term, and the same term with every `let` substituted into its body
   (which is what nanoda's `infer_let` does). Nothing is added to any file. -/
open Lean Meta

set_option pp.maxSteps 3000
set_option maxHeartbeats 0

def target : Name :=
  Name.mkNum (`_private ++ `OAI.Geometry.ExoticSphere.SlotAction.BaseChange) 0 ++
    `OAI.Geometry.ExoticSphere.SlotAction.PolynomialAction.baseChange_fixed

partial def showLets (e : Expr) : MetaM Unit := do
  match e with
  | .letE n t v b nonDep =>
    IO.println s!"LET {n} (nonDep := {nonDep})"
    IO.println s!"  declared type : {← ppExpr t}"
    IO.println s!"  value's type  : {← ppExpr (← inferType v)}"
    IO.println s!"  value         : {(toString (← ppExpr v)).take 300}"
    withLetDecl n t v fun x => showLets (b.instantiate1 x)
  | .mdata _ b => showLets b
  | _ => IO.println s!"BODY (head): {(toString (← ppExpr e.getAppFn)).take 300}, {e.getAppNumArgs} args"

/-- distinct `let` nodes (shared subterms visited once) -/
def countLets (e : Expr) : MetaM Nat := do
  let r ← IO.mkRef 0
  e.forEach fun x => if x.isLet then r.modify (· + 1) else pure ()
  r.get

def zetaAll (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => match e with
    | .letE _ _ v b _ => return .done (b.instantiate1 v)
    | _ => return .continue)

def kernelCheck (label : String) (ci : ConstantInfo) (value : Expr) : CoreM Unit := do
  let decl := Declaration.thmDecl
    { name := ci.name ++ `probe_copy, levelParams := ci.levelParams, type := ci.type, value }
  let t0 ← IO.monoMsNow
  match (← getEnv).toKernelEnv.addDeclCore 0 512 decl none with
  | .ok _ => IO.println s!"KERNEL {label}: accepted ({(← IO.monoMsNow) - t0} ms)"
  | .error ex =>
    let msg ← (ex.toMessageData {}).toString
    IO.println s!"KERNEL {label}: REJECTED ({(← IO.monoMsNow) - t0} ms): {msg.take 2500}"

#eval show MetaM Unit from do
  let env ← getEnv
  let some ci := env.find? target | throwError "constant not found: {target}"
  IO.println s!"CONST {ci.name} (theorem: {ci.isTheorem})"
  let v := ci.value! (allowOpaque := true)
  IO.println s!"let-expressions in the stored value: {← countLets v}"
  -- 1. the lets, inside the binders
  lambdaTelescope v fun xs body => do
    showLets body
    -- 2. kernel defeq on the object maps
    let byName (s : String) : MetaM Expr := do
      for x in xs do
        if (← x.fvarId!.getUserName).toString == s then return x
      throwError "no binder named {s}"
    let s ← byName "s"
    let j ← byName "j"
    let sObj := Expr.proj `OAI.CategoryTheory.DGCat.DGFunctor 0 s
    let jObj := Expr.proj `OAI.CategoryTheory.DGCat.DGFunctor 0 j
    let sTy ← whnf (← inferType sObj)
    let jTy ← whnf (← inferType jObj)
    IO.println s!"type of s.obj : {← ppExpr sTy}"
    IO.println s!"type of j.obj : {← ppExpr jTy}"
    let dom := sTy.bindingDomain!
    IO.println s!"object type, fully unfolded : {← ppExpr (← withTransparency .all (whnf dom))}"
    let idFn := Expr.lam `i dom (.bvar 0) .default
    let lctx ← getLCtx
    let k (a b : Expr) : String :=
      match Lean.Kernel.isDefEq env lctx a b with
      | .ok r => toString r
      | .error _ => "kernel exception"
    IO.println s!"KERNEL isDefEq  s.obj  =?= j.obj        : {k sObj jObj}"
    IO.println s!"KERNEL isDefEq  s.obj  =?= fun i => i   : {k sObj idFn}"
    IO.println s!"KERNEL isDefEq  j.obj  =?= fun i => i   : {k jObj idFn}"
    IO.println s!"KERNEL isDefEq  types of s.obj, j.obj   : {k sTy jTy}"
  -- 3. kernel check of two copies
  kernelCheck "stored proof term" ci v
  let v' ← zetaAll v
  IO.println s!"let-expressions after substitution: {← countLets v'}"
  kernelCheck "same term with lets substituted" ci v'
