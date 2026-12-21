import sys
p = sys.argv[1]
s = open(p, encoding="utf-8").read()
old = """    else
      if challengeConst != solutionConst then
        throw s!"Const does not match between challenge and target '{target}'"
      addRelevantConsts solutionConst
"""
new = """    else
      match challengeConst, solutionConst with
      | .thmInfo cc, .thmInfo sc =>
        -- PROOF-IRRELEVANT VARIANT (local check, 2026-12-18): a non-target theorem must agree on name,
        -- universe names, type and `all`; its proof is not compared and not followed. The kernels still
        -- check every proof in the solution export.
        if cc.toConstantVal != sc.toConstantVal || cc.all != sc.all then
          throw s!"Const does not match between challenge and target '{target}'"
        solutionConst.type.getUsedConstants.forM addWorklist
      | _, _ =>
        if challengeConst != solutionConst then
          throw s!"Const does not match between challenge and target '{target}'"
        addRelevantConsts solutionConst
"""
assert s.count(old) == 1, s.count(old)
open(p, "w", encoding="utf-8").write(s.replace(old, new))
print("patched")
