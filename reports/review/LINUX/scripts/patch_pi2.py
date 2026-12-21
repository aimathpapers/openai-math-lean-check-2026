import sys
p = sys.argv[1]
s = open(p, encoding="utf-8").read()
old = """        solutionConst.type.getUsedConstants.forM addWorklist
      | _, _ =>
"""
new = """        solutionConst.type.getUsedConstants.forM addWorklist
      | .defnInfo cd, .defnInfo sd =>
        -- PROOF-IRRELEVANT VARIANT, rule 2: a definition's universe parameters are compared up to
        -- renaming by position (they are bound variables; every use site is still compared exactly).
        let names := (List.range cd.levelParams.length).map fun i => Lean.Name.mkSimple s!"_canon_u{i}"
        let lvls := names.map Lean.Level.param
        let norm (d : Lean.DefinitionVal) : Lean.ConstantInfo :=
          .defnInfo { d with levelParams := names,
                             type := d.type.instantiateLevelParams d.levelParams lvls,
                             value := d.value.instantiateLevelParams d.levelParams lvls }
        if cd.levelParams.length != sd.levelParams.length || norm cd != norm sd then
          throw s!"Const does not match between challenge and target '{target}'"
        addRelevantConsts solutionConst
      | _, _ =>
"""
assert s.count(old) == 1, s.count(old)
open(p, "w", encoding="utf-8").write(s.replace(old, new))
print("patched rule 2")
