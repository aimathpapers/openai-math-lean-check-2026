import OAI.NumberTheory.Vojta.Main

/-!
# XC: axioms of OAI's own sanity facts about the Theorem A definitions

This file imports only OAI's proof library (not the challenge module). It prints the axioms of
OAI's `geometric_and_arithmetic_setup : Setup` (properties of `Weil`, `count`,
`logCanonicalBundle`, `FieldOfDefinition`, ... on OAI's byte-copy of the challenge definitions),
of their internal height package `heightSpec` (includes Northcott for ample bundles), and of
the comparison `Represents.weil` linking the challenge `Weil` to their internal notion.
-/

open OAI.NumberTheory.Vojta

#check @Comparison.Represents.weil
#check @Geometry.HeightSpec.northcott
#print axioms geometric_and_arithmetic_setup
#print axioms Geometry.heightSpec
#print axioms Comparison.Represents.weil
#print axioms truncated_height_inequality
