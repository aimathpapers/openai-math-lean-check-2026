/-
Written by the checking session (not part of the repository under test).

`Check/Archive/ExtendedRiemannHypothesis.lean` is a byte-identical copy of the file
`ExtendedRiemannHypothesis.lean` from the 7 December 2026 statements archive (it imports only
Mathlib and ends in `theorem statement : Statement := sorry`).  Here its `Statement` is proved,
without `sorry`, from the library under test together with `Check/ErhArchive.lean`.
-/
import Check.Archive.ExtendedRiemannHypothesis
import Check.ErhArchive

namespace G9Check

theorem archive_erh_file_statement : ExtendedRiemannHypothesis.Statement :=
  G9Check.archive_erh

end G9Check

#print axioms G9Check.archive_erh_file_statement
