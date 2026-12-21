# QRH check — the 7/8 zero-free half-plane ("quasi-Riemann hypothesis") (2026-12-13)

Written by the checking session. Repository under test: `github.com/openai/math` at `0a7d702` (clone
unchanged). Challenges `lean/ComparatorChallenges/{QuasiRiemannHypothesis, DirichletSevenEighths,
HeckeSevenEighths}`; solution modules `OAI.NumberTheory.DirichletL.Nonvanishing` and
`OAI.NumberTheory.DirichletL.Hecke.Nonvanishing`. Paper:
`preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/build/paper.tex` (16,677 lines; a second
version `...-October-5-2026/build/paper2.tex`, 3,988 lines). Scope doc `lean/docs/003.md`.

## Statements

- ζ: `riemannZeta s ≠ 0` for `7/8 < s.re`.
- Dirichlet: for every `q`, every `χ : DirichletCharacter ℂ q`, `LFunction χ s ≠ 0` for `7/8 < s.re`
  unless `χ = 1 ∧ s = 1`.
- Hecke: for every finite-order Hecke character of Q(√−3) (challenge's own `Character` /
  `LFunction`, 245-line file), `LFunction χ s ≠ 0` for `7/8 < s.re` unless `χ.residue = 1 ∧ s = 1`.
- These are exactly the paper's Theorem 1 (paper.tex lines 106–111): every finite-order Hecke
  L-function over Q(√−3) and every Dirichlet L-function, including ζ, has no zero in Re s > 7/8,
  pole at s = 1 allowed.

## Results (PROVED-IN-LEAN unless stated)

| Check | Result |
| --- | --- |
| Import closure (G9-H01, text only) | 2,926 files in `OAI.NumberTheory.DirichletL` (489,484 lines), plus one module each from PrimeNumberTheoremAnd (`Wiener`) and rellich-kondrachov (`...Sobolev.Euclidean.Rellich`). Red-flag scan clean (0 sorry / axiom / native_decide / reduceBool / implemented_by / extern / unsafe / opaque / #eval / macro / elab / csimp). |
| Third-party code | Both needed modules are MODIFIED (not created) by OpenAI's patches, so the upstream repositories were fetched at the pinned commits as GitHub tarballs (PrimeNumberTheoremAnd c39a751 sha256 4c2c8827fd053cee…, rellich-kondrachov 70f85d4 sha256 232378bc08eb7ce6…) into `download/openai_math/deps/`, checked for absolute/parent paths and symlinks (none), extracted, and patched as text (`patch -p1`; dry run first). After patching, the closures need only Mathlib: 4 PrimeNumberTheoremAnd files (Wiener, Fourier, SmoothExistence, Sobolev; 2,565 lines) and 15 RellichKondrachov files (4,008 lines); red-flag scans clean. `patch` and my G9-H12 extractor agree byte for byte on a file both produce. |
| Staging | 2,926 + 4 + 15 files copied byte-identical (cmp); 3 challenges byte-identical. lakefile gained a `RellichKondrachov` lean_lib. |
| Build (G9-H03, no-network sandbox, upstream Mathlib d13f23b) | exit 0, 11,871 jobs, ~62 min (21:36–22:38); only warnings: the three challenges' `sorry`s. Slowest module 49 s. Memory guard (G9-H13, 350 GB): peak 59 GB. |
| Statement comparison (G9-H05) | All three: statement identical to challenge, RESULT: MATCH. Hecke: 64 challenge-declared definitions reached from the statement, each compared identical; 233 Mathlib/Lean constants, same source modules. |
| Own phrasing (`Check/QrhStatementOnly.lean`, Mathlib only) | `ZetaZerosLeSevenEighths` (every zero of ζ has Re ≤ 7/8) and `DirichletZerosLeSevenEighths` (same for every Dirichlet L-function, excluding only χ = 1, ρ = 1). Sanity: ζ = Σ n^{−s} on Re s > 1; trivial zeros exist; ζ(1) ≠ 0 in Mathlib; L(·, 1 mod 1) = ζ. |
| Closure (`Check/QrhClosed.lean`) | Both proved from the OAI theorems; `#guard_msgs in #print axioms` pins each to exactly [propext, Classical.choice, Quot.sound]. |
| Hecke fidelity (`Check/Review/HK/REPORT.md`) | FAITHFUL, PROVED-IN-LEAN: the challenge's LFunction equals (1/6) Σ_{α≠0} χ(α)/N(α)^s on Re s > 1, is holomorphic off {0, 1}, its pole set is exactly `hpole`'s, Characters exist. |
| Axiom audit (tools/Audit.lean) | 2,947 proof + check modules: 37,714 theorems, 15,405 definitions, 0 axioms declared, 0 unsafe, 0 opaque; no reference to sorryAx, ofReduceBool, reduceBool, reduceNat, trustCompiler; outside axioms referred to directly: propext, Classical.choice. `audit_qrh.log`. |
| Kernel replay (Replay2 via G9-H11, 16 procs × 16 GB cap, 200 GB guard) | 2,950/2,950 ok (proofs, dependencies, challenges, checks), 0 failed, 0 kicked, guard not tripped, 2,934 s; 53,510 declarations re-checked (= audit's 53,405 + the challenges' 105). All plain files, so this equals the stock method. Logs `tools/replay_qrh/`. |

## Not done / caveats

- Same kernel as the compiler; no independent kernel (nanoda / lean4lean); Comparator not run (Linux).
- Trust in Mathlib's `riemannZeta`, `DirichletCharacter.LFunction`, `WeakFEPair`, `HurwitzZeta`
  definitions (sanity-checked, not audited).
- The upstream tarballs come from GitHub's archive service for the pinned commits; I did not compare
  them with a git clone.
- The paper's mathematics (16,677 lines) was not read beyond the abstract and Theorem 1.

## Files

`build_abc/OAI/NumberTheory/DirichletL/` (2,926), `build_abc/PrimeNumberTheoremAnd/{Wiener,Fourier,
SmoothExistence,Sobolev}.lean`, `build_abc/RellichKondrachov/` (15), `build_abc/ComparatorChallenges/
{QuasiRiemannHypothesis,DirichletSevenEighths,HeckeSevenEighths}.{lean,json}`, `Check/QrhStatementOnly.lean`,
`Check/QrhClosed.lean`, `Check/Review/HK/`, `tools/qrh_modules.txt`, `tools/qrh_compile_times.tsv`,
`qrh_build.log`, `qrh_build_guard.log`, `qrh_check.log`, `audit_qrh.log`, `tools/replay_qrh/`;
`download/openai_math/deps/{pnt,rellich}/{src.tar.gz,src,patched}`.
