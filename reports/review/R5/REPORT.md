# Round 5 (R5): second exotic S⁴ proof (SmoothPoincareClearing) and critical percolation on ℤ³ (CriticalZ3)

Checked 2026-12-15 on macOS (arm64), Lean v4.34.1, Mathlib `d13f23b`, OpenAI repo HEAD `0a7d702`.
Same method as rounds 1–4 (see `../R4/REPORT.md`).

## Challenges

| Challenge | Family | Theorem | Claim |
|---|---|---|---|
| `SmoothPoincareClearing` | 381 (not linked from any docs page) | `OAI.Geometry.SmoothPoincareClearing.smooth_dimension_four_false : ¬ SmoothConjectureFor.{u} 4` | Same statement as `SmoothPoincare` (R4); an independent proof. |
| `CriticalZ3` | 213 | `OAI.CriticalZ3.critical_no_infinite` | At their critical probabilities, nearest-neighbour bond and site percolation on ℤ³ a.s. have only finite clusters. |

The challenge file `SmoothPoincareClearing.lean` differs from `SmoothPoincare.lean` only in the namespace
(lines 26 and 45; `diff`), so the R4 statement review (FAITHFUL, Lean probes) applies to it unchanged.

## Closure and static scan (`G9-H01_import_closure.py`)

- 3,673 in-tree files (1,537,398 lines): 3,638 for SmoothPoincareClearing (incl. its challenge file) and
  35 for CriticalZ3 (34 proof files, 10,421 lines, plus the challenge). Outside the tree: Mathlib and Lean
  only. No other packages, no patches.
- The CriticalZ3 proof does not import the general `CriticalPercolation` proof checked in R4; the two
  S⁴ proofs share no files (none of the 3,673 files was already in `build_abc/`).
- All 3,673 files copied and verified byte-identical (0 mismatches). Lists: `tools/r5_files.txt`,
  `tools/r5_modules.txt`, `tools/r5_modules_nochallenge.txt` (3,671).
- Red-flag text scan (comments stripped): `sorry` only in the two challenge files; 0 `axiom`,
  0 `native_decide`, 0 `ofReduceBool`/`reduceBool`, 0 `implemented_by`, 0 `extern`, 0 `unsafe`,
  0 `IO.Process`, 0 `set_option debug/bootstrap/kernel`, 0 `csimp`.
- Wider grep for kernel-bypass / environment APIs: one hit, `modifyEnv` in
  `OAI/Geometry/Skein/TangleMovie/RegularEndTransfer.lean:25`. It records a name pair in a persistent
  environment extension. The same file's `transfer_to_regular_ends` command builds a theorem or definition
  by substituting registered constants in an existing declaration and adds it with `addDecl`, i.e. through
  the kernel. No `addDeclWithoutChecking`, `Kernel.Environment`, `setEnv`, `IO.FS`, `IO.getEnv`,
  `debug.skipKernelTC`.
- 16 opaque declarations, all with bodies (listed in the route map); 17 files with macros, syntax,
  elaborators or `initialize` (one `initialize`, the extension above).

## Statement review: CriticalZ3 (subagent; probes re-run by the main session)

**Verdict: FAITHFUL.** Labels: PROVED-IN-LEAN (probe), READ-AND-COMPARED, SUSPECTED, RECALLED.

| # | Point | Label | Finding |
|---|---|---|---|
| 1a | Which outcome has mass p | PROVED-IN-LEAN | `bernoulliMeasure x y p = p•δ_x + (1−p)•δ_y`: `true` (open) has mass p |
| 1b | `bondLaw`, `siteLaw` | PROVED-IN-LEAN | probability measures; every coordinate Ber(p); coordinates mutually independent (`iIndepFun`) |
| 1c | `parameter` clamping | PROVED-IN-LEAN | identity on [0,1]; both critical values lie in [0,1], so the clamp does nothing at p_c |
| 1d | Bond encoding | PROVED-IN-LEAN | `(x,i) ↦ s(x, step x i)` is injective with range exactly the nearest-neighbour pairs; `BondOpen ω x y ↔ ∃ b, ends b = s(x,y) ∧ ω b`: every edge of ℤ³ once, no loops |
| 2 | Site model | PROVED-IN-LEAN | closed origin ⇒ empty cluster; open x lies in its own cluster; every site of a cluster is open: standard site percolation |
| 3a | Measurability, nonempty sets | PROVED-IN-LEAN | infinite-cluster events measurable; **p = 1 lies in both defining sets**, so `sInf ∅ = 0` never arises; both values are genuine `IsGLB`s in [0,1] |
| 3b | p_c > 0 | **PROVED-IN-LEAN** | Peierls path counting θ(p) ≤ (6p)ⁿ ⇒ **`bondCritical ≥ 1/6` and `siteCritical ≥ 1/6`**, stated for the challenge's own definitions (copied verbatim; main session checked the block is contained in the probe) |
| 3c | p_c < 1 | READ-AND-COMPARED + RECALLED | proved in the solution (`Subunit.lean:242/247`, planar block Peierls on z = 0 at p ≈ 1 − 1.25·10⁻¹⁵); classical values 0.2488 (bond), 0.3116 (site) |
| 4 | Conclusion vs θ(p_c) = 0 | PROVED-IN-LEAN | for every p, `(∀ᵐ ω, ∀ x, cluster finite) ↔ law p (infiniteAt 0) = 0` (translation invariance); the challenge says exactly θ_bond(p_c^bond) = 0 ∧ θ_site(p_c^site) = 0 |

Probe files (`Check/Review/R5/`, Mathlib only, no `sorry`; main-session G9-H07 re-runs, all exit 0, each
`#print axioms` showing at most `propext`, `Classical.choice`, `Quot.sound`):
`CriticalZ3Probe.lean`, `CriticalZ3PeierlsProbe.lean` (`bondCritical_ge`, `siteCritical_ge`),
`CriticalZ3TranslationProbe.lean` (`challenge_iff`).

Solution-side static checks (subagent; READ): `Model.lean` lines 1–55 byte-identical to the challenge's;
`Main.lean:107–109` restates the theorem; `Model.law .bond = bondLaw`, `Model.InfiniteAt .bond =
bondInfiniteAt` by `rfl` (`Scales.lean:70–76`), so the proof's critical value is the challenge's; 34 files in
one linear import chain; 0 hits for `sorry`, `axiom`, `native_decide`, `ofReduceBool`, `implemented_by`,
`extern`, `opaque`, `unsafe`, macros/elaborators, `initialize`, `set_option`; structures (`ScaleData`,
`Exploration.Valid`, …) built non-circularly.

### The finite inequality behind the proof
The proof is a Grimmett–Marstrand-style dynamic renormalisation without sprinkling. Sprinkling is replaced
by `OAI.HyperedgeComparison.joint_comparison` (`HyperedgeComparison.lean:1653`): for a finite hypergraph with
independent, possibly non-uniform hyperedges, if every a ∈ A reaches T with probability ≥ b, then
b · P(o ↔ A) ≤ P(o ↔ A ∧ o ↔ T). `law p` there is `Measure.pi (fun e => bernoulliMeasure true false (p e))`
and `eventProb` is the integral of the indicator (main session read both).
- CITED from OpenAI's paper (`introduction.tex:86–104`): with T a singleton this gives the multiplicative
  gluing inequality of Kozma–Nitzan (arXiv:2401.12397, Conjecture 1), also considered by van den Berg and
  Engelenburg; Kozma–Nitzan reduced θ(p_c) = 0 to it. The same paper says earlier public work already reported
  this (Leder 2026: a Lean formalisation of critical bond nonpercolation on every ℤ^d, d ≥ 2; AI-produced
  expositions prompted by Ahmed Bou-Rabee covering the Kozma–Nitzan inequalities and site percolation for
  d ≥ 3). Priority is therefore not OpenAI's claim; their paper is a self-contained ℤ³ argument.
- NUMERICAL (subagent): exact enumeration on 6,000 random small graphs/hypergraphs (≤ 7 nodes, ≤ 11 edges)
  plus 360 hill-climbing searches minimising the ratio found no violation (minimum ratio 1 − 10⁻¹⁴, at
  equality cases). Scripts: scratchpad `joint_test.py`, `joint_opt2.py` (the subagent's own code).
- Independent phrasing (main session): `Check/GluingStatementOnly.lean` states the inequality with Mathlib
  only (own `OpenAdj`, `Reaches`, `bits`; G9-H07 exit 0); `Check/GluingClosed.lean` proves it from OpenAI's
  theorem (result: Machine checks below).

Route map: `reports/gen9/G9-RT04_critical_z3_route.md`. Second S⁴ proof route map:
`reports/gen9/G9-RT03_exotic_s4_second_proof_route.md` (witness X_*, the papers' unknotted manifold, which no
paper claims is exotic; Freedman formalised separately; Khovanov skein-module obstruction
"marked ≠ 4·vacuum"; no shared files with the first proof).

## Machine checks

| Check | Result | Log |
|---|---|---|
| Sandboxed build (`G9-H03`, 4 targets) | exit 0 after 5,291 s, 12,596 jobs; memory peak 183 GB (guard cap 200 GB) | `r5_build.log`, `r5_build_guard.log` |
| Warnings | only 2: `declaration uses sorry` at `ComparatorChallenges/SmoothPoincareClearing.lean:42` and `ComparatorChallenges/CriticalZ3.lean:56` (the challenge theorems); 0 errors | `r5_build.log` |
| Compare (`G9-H05`, my stand-in for Comparator) | **MATCH 2/2**: solution statements identical to the challenges; SmoothPoincareClearing: 1 challenge-declared constant compared + 69 Mathlib/Lean constants; CriticalZ3: 20 challenge-declared + 64 Mathlib/Lean; 0 universe-name differences | `compare_r5.log` |
| Axiom audit (`tools/Audit.lean`, solution-only list, 3,671 modules) | 209,975 theorems, 114,730 definitions; 0 axioms declared, 0 unsafe; refers to `sorryAx` / `ofReduceBool` / `trustCompiler` / `reduceBool` / `reduceNat`: all false; outside axioms actually referred to: `propext`, `Classical.choice`, `Quot.sound` only; exported vs full data (3 modules with separate parts): 912 constants, 0 missing, 0 type differences, 0 value differences; 2 min 46 s | `audit_r5_nochallenge.log` |
| Opaque constants (full list from `tools/AuditAllOpaques.lean`, a copy of the auditor that prints up to 100 instead of 20) | 29, all with values: the 16 `opaque` declarations of the static scan; 2 `irreducible_def` wrappers (`…Shuffle.wrapped…`, `…Shuffle.Raw.wrapped…`); 9 helpers of the `PointRewrite` tactic (`norm`, `gather`, `head`, `proveEvenLinear(.direct)`, `Spine.*`); 2 pieces of the `transfer_to_regular_ends` command (`replaceConstants`, `substitutions`) | `audit_r5_opaques.log` |
| Kernel replay, "as compiled" (`tools/Replay2.lean`, `G9-H11_replay_watchdog.sh`) | **3,675 / 3,675 ok** (the 3,673 R5 modules plus `Check.GluingStatementOnly` and `Check.GluingClosed`), 0 failed, guard never tripped. Three runs: (1) 3,635 modules that compiled in < 120 s, 12 procs × 16 GB, idle 400 s: 3,634 ok in 1,810 s, 1 kicked for memory (`OAI.Geometry.ExoticSphere`, at the 16 GB cap); (2) that module alone, 96 GB cap: ok, 4 constants, 85 s; (3) the 40 modules that compiled in ≥ 120 s, 4 procs × 48 GB, idle 3,600 s: 40 ok in 2,239 s, slowest `OAI.CategoryTheory.HorizontalBar.ExternalProduct` (150 constants, 1,213 s), then `…CotensorBar` (524 s), `…ExtensionOfScalars` (356 s). The merged `tools/r5_replayed_ok.txt` equals the module list exactly | `replay_r5.log`, `replay_r5_exoticsphere.log`, `replay_r5_heavy.log`, `tools/replay_r5*/` |
| Gluing inequality, own phrasing (`Check/GluingStatementOnly.lean` → `Check/GluingClosed.lean`) | sandboxed build exit 0, no warnings; `#guard_msgs` confirms `G9GluingStmt.statement` depends on `[propext, Classical.choice, Quot.sound]` (this traces the whole closure, through OpenAI's constants). Audit of the 2 files: 0 axioms, 0 opaque, 0 unsafe; the 8 OpenAI constants they use (`joint_comparison`, `eventProb_eq_real`, `law`, `Adj`, `Connected`, `Meets`, …) lie in `OAI.Probability.CriticalZ3.HyperedgeComparison`, audited above; both replayed ok | `gluing_build.log`, `audit_gluing.log` |

Compile times (`tools/r5_compile_times.txt`): total 86,994 s of CPU-time across the R5 modules; the slowest
took 1,080 s (`HorizontalBar.ExternalProduct`); 105 took ≥ 60 s and 40 took ≥ 120 s, almost all in the
category-theory layer (`HorizontalBar`, `FilteredDG`, `BigradedDG`, `GroupoidCoefficients`) that builds the
skein-lasagna invariant. Unlike R4, the heavy modules needed separate replay settings.

## Assessment

- Both challenges pass every check available on this Mac: sandboxed build, statement comparison
  (MATCH 2/2, definition bodies included), axiom audit (standard three only, no `sorryAx`, no compiler
  trust; 29 opaque constants, all with values), and an independent-process kernel replay of all 3,673
  modules.
- SmoothPoincareClearing: statement identical to SmoothPoincare up to the namespace, so it is FAITHFUL by
  the R4 review. It is a genuinely independent second proof (no shared files) with a different witness and
  a different invariant. The witness is the papers' X_*, built from unknotted bands and product bars; no paper
  claims that X_* is exotic, so the Lean proof is the only source for that fact. Its obstruction is a
  Khovanov skein-lasagna computation: `marked_eq_four_smul_vacuum` for S⁴ (from a diffeomorphism) versus
  `marked_ne_four_smul_vacuum` for X_*. The second uses a Fricke-cubic / Vieta step that does not appear in
  any paper (route map `G9-RT03`).
- CriticalZ3: statement FAITHFUL (bond and site, nearest-neighbour ℤ³; each `p_c` is an `sInf` over a set
  that contains p = 1, so a genuine greatest lower bound in [0,1]). The Lean probes show p_c ≥ 1/6 for both,
  so the claim is not the trivial case p = 0; the solution itself proves p_c < 1. The proof is a
  Grimmett–Marstrand-style renormalisation without sprinkling, resting on the finite inequality
  `joint_comparison`. I restated that inequality with Mathlib only and proved my version from OpenAI's
  theorem in the kernel (above). Its mathematical attribution is CITED from OpenAI's paper: it is
  Kozma–Nitzan's gluing inequality (arXiv:2401.12397, Conjecture 1), and the paper credits earlier public
  work on the same result (route map `G9-RT04`).
- Not human-verified mathematics: both route maps found steps (the Fricke/Vieta argument; the
  `joint_comparison` proof) that exist in Lean but in no paper I checked. The kernel check makes them
  correct relative to Lean's foundations; it does not make them refereed.
- Trust is relative to the Lean kernel on macOS plus my replay tool. Comparator (Linux only) and an
  independent kernel (nanoda / lean4lean) have not been run.
