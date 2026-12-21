# Round 4 (R4): exotic S⁴ (SmoothPoincare) and critical percolation (CriticalPercolation)

Checked 2026-12-15 on macOS (arm64), Lean v4.34.1, Mathlib `d13f23b`, OpenAI repo HEAD `0a7d702`.
Same method as rounds 1–3: copy the import closure byte-identical into `build_abc/`, compile in the
no-network sandbox, compare challenge vs solution statements, audit axioms, replay every module
through the kernel, and review the statements by hand and with Lean probes.

## Challenges

| Challenge | Family | Theorem | Claim |
|---|---|---|---|
| `SmoothPoincare` | 381 | `OAI.Geometry.SmoothPoincare.smooth_dimension_four_false : ¬ SmoothConjectureFor.{u} 4` | The smooth Poincaré conjecture fails in dimension 4 (an exotic smooth homotopy 4-sphere exists). |
| `CriticalPercolation` | 213 | `OAI.CriticalPercolation.BondGraph.no_percolation_at_criticality` | θ(p_c) = 0 for Bernoulli bond percolation on every infinite, connected, locally finite, quasi-transitive multigraph with p_c < 1. |

Not covered this round: `SmoothPoincareClearing` (same statement up to namespace, independent
3,637-file proof), `CriticalZ3`, `CayleyPercolation`, `BenjaminiSchramm`, `YamabeFamily`.

## Closure and static scan (`G9-H01_import_closure.py`)

- 3,245 in-tree files (499,714 lines): 2,617 for SmoothPoincare (incl. its challenge file), 628 for
  CriticalPercolation. Outside the tree: Mathlib, Lean, Std only. No other packages, no patches.
- None of the 3,245 files was already in `build_abc/`; all copied and verified byte-identical
  (0 mismatches). Lists: `tools/r4_files.txt`, `tools/r4_modules.txt`,
  `tools/r4_modules_nochallenge.txt` (3,243).
- Red-flag text scan (comments stripped): `sorry` only in the two challenge files; 0 `axiom`,
  0 `native_decide`, 0 `ofReduceBool`/`reduceBool`, 0 `implemented_by`, 0 `extern`, 0 `unsafe`,
  0 `IO.Process`, 0 `set_option debug/bootstrap/kernel`, 0 `csimp`.
- A wider grep of all 3,245 files for kernel-bypass or environment APIs (`addDeclWithoutChecking`,
  `Kernel.Environment`, `setEnv`, `modifyEnv`, `IO.FS`, `IO.Process`, `IO.getEnv`,
  `debug.skipKernelTC`, `implemented_by`, `@[extern`) finds nothing.
- 5 opaque declarations, all with values (so they add no axioms; proofs can use only their types):
  - `OAI.Yamabe.Fredholm.Orientation.orient : Σ T : Type, Torsor ℤˣ T := ⟨ℤˣ, inferInstance⟩` (private)
  - `OAI.Yamabe.Fredholm.DeterminantOrientation.signTorsor : Σ T : Type, Torsor ℤˣ T := ⟨ℤˣ, inferInstance⟩` (private)
  - `OAI.Yamabe.Manifolds.Density.Integral.selectDen` and `selectVolume`: choice of a reference
    density / measure with the spec "if one exists, this is one" (`Classical.epsilon_spec`)
  - `OAI.Yamabe.Cohomology.CochainComplex.representation : CohomologyModel X` (built by tactic)
- Metaprogramming: 10 files under `OAI/Yamabe/` define attributes, tactics or syntax (`dy`,
  `jet_goal`, `aosMode`, scoped environment extensions, a trace class). They run at compile time
  inside the sandbox; whatever terms they produce still go through the kernel, and the replay below
  re-checks every declaration.

## Statement reviews (two subagents; probes re-run by the main session)

Labels: PROVED-IN-LEAN (by a probe), READ-AND-COMPARED, SUSPECTED, RECALLED.

| Challenge | Verdict | Probe files (G9-H07, main-session re-run) |
|---|---|---|
| SmoothPoincare | FAITHFUL | `SmoothPoincareProbe.lean` (202 lines): exit 0 |
| CriticalPercolation | FAITHFUL | `CriticalPercolationProbe.lean` (249 lines): exit 0; `CriticalPercolationGraphProbe.lean` (171 lines): exit 0 |

All probes import only Mathlib, copy the challenge definitions under a new namespace, and contain no
`sorry`, `admit`, `native_decide` or `axiom` (grep).

### SmoothPoincare: what the statement says
- The body of `SmoothConjectureFor` is the same term, up to bound-variable names and universe-level
  normalisation, as a notation-free version written in the probe (`explicitBody`). Negative controls
  (ω in the hypothesis, `≃ₘ^0` in the conclusion, T2 dropped) are correctly told apart. PROVED-IN-LEAN.
- `𝓡 n` = `modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))` (no boundary); `≃ₕ` =
  `ContinuousMap.HomotopyEquiv`; `≃ₘ⟮𝓡 n, 𝓡 n⟯` = `Diffeomorph … ((⊤ : ℕ∞) : WithTop ℕ∞)`; `∞` is C^∞ in both
  places (not ω, not 0); `𝕊⁴` is the unit sphere in ℝ⁵. PROVED-IN-LEAN.
- `𝕊⁴` gets Mathlib's stereographic charted space (atlas `{stereographic' 4 v}`) and `IsManifold ∞` via
  `IsManifold.of_le le_top` from the analytic instance (both by `rfl`); `𝕊⁴` itself meets every hypothesis
  and `Nonempty (𝕊⁴ ≃ₘ⟮𝓡 4, 𝓡 4⟯ 𝕊⁴)` holds, so the conjecture is not false for lack of instances. PROVED-IN-LEAN.
- Any admissible M is nonempty and path-connected. PROVED-IN-LEAN. No second countability is assumed,
  but H₄(M; ℤ/2) ≠ 0 forces a connected Hausdorff 4-manifold to be compact (Hatcher 3.29, which needs no
  second countability), hence second countable: every admissible M is a closed smooth homotopy 4-sphere,
  so the statement is equivalent to "SPC4 is false". RECALLED (Mathlib has no manifold homology).
- `SmoothConjectureFor.{u} n ↔ ∀ M [TopologicalSpace M] [T2Space M], NonemptyDiffeomorphSphere M n`
  (Mathlib's predicate). PROVED-IN-LEAN. The challenge adds `[T2Space M]`, which Mathlib's predicate lacks;
  Formal Conjectures notes non-Hausdorff smooth manifolds homotopy equivalent to Sⁿ exist in every positive
  dimension, so the T2 hypothesis is necessary and makes the negation stronger. The definition and the
  theorem are word for word Formal Conjectures' `SmoothConjectureFor` / `smooth_dimension_four`
  (`statements_12_07/.lake/packages/formal_conjectures/FormalConjectures/Millennium/Poincare.lean:87–89,
  :121`; main session confirmed; that copy already tags the theorem "research solved" with a link to
  OpenAI's file). READ-AND-COMPARED.
- Docs page 381 claims exactly the negation that is formalised; the other papers' claims (infinitely
  many exotic spheres, the Yamabe value −8√2π, Khovanov detection, the connected-sum monoid) are not
  claimed as formalised. READ-AND-COMPARED.
- Universe: a Type-0 counterexample transfers to every universe through `ULift`, which is what the
  solution does. READ-AND-COMPARED.

### CriticalPercolation: what the statement says
- `law p = setBernoulli univ p` is the comap of `infinitePi (fun _ ↦ Ber(True, False, p))` along
  `Set E ≃ᵐ (E → Prop)`; the σ-algebra on `Set E` is the product σ-algebra; it is a probability measure for
  every E; one-bond law `law p {ω | e ∈ ω} = p`; bond indicators mutually independent. PROVED-IN-LEAN.
- Connected + locally finite ⇒ V and E countable (bonds, loops included, are counted by `LocallyFinite`),
  so `percolates` is measurable: no outer-measure effect can make p_c degenerate. `law 0 percolates = 0`,
  `law 1 percolates = 1`. PROVED-IN-LEAN.
- `criticalProbability` is the infimum on `[0,1]` (proved `IsGLB`, `sInf ∅ = 1`, equals the real infimum),
  word for word the paper's definition. `hpc` is necessary (the claim fails at p_c = 1). PROVED-IN-LEAN
  + READ-AND-COMPARED. p_c > 0 (so the conclusion is not trivial) is classical (p_c ≥ 1/(D−1)) and is
  proved in the solution closure (`Criticality/PositiveCritical.lean:59`); not re-proved in a probe.
- `Aut`, `QuasiTransitive`, `LocallyFinite`, connected, `[Infinite V]` are the standard multigraph notions;
  simple graphs embed (full graph, open graph and every graph automorphism transfer), and nearest-neighbour
  ℤ² meets all structural hypotheses. PROVED-IN-LEAN. That `hpc` holds for ℤ² (p_c = 1/2) is RECALLED.
- The statement is slightly more general than the usual one (loops and parallel bonds allowed); the
  simple-graph case is contained in it. Docs page 213's scope text matches; its page title leaves out
  "bond" and "p_c < 1". The ℤ³ bond and site claims are the separate `CriticalZ3` challenge (not reviewed).
- The solution's `OAI/Probability/CriticalPercolation/Model.lean` equals challenge lines 1–48 (main
  session `diff`: only the closing `end` lines differ); `Main.lean:190–195` restates the theorem.

### Comparator coverage note
Both comparator JSONs have `definition_names: []` although the theorem statements depend on definitions
declared in the challenge files (`SmoothConjectureFor`; `BondGraph`, `law`, `percolates`,
`criticalProbability`, …). My stand-in `tools/Compare.lean` compares the bodies of all definitions the
challenge declares (lines 146–148), whatever the JSON lists, so the comparison below covers them.
*Correction (2026-12-18):* `definition_names` in Comparator lists definition *holes* (sorried definitions the
solution must supply), not definitions to compare, so `[]` is correct here. Comparator itself compares every
constant reachable from the theorem statements by exact equality (`Comparator/Compare.lean`), so it covers
these definitions too.

## Machine checks

| Check | Result | Log |
|---|---|---|
| Sandboxed build (`G9-H03`, 4 targets) | exit 0 after 2,701 s, 12,168 jobs; memory peak 122 GB (incl. the probe checks run alongside; guard cap 200 GB) | `r4_build.log`, `r4_build_guard.log` |
| Warnings | only 2: `declaration uses sorry` at `ComparatorChallenges/SmoothPoincare.lean:42` and `ComparatorChallenges/CriticalPercolation.lean:52` (the challenge theorems) | `r4_build.log` |
| Compare (`G9-H05`, my stand-in for Comparator) | **MATCH 2/2**: solution statements identical to the challenges; SmoothPoincare: 1 challenge-declared definition compared + 69 Mathlib/Lean constants; CriticalPercolation: 15 challenge-declared + 62 Mathlib/Lean; 0 universe-name differences | `compare_r4.log` |
| Axiom audit (`tools/Audit.lean`, solution-only list, 3,243 modules) | 0 axioms declared, 0 unsafe; refers to `sorryAx` / `ofReduceBool` / `trustCompiler` / `reduceBool` / `reduceNat`: all false; outside axioms actually referred to: `propext`, `Classical.choice`, `Quot.sound` only; exported vs full data: 118,470 constants, 0 missing, 0 type differences, 0 value differences; 69 s | `audit_r4_nochallenge.log` |
| Kernel replay, "as compiled" (`tools/Replay2.lean` via `G9-H11_replay_watchdog.sh tools/r4_modules.txt tools/replay_r4 12 10 16 400 150`) | **3,245 / 3,245 ok**, 0 failed, 0 kicked by the watchdog, guard not tripped; one pass, 1,575 s. `ok.txt` equals the module list exactly. E.g. `OAI.Geometry.SmoothPoincare` (14 constants), `OAI.Yamabe.ExoticSphere` (11), `OAI.Probability.CriticalPercolation.Main` (1), `…Model` (43) | `replay_r4.log`, `tools/replay_r4/` |

The audit lists 12 opaque constants: the five from the static scan (`orient`, `signTorsor`, `selectDen`,
`selectVolume`, `representation`), the `irreducible_def` wrapper `…Density.wrapped…`, two private
tactic helpers in `SmoothVariants` (`withArgs`, `genHyps`), and four environment-extension handles
(`Jet.ext`, `Differentiate.ext`, and `ext` / `extProc` in `OAI.DifferentialTopology.Differential`). Opaque
constants have values and add no axioms. The "axiom (exported) / theorem (full)" pairings are the module
system hiding theorem bodies at the exported level, as in the earlier abc, ERH, JointDickman and VPVNP
audits; the auditor reads the full module data for the axiom list.


Compile times (`tools/r4_compile_times.txt`): the slowest module took 82 s, total 74,784 s of CPU-time
across jobs; no module needed separate heavy-module treatment in the replay.

## Assessment

- Both challenges pass every check available on this Mac: sandboxed build, statement comparison
  (MATCH 2/2, definition bodies included), axiom audit (standard three only, no `sorryAx`, no compiler
  trust), and an independent-process kernel replay of all 3,245 modules.
- Both statements are FAITHFUL. `¬ SmoothConjectureFor.{u} 4` is word for word Formal Conjectures'
  statement and is equivalent to "the smooth 4-D Poincaré conjecture is false" (compactness of any
  admissible M is a recalled topology fact, not formalised). `no_percolation_at_criticality` is the
  quasi-transitive θ(p_c) = 0 conjecture for bond percolation, slightly generalised to multigraphs.
- Route maps: `reports/gen9/G9-RT01_exotic_s4_proof_route.md` (exotic S⁴: X(3,4,0) from two torus
  surgeries; a Freedman-type recognition theorem proved in ~600 files; an SU(2)³ × U(1) monopole count of 2
  versus a Weitzenböck vanishing argument for the round metric) and
  `reports/gen9/G9-RT02_critical_percolation_route.md` (growth trichotomy; Hutchcroft-style exponential case,
  non-unimodular case, subexponential-superpolynomial case, and a formalised Gromov/Trofimov step feeding a
  virtually-nilpotent descent). Neither subagent found a soundness concern.
- Not a human-verified proof: the Lean S⁴ argument (gauge theory, comparison theorem, count) does not match
  any of OpenAI's papers, so the formal proof is the only complete account of that route.
- Trust is relative to the Lean kernel on macOS plus my replay tool. Comparator (Linux only) and an
  independent kernel (nanoda / lean4lean) have not been run.
