# Round 7 (R7): SubexponentialSAT, ErdosReciprocal, LocalSmoothing

Checked 2026-12-17 on macOS (arm64), Lean v4.34.1, Mathlib `d13f23b`, OpenAI repo HEAD `0a7d702`.
Same method as rounds 1–6 (see `../R6/REPORT.md`).

## Challenges

| Challenge | Family | Theorem(s) | Headline |
|---|---|---|---|
| `SubexponentialSAT` (220 lines) | 378 | `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.exact_count_and_sat` | #k-SAT in 2^{O(n(log log n)²/√log n)}·poly; the Exponential Time Hypothesis is false |
| `ErdosReciprocal` (36 lines) | 159 | `OAI.Erdos3.manuscriptReciprocalProgressionTheorem` | Erdős–Turán: Σ 1/a = ∞ ⇒ arbitrarily long arithmetic progressions |
| `LocalSmoothing` (143 lines) | 079 | `…LocalSmoothing.Comparator.euclidean_local_smoothing`, `bochner_riesz`, `spherical_restriction`, `kakeya_maximal`, `kakeya`, `stein_square` | local smoothing and its consequences in every dimension |

JSONs: `permitted_axioms` = propext, Quot.sound, Classical.choice. SubexponentialSAT and ErdosReciprocal set
`enable_nanoda: false`, `definition_names: []`; LocalSmoothing's JSON has neither field.

## Closure and static scan (`G9-H01_import_closure.py`)

- Closures: SubexponentialSAT 3,092 files (551k lines), ErdosReciprocal 4,775 (1.13M lines), LocalSmoothing
  2,262 (193k lines); 10,129 in all, pairwise disjoint, none already in `build_abc/`. All copied and verified
  byte-identical (0 mismatches). Outside the tree: Mathlib and Lean only. Lists: `tools/r7_files.txt`,
  `tools/r7_modules.txt` (10,129), `tools/r7_modules_nochallenge.txt` (10,126), `tools/r7_new_modules.txt`;
  per-challenge closures in `tools/r7_closures/`.
- Red-flag scan of all 10,129 files (comments stripped): `sorry` 8, all in the challenge files (LocalSmoothing
  6, the others 1); 0 `admit`, `axiom`, `native_decide`, `ofReduceBool`/`reduceBool`, `implemented_by`, `extern`,
  `unsafe`, `addDecl`, `addDeclWithoutChecking`, `Kernel.Environment`, `setEnv`, `modifyEnv`, `IO.FS`,
  `IO.getEnv`, `IO.Process`, `skipKernelTC`, `initialize`, `run_cmd`/`run_elab`/`#eval`, `elab`/`macro`/`syntax`,
  `set_option debug/kernel/bootstrap`, `decide +kernel`.
- 9 `opaque` declarations, all in SubexponentialSAT: six value-locking port lists
  (e.g. `lowerPortsWrapped : {ports : List (Fin 896) // ports = (List.finRange 48).map (Fin.castAdd 848)}`)
  and three opaque functions with bodies (`queryRecovery`, `rawRecovery`, `fixedRecovery`). (The audit finds a
  10th, the hidden wrapper of one `irreducible_def`, which this regex did not look for; see Machine checks.) The files named
  `NativeCode` / `NativeProgram` concern the "native" programs of the paper's own bit-machine model (ordinary
  Lean proofs about simulated machine traces), not Lean native code.

## Statement reviews (three subagents; probes re-run by the main session)

Labels: PROVED-IN-LEAN (probe), READ-AND-COMPARED, SUSPECTED, RECALLED.

### ErdosReciprocal — FAITHFUL (the full qualitative Erdős–Turán conjecture); the paper's quantitative bound is not certified

Statement (main session read all 36 lines): `∀ A : Set ℕ, ¬ Summable (reciprocalTerm A) → ∀ k, HasAP A k`,
with `reciprocalTerm A n = if n ∈ A then (n : ℝ)⁻¹ else 0` and
`HasAP A k := ∃ a d, 0 < d ∧ ∀ i < k, a + i·d ∈ A`. Qualitative, every length, no weakening.

| # | Point | Label |
|---|---|---|
| 1 | the hypothesis is equivalent to "partial sums of Σ_{a∈A} 1/a tend to +∞", and to non-summability over the subtype A; `tsum` is not used, so its junk value 0 cannot enter | PROVED-IN-LEAN |
| 2 | 0 ∈ A contributes 0 (real 0⁻¹ = 0); finite sets fail the hypothesis; ℕ and the primes satisfy it | PROVED-IN-LEAN |
| 3 | d > 0, so a witness gives k distinct elements of A; `¬ HasAP {m} 2` | PROVED-IN-LEAN |
| 4 | equivalent to the textbook form (A ⊆ positive integers, Σ_{a∈A} 1/a = ∞ ⇒ a, d > 0 with a + i·d ∈ A for i < k) | PROVED-IN-LEAN |
| 5 | implies that the primes contain arbitrarily long non-constant progressions (Green–Tao) | PROVED-IN-LEAN |
| 6 | matches `docs/159.md:9` and the paper's corollary "Divergent reciprocal sums" (`build/sections/00-introduction.tex:32–36`); `docs/159.md:11` says the paper's quantitative upper bound "is outside this statement" | READ-AND-COMPARED (main session read the docs lines) |
| 7 | the headline (`CONTENTS.md:3793`) and the paper's main theorem give r_k(N) ≤ C_k·N·exp(−c_k(log N)^{ε_k}); no challenge certifies that. The solution internally proves only `extremalNumber k N ≤ C·N·exp(−c·(log log N)^{1+η})` (`Progressions/Model.lean:31–38`), which suffices for the reciprocal-sum consequence via dyadic summation (`Results/Reciprocal.lean:66–90`) | READ-AND-COMPARED |
| 8 | the solution's `HasAP`, `reciprocalTerm`, `ReciprocalProgressionTheorem` are textually identical to the challenge's | READ-AND-COMPARED |
| 9 | context: Erdős problem #3 is open; known cases are k = 3 (Bloom–Sisask) and the primes (Green–Tao); the best published k-AP density bounds (Leng–Sah–Sawhney, exp(−(log log N)^{c_k}) with c_k < 1) fall short of what this needs, and even the solution's internal (log log N)^{1+η} bound goes beyond them | RECALLED |

Probe `ErdosProbe1.lean` (challenge lines 7–25 verbatim; 11 lemmas). Main-session re-run: **G9-H07 exit 0**,
every lemma `[propext, Classical.choice, Quot.sound]`.

### SubexponentialSAT — FAITHFUL to docs and to "ETH is false"; narrower than the paper's Theorem 1.1 (documented)

Statement (`SubexponentialSAT.lean:194–218`, main session read lines 128–140 and 192–218): for every k ≥ 2
there are one machine, a count tape, an answer tape and constants C, A, S > 0, d, e > 0, fixed before n and F,
such that for every n and every CNF F over `Fin n` with all clauses of width ≤ k, the machine started on
`encodeCNF F` halts after `time` steps with the count tape holding `count F` (the number of satisfying
assignments of all n declared variables) in little-endian binary, the answer `0 < count F`,
time ≤ C·(L+1)^d·2^{A·s(n)} with L = `formulaBitLength F` and s(n) = n·(ln ln(n+16))²/√ln(n+16), and at every
prefix of the run at most S·(L+1)^e visited cells in total.

| # | Point | Label |
|---|---|---|
| 1 | machine model: finitely many tapes and states, alphabet `Option Bool` (blank, 0, 1); each step reads the scanned tape and does at most one move or one write on it; deterministic; `time` is exactly the halting time; no registers, unit-cost arithmetic, oracles or nondeterminism | PROVED-IN-LEAN (step lemmas) + READ |
| 2 | uniform: one machine per k, chosen before n and F; constants depend only on k | READ-AND-COMPARED |
| 3 | count semantics: (x0∨x1) on 2 variables → 3; adding ¬x0 → 1; the empty clause → 0; the empty CNF on 3 variables → 8; `countWord 6 = [0,1,1]` | PROVED-IN-LEAN |
| 4 | s(n)/n → 0, and for every A, ε > 0 eventually A·s(n) ≤ εn: the bound is 2^{o(n)}·poly | PROVED-IN-LEAN |
| 5 | n + 1 ≤ L ≤ n + 2 + m(8kn + 4k + 4); clauses are distinct `Finset`s, so m ≤ (2n+1)^k and (L+1)^d is poly(n) for fixed k | PROVED-IN-LEAN (L bounds); m bound hand-derived |
| 6 | correctness is required only on canonical encodings of width-≤ k formulas (a promise problem); canonicalising is polynomial | READ; RECALLED |
| 7 | matches `docs/378.md` word for word; the paper's Theorem 1.1 has the sharper exponents n·log log n/√log n (and n/√log n for m ≤ Dn), which the docs say are not formalised; the headline's E^NP circuit lower bound is not formalised | READ-AND-COMPARED |
| 8 | "SqrtLogSpace" names the time-scale family plus a **polynomial** visited-space bound, not a √log space claim | READ-AND-COMPARED |

**Asymptotic only (main session recomputed, `python3`).** s(n)/n = (ln t)²/√t with t = ln(n+16). It first
reaches 1 at n ≈ 49, peaks at 2.17 at ln(n+16) = e⁴ (n ≈ 10^23.7), and falls below 1 only for n > 10^2390
(below 0.5 for n > 10^25110, below 0.1 for n > 10^(2.6·10⁶)). So for every n up to about 10^2390 the Lean time
bound is weaker than brute force; with A existential the statement says nothing about any feasible n. ETH is an
asymptotic statement, so the refutation is unaffected, but the formal result has no practical content. (The
paper's sharper n·log log n/√log n form has ratio (ln t)/√t ≤ 2/e ≈ 0.74 < 1 everywhere.)

Probes: `SATProbe1.lean` (machine model, small instances), `SATProbe2.lean` (runtime scale),
`SATProbe3.lean` (encoding length). Main-session re-run: all three **G9-H07 exit 0**; 24 lemmas, each
depending on at most `[propext, Classical.choice, Quot.sound]` (`trace_le_of_stuck` on none).

### LocalSmoothing — all six FAITHFUL to the paper and to `docs/079.md`; narrower than the CONTENTS headline

Main session read the six statements (`LocalSmoothing.lean:82–141`). All quantify over every n ≥ 2 and the full
conjectured strict ranges, with ∃ C chosen before f (and before R, δ), and with `MemLp` conjuncts so that no
norm can be ⊤.

| Theorem | Statement | Paper |
|---|---|---|
| `euclidean_local_smoothing` | ∀ p ≥ 2, ε > 0 (or p = 2, ε = 0), ∃ C, ∀ Schwartz f: ‖e^{−it√−Δ}f‖_{L^p(ℝⁿ×[1,2])} ≤ C‖J^s f‖_p with s = max(0, (n−1)/2 − n/p) + ε (Sogge's conjectured order) | Thm 1.1 |
| `bochner_riesz` | ∀ p ∈ [1, ∞], δ > max(n\|1/p − 1/2\| − 1/2, 0), ∃ C, ∀ R > 0, Schwartz f: ‖B^δ_R f‖_p ≤ C‖f‖_p | Thm 4.1 (uniform bound) |
| `spherical_restriction` | ∀ 1 < a ≤ ∞, b > 2n/(n−1), b > (n+1)/(n−1)·a′, ∃ C, ∀ g ∈ L^a(σ): ‖(g dσ)^∨‖_b ≤ C‖g‖_{L^a(σ)} (open range; Stein–Tomas line excluded) | global extension corollary |
| `kakeya_maximal` | ∀ ε > 0 ∃ C, ∀ δ ∈ (0,1], f ∈ Lⁿ: ‖K_δ f‖_{Lⁿ(σ)} ≤ C δ^{−ε}‖f‖_n | Kakeya section |
| `kakeya` | every F ⊆ ℝⁿ containing a unit segment in every direction has `dimH F = n` (no measurability assumed) | Kakeya section |
| `stein_square` | ∀ p ≥ 2, α > max(1/2, n(1/2 − 1/p)), ∃ C, ∀ Schwartz f: ‖G_α f‖_p ≤ C‖f‖_p | Stein square-function theorem |

| # | Point | Label |
|---|---|---|
| 1 | the challenge's Fourier transform is Mathlib's 𝓕 rescaled (`angularFourier f ξ = 𝓕 f(ξ/2π)`); `halfWaveIntegral 0 f = f`, `besselPotential 0 f = f`; the half-wave and Bochner–Riesz integrands are integrable for Schwartz f, so no junk 0 | PROVED-IN-LEAN |
| 2 | σ(univ) = n·vol(B₁) ∈ (0, ∞), σ lives on the sphere; the extension of 1 at 0 is σ(univ) ≠ 0 | PROVED-IN-LEAN |
| 3 | tube volume positive and finite; K_δ(1_tube) ≥ 1 at its direction | PROVED-IN-LEAN |
| 4 | `IsKakeyaSet` holds for the closed unit ball (with dimH = n) and fails for ∅ | PROVED-IN-LEAN |
| 5 | exponent arithmetic: (n−1)/2 − n/p = (n−1)(1/2 − 1/p) − 1/p; Bochner–Riesz threshold (n−1)/2 at p = 1, ∞ and 0 at p = 2; a′(2) = 2, a′(∞) = 1; Stein threshold = 1/2 + s₊(p) | PROVED-IN-LEAN |
| 6 | in `stein_square`, `deriv` of r ↦ B^α_r f(x) should be a genuine derivative (not junk 0); the solution has `hasDerivAt_bochnerRiesz_radius` | SUSPECTED (not proved in a probe); solution READ |
| 7 | not formalised although the headline claims them: maximal Bochner–Riesz and a.e. convergence, restriction for the paraboloid and cone, Schrödinger local smoothing, Nikodym maximal, the critical [log N]^{2/p} estimate, sharpness, the b = ∞ extension estimate, the 3-D logarithmic tube bound | READ-AND-COMPARED |
| 8 | context: for n = 2 these are classical (Guth–Wang–Zhang for local smoothing; Carleson–Sjölin, Fefferman, Córdoba); for n ≥ 3 all six were open before these preprints, except the Kakeya set conjecture in ℝ³ (Wang–Zahl 2025) | RECALLED |

Probes: `LSProbe1.lean` (15 lemmas), `LSProbe2.lean` (7 lemmas). Main-session re-run: both **G9-H07 exit 0**,
every lemma `[propext, Classical.choice, Quot.sound]`.

## Machine checks

| Check | Result | Log |
|---|---|---|
| Sandboxed build (`G9-H03`, 6 targets: 3 solutions + 3 challenges) | exit 0 after 21,661 s (6.0 h), 19,052 jobs; memory peak 112 GB (guard cap 200 GB, incl. the probe checks run alongside) | `r7_build.log`, `r7_build_guard.log` |
| Warnings and messages | only 8 warnings, all `declaration uses sorry` on the challenge theorems (LocalSmoothing 6, SubexponentialSAT 1, ErdosReciprocal 1); 0 errors, no other warnings; 19 info messages from 8 SAT modules, all `#print axioms` output listing exactly `[propext, Classical.choice, Quot.sound]` | `r7_build.log` |
| Compare (`G9-H05`, my stand-in for Comparator) | **MATCH 3/3** (8 theorems, each statement identical to the challenge); challenge-declared definitions compared: SubexponentialSAT 68, ErdosReciprocal 3, LocalSmoothing 19 (its JSON has no `definition_names` field, which is correct: that field lists definition *holes*, and there are none); 0 universe-name differences | `compare_r7.log` |
| Axiom audit (`tools/AuditAllOpaques.lean`, solution-only list, 10,126 modules) | 158,319 theorems, 77,118 definitions; 0 axioms declared, 0 unsafe; refers to `sorryAx` / `ofReduceBool` / `trustCompiler` / `reduceBool` / `reduceNat`: all false; outside axioms referred to directly: `propext`, `Classical.choice` only (`Quot.sound` is reached only through Mathlib, as always); 16,903 outside constants, all found in Mathlib/Lean; no module has separate exported and private parts, so there was nothing to compare there; 3 min 38 s | `audit_r7_nochallenge.log` |
| Opaque constants | 10, all in SubexponentialSAT: the 9 of the static scan (the 6 port-list wrappers `lowPortsWrapped`, `leafPortsWrapped`, `cleanupPortsWrapped`, `workPortsData`, `lowerPortsWrapped`, `upperPortsWrapped`, which lock list values, and the subtype-valued `queryRecovery`, `rawRecovery`, `fixedRecovery` defined `:= by …`) plus the hidden wrapper of `irreducible_def coefficientExponent : ℕ := 2199` (`NodeTimeTotal.lean:16`; my static regex looked for `opaque` only). No `implemented_by` or `extern` in the three trees, so no opaque value can be replaced by compiled code | `audit_r7_nochallenge.log` |
| Kernel replay, "as compiled" (`tools/Replay2.lean`, `G9-H11_replay_watchdog.sh`) | **10,129 / 10,129 modules ok** (the whole closure, all new, incl. the 3 challenge files), 0 failed, 0 kicked, guard never tripped: the 10,119 modules that compiled in < 120 s (12 procs × 16 GB, idle 400 s) in 11,037 s, slowest `SqrtLogSpace.HighQueryTraversal` 61 s; the 10 that took ≥ 120 s separately (4 procs × 48 GB, idle 3,600 s) in 121 s, slowest `PDE.Elliptic.Boundary.Fourth.CompositionHolder` 80 s. Merged list `tools/r7_replayed_ok.txt` equals `tools/r7_new_modules.txt` | `replay_r7.log`, `replay_r7_heavy.log`, `tools/replay_r7*/` |

Compile times (`tools/r7_compile_times.txt`, all 10,129 modules timed from `r7_build.log`, 550,189 s of compile
in total): slowest `Progressions.Dynamics.AllocatedFixedPathSlicedNativeAmbientComparison` 153 s; 10 modules
≥ 120 s (six Progressions, two SAT `SqrtLogSpace`, two elliptic-PDE files from the LocalSmoothing tree).

## Assessment

- All three challenges pass every check available on this Mac: sandboxed build, statement comparison
  (MATCH 3/3, 90 challenge-declared definitions compared), axiom audit (`propext` and `Classical.choice` used
  directly; no `sorryAx`, no compiler trust; 10 opaque constants, none replaceable by compiled code), and an
  independent-process kernel replay of all 10,129 modules of the closures. With R7, **68 of 456** challenges are
  checked.
- **What is claimed, if the Lean is right.** These are some of the most far-reaching statements in the bank:
  - the full qualitative Erdős–Turán conjecture on reciprocal sums (Erdős problem #3);
  - a uniform deterministic multitape algorithm for exact #SAT on k-CNF in time poly(L)·2^{A·s(n)} with
    s(n) = o(n) and polynomial space, hence ETH is false;
  - for every dimension n ≥ 2, over the full conjectured ranges: Sogge's local smoothing, Bochner–Riesz,
    sphere restriction, the Kakeya maximal δ^{−ε} bound, Kakeya sets of full Hausdorff dimension, and Stein's
    square-function bound.

  The statements were read clause by clause against the papers and docs (above). The ~1.87 M lines of proof
  (551k + 1.13M + 193k) have not been read by a person.
- **Narrower than advertised, all documented in the repository's own docs:**
  - ErdosReciprocal certifies only the qualitative statement, not the paper's r_k(N) density bound.
  - SubexponentialSAT formalises a weaker exponent than the paper's Theorem 1.1, and the E^NP circuit
    lower bound is not formalised.
  - LocalSmoothing omits eight headline consequences (maximal Bochner–Riesz, paraboloid and cone restriction,
    Schrödinger smoothing, Nikodym, the critical estimate, sharpness, the b = ∞ extension, the 3-D log bound).
- **The SAT bound is purely asymptotic.** Its runtime scale beats brute force only for n > 10^2390
  (main-session computation). The formal statement still refutes ETH, which is itself asymptotic, but it
  gives no speed-up at any size that could ever be run.
- **Correction (2026-12-18, after reading Comparator's source `Comparator/Compare.lean`):** an earlier draft
  said these JSONs give Comparator's definition check nothing to compare. That was wrong. In Comparator
  `definition_names` lists definition *holes* (sorried definitions the solution fills in), so `[]` is right
  here. Comparator compares every constant reachable from the theorem statements, the challenge's own
  definitions and the Mathlib ones alike, by exact `ConstantInfo` equality (universe-parameter names included).
  My tool compares the challenge-declared ones up to universe-parameter renaming, and checks only that Mathlib
  constants come from the same module. Two JSONs set `enable_nanoda: false`; LocalSmoothing leaves it unset.
- One point is SUSPECTED rather than proved: `stein_square` uses `deriv` of the Bochner–Riesz family in its
  radius. The solution proves `hasDerivAt_bochnerRiesz_radius`, so the derivative should be genuine, not a
  junk 0, but no probe proves that from the challenge side.
- Not human-verified mathematics. Trust is relative to the Lean kernel on macOS plus my replay tool.
  Comparator (Linux only) and an independent kernel (nanoda / lean4lean) have not been run.
