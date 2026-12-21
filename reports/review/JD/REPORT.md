# Check of the OpenAI challenge JointDickman

Date: 2026-12-14. Repository `github.com/openai/math` at `0a7d702`, local clone (data only). Build folder `build_abc/` with my own `lakefile.toml`. Lean v4.34.1, Mathlib `d13f23b`.
Why this one: it is the third of the remaining number-theory challenges chosen as bearing on the abc work (weaker link: smooth numbers and consecutive integers; no abc, Vojta or tensor module in its closure).
Paper: `repo/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/`.

## Results

| Check | Result |
|---|---|
| Challenge theorems | `OAI.JointDickmanPaper.joint_law`, `increasing_order`, `decreasing_order` |
| Solution module | `OAI.NumberTheory.JointDickman.PaperMain` |
| Import closure (in-tree) | 1,837 files, 223,411 lines: OAI 1,792 (JointDickman 1,456, TwoPointCorrelations 216, Jacobsthal 61, PrimeGaps 43, EgyptianFractions 16), PrimeNumberTheoremAnd 28, StrongPNT 7, LeanArchitect 9, challenge 1. Outside the tree: Mathlib, Batteries (2 imports), Lean |
| Red-flag text scan | `sorry` 3, all in the challenge file (expected). axiom / native_decide / reduceBool / implemented_by / extern: 0. `unsafe` 1 and `initialize` 7, all in LeanArchitect (see below) |
| Sandboxed build | exit 0. First run 1,650 s, failed only at `Architect.CollectUsed` (see below); after the fix, incremental re-run 189 s, exit 0. Only warnings in all 1,837 files: the 3 challenge `sorry`s. Memory peak 45 GB (guard limit 200 GB, never tripped) |
| Statement comparison (`G9-H05`) | MATCH: all 3 theorems identical, 8 challenge constants and 77 Mathlib/Lean constants compared, 0 universe-name differences |
| Own phrasing derived from the theorems, axioms pinned | PASS (`Check/JdClosed.lean`, theorem `G9JDStmt.jd_closed`) |
| Non-vacuity / sanity (Mathlib only) | PASS (`Check/JdStatementOnly.lean`) |
| Axiom audit of compiled modules (`tools/Audit.lean`) | 1,836 modules (closure minus the challenge), 18,547 theorems, 2,552 definitions; 0 axioms declared; outside axioms referred to: only `propext`, `Classical.choice`; no `sorryAx`, `reduceBool`, `reduceNat`, `trustCompiler`. 1 unsafe and 9 opaque constants, all tooling (below) |
| Kernel replay, as compiled (`G9-H11`: 16 procs × 16 GB, 200 GB guard) | 1,839/1,839 modules ok (closure + challenge + 2 check files), 21,228 declarations, 2,245 s, nothing kicked, guard never tripped |
| Paper statement vs Lean | `joint_law` = Theorem `thm:main` (sections/introduction.tex L19–29) verbatim: real X, ordinary counting over 2 ≤ n ≤ X, thresholds n^a and n^b. The two order laws are Corollary `cor:comparison` and its mirror |

Logs: `jd_build.log` (first run), `jd_build2.log` (re-run), `jd_build_guard.log`, `jd_build2_guard.log`, `jd_check.log`, `audit_jd.log`; module lists `tools/jd_files.txt`, `tools/jd_modules.txt`, `tools/jd_replay_modules.txt`; replay in `tools/replay_jd/`.

## Statement
`joint_law`: for 0 < a, b < 1, (1/X)·#{2 ≤ n ≤ X : P⁺(n) ≤ n^a, P⁺(n+1) ≤ n^b} → ρ(1/a)ρ(1/b) as real X → ∞. `increasing_order` / `decreasing_order`: P⁺(n) < P⁺(n+1), resp. P⁺(n+1) < P⁺(n), has natural density 1/2.
- P⁺ is Mathlib's `Nat.maxPrimeFac` (genuine: `Mathlib/Data/Nat/MaxPrimeFac.lean`).
- ρ is defined in the challenge as `delay (-1)`, the stepwise iteration of 1 − ∫₁ᵘ f(t−1)/max(1,t) dt. I derived by hand that it equals Dickman's ρ on [0, ∞). The own-phrasing file now proves this in Lean: OAI's `rho` satisfies my `DickmanLike` characterization, and any two `DickmanLike` functions agree on [0, ∞).
- `realDensity` divides the count over [2, ⌊X⌋] by the real X. This is the ordinary natural density, not a logarithmic one.
- Context (RECALLED, not checked here): the order statement is the Erdős–Turán / Erdős–Pomerance comparison conjecture. As far as I remember, only the logarithmic-density version was previously known (Teräväinen). The natural-density version claimed here would be new.

## My own phrasing
Written by a subagent to my specification. I re-ran both files with `G9-H07`: lean exit 0, no output, about 4 s each. Text scan: no sorry, admit, axiom, native_decide, implemented_by, extern, unsafe or set_option. The definitions in the two files are identical; diff shows only a section heading. Both files also compile under lake (`jd_check.log`, no warnings).
- `Check/JdStatementOnly.lean` (Mathlib only):
  - Definitions:
    - `gpf n := n.primeFactors.sup id` (own definition of the largest prime factor; it differs from Mathlib's `maxPrimeFac` only at n = 1, outside the counted range n ≥ 2);
    - `DickmanLike f` := continuous on [0, ∞), f = 1 on [0, 1], and f u = 1 − ∫₁ᵘ f(t−1)/t dt for u ≥ 1;
    - `Statement` := the joint law for every `DickmanLike` f, plus both order densities 1/2, counted over n ∈ [2, N] with natural-number N.
  - Sanity theorems: `DickmanLike f → f u = 1 − log u` on [1, 2]; `gpf 0 = gpf 1 = 0`; `gpf 12 = 3`; `gpf p = p` for prime p.
- `Check/JdClosed.lean`:
  - `jd_closed : Statement`, obtained from OAI's three theorems through these bridges:
    - `gpf = maxPrimeFac` for n ≥ 2;
    - OAI's `rho` is `DickmanLike` (using OAI's own `rho_continuous`, `rho_initial`, `rho_integral` from `Jacobsthal/Renewal/DickmanFiniteDecay.lean`), which also shows the first conjunct is not vacuous;
    - uniqueness of `DickmanLike` functions on [0, ∞) (induction on ⌈u⌉, using only the initial values and the integral equation);
    - `realDensity` at natural X equals count/N;
    - the real-X limit restricted to natural X.
  - Pinned with `#guard_msgs` to `[propext, Classical.choice, Quot.sound]`.
  - Negative control: the same file with the pin changed to `[propext]` fails at the `#guard_msgs` line, lean exit 1. The pin is effective.

## LeanArchitect and the one build fix
- Four upstream PrimeNumberTheoremAnd files in the closure (`PerronFormula`, `Rectangle`, `ResidueCalcOnRectangles`, `ZetaBounds`) `import Architect`, i.e. LeanArchitect @ `468e8f58` (tarball sha256 `df59cf45…`, in `../deps/architect/`). LeanArchitect records `@[blueprint]` metadata in environment extensions.
- **The build failure and fix.** My lakefile sets `autoImplicit = false` package-wide; this is stricter than upstream for LeanArchitect and StrongPNT. Under it, `Architect/CollectUsed.lean` (L57, a monad-generic helper with an implicitly bound `m`) failed. LeanArchitect's own lakefile sets no options, so it builds with Lean's default `true`. I gave the `Architect` library alone `leanOptions = { autoImplicit = true }`. This does not loosen the check: auto-bound implicits only add binders during elaboration, every declaration is still kernel-checked, and Architect contains no mathematics. PrimeNumberTheoremAnd (upstream also `false`), StrongPNT (OpenAI's patch drops its strict options; mine keeps them) and all OAI files compiled under `autoImplicit = false`.
- **Tooling code noted in the scan.**
  - `Architect/Load.lean` has `unsafe Lean.enableInitializersExecution` and a CoreM config that sets `debug.skipKernelTC true`. Both are inside `envOfImports` / `runEnvOfImports`, copied from doc-gen4. Only the `extract_blueprint` executable calls them; that executable is not built here, and nothing in the library calls them.
  - The `initialize` blocks register trace classes, an attribute and environment extensions.
  - None of this runs kernel-relevant code during the build. The kernel replay re-checks every declaration independently in any case.
- **Audit note.** My first audit invocation passed the 28 PrimeNumberTheoremAnd module names as a single shell word (zsh does not split unquoted variables). `String.toName` produced the empty name, so that run audited all 33,562 modules on the search path. Its log is kept as `audit_jd_wide_invocation_error.log`. The corrected run (`audit_jd.log`) passes each name separately and audits exactly the 1,836 closure modules.
