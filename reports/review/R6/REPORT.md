# Round 6 (R6): twelve challenges that extend checked proofs or carry a red flag, plus a bank-wide metaprogramming read

Checked 2026-12-17 on macOS (arm64), Lean v4.34.1, Mathlib `d13f23b`, OpenAI repo HEAD `0a7d702`.
Same method as rounds 1–5 (see `../R5/REPORT.md`).

## Challenges

| Challenge | Family | Theorem(s) | Why in this round |
|---|---|---|---|
| `HoneycombBridgeMassSupport` | 237 | `OAI.CriticalHoneycomb.finiteBridgeMassEstimate` | challenge docstring (line 71): "Trusted reference hole only; missing necessary main obligation" |
| `BenjaminiSchramm` | 214 | `…BenjaminiSchramm.full_main`, `cayley_main`, `critical_laws` | p_c < p_u; closure contains CriticalPercolation (R4) |
| `CayleyPercolation` | 214 | `OAI.Percolation.arbitrary_cayley` | same family |
| `YamabeFamily` | 381 | `OAI.Yamabe.family` | closure contains SmoothPoincare (R4); linked from no docs page |
| `KaplanskyFinitelyPresented` | 197 | `OAI.KaplanskyCounterexample.finitelyPresented_counterexample` | rest of family 197 (R3 checked KaplanskyDirectFiniteness) |
| `OddKaplansky` | 197 | `OAI.OddKaplansky.main_theorem` | same |
| `GroupRingDeterminant` | 197 | `OAI.GroupRingDeterminant.main` | same |
| `ListHadwiger` | 157 | `OAI.LinearListHadwiger.main_theorem` | rest of family 157 (R3 checked HadwigerCounterexample) |
| `OptimalMaxCut` | 102 | `OAI.OptimalMaxCut.main` | consequences of UniqueGamesTheorem (R3) |
| `VertexCover` | 102 | `OAI.VertexCover.explicit_cover_gap`, `every_fixed_factor_below_two` | same |
| `MinUncut` | 102 | `OAI.MinUncut.main` | same |
| `DirectedFeedback` | 102 | `OAI.DirectedFeedback.main` | same |

All twelve JSONs: `permitted_axioms` = propext, Quot.sound, Classical.choice; `enable_nanoda: false`;
`definition_names: []`.

## Closure and static scan (`G9-H01_import_closure.py`)

- Union of the twelve closures: 5,408 in-tree files. 3,365 were already in `build_abc/` from earlier rounds
  and are byte-identical to the clone; 2,043 are new, copied and verified byte-identical (0 mismatches).
  Outside the tree: Mathlib, Lean and Std only. Lists: `tools/r6_files.txt`, `tools/r6_new_files.txt`,
  `tools/r6_modules.txt` (5,408), `tools/r6_modules_nochallenge.txt` (5,396); per-challenge closures and
  scan output in `tools/r6_closures/`.
- Closure sizes: YamabeFamily 2,688; BenjaminiSchramm 971; MinUncut 376; OptimalMaxCut 373; VertexCover
  352; DirectedFeedback 225; GroupRingDeterminant 156; OddKaplansky 139; KaplanskyFinitelyPresented 127;
  HoneycombBridgeMassSupport 99; CayleyPercolation 79; ListHadwiger 54.
- Red-flag scan of the 2,043 new files (comments stripped): `sorry` 15, all in the twelve challenge files
  (BenjaminiSchramm 3, VertexCover 2, the others 1); 0 `axiom`, `native_decide`, `ofReduceBool`,
  `implemented_by`, `extern`, `unsafe`, `addDecl`, `addDeclWithoutChecking`, `Kernel.Environment`, `setEnv`,
  `IO.FS`, `IO.getEnv`, `IO.Process`, `skipKernelTC`, `initialize`, `set_option debug/kernel/bootstrap`.
  `modifyEnv`: 5, all `run_elab Lean.modifyEnv fun environment => Lean.Meta.auxLemmasExt.setState environment {}`
  in the BenjaminiSchramm challenge file. 14 `opaque` declarations, all of the value-locking form
  (`opaque lockedNat (n) : {m // m = n} := ⟨n, rfl⟩`, `fixedWalkParameter : {n // n = 2 * …}`,
  `degreeData : {n // sizeFactor ≤ 2 ^ n}`, `binomWrapped`/`pWrapped : Subtype (Eq …)`), which stop the
  kernel from unfolding large constants; each has a value. 2 `syntax`/`macro` lines (MinUncut's `comp_arith`
  tactic). The files shared with earlier rounds were scanned then.

## Bank-wide read: metaprogramming in the challenge files themselves

Scope: all 715 `.lean` files under `repo/lean/ComparatorChallenges/` (the 455 challenge files plus
subfolders), comments stripped, looking for `run_cmd`, `run_elab`, `run_meta`, `#eval`, `#exit`,
`initialize`, `macro(_rules)`, `elab(_rules)`, `syntax`, `declare_syntax_cat`. My earlier pattern missed
`run_elab`; this one does not.

24 files match. Grouped by identical block (continuation lines included), there are only four constructs:

| Construct | Occurrences | Files | What it does |
|---|---|---|---|
| `run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}` (and the `run_elab … environment` and `auxLemmasExt.modifyState env fun _ => {}` spellings) | 67 + 6 + 2 + 1 | 21 files, e.g. BoltzmannNonuniqueness, CoordinateTrace, CylinderCovering, DefocusingNLS, EinsteinFour, InvariantIsing, IrrationalRotation, KadisonSimilarity, KMedianRefinedRecovery, LaughlinFock, MultitapeWeakETH, ProductBrown, StandardMapComponents/Lyapunov, WeightedSweepMoments, BenjaminiSchramm, and the four checked in round 1 | empties the elaborator's cache of auto-generated auxiliary lemmas, so `_auxLemma` names come out the same in challenge and solution builds |
| the same reset plus a reset of the private match-compiler cache (`Lean.Meta.Match.matcherExt`, reached through `mkPrivateNameCore`), issued via a nested `run_cmd` | 9 | ThorpRemaining, ThorpRouting | the same for generated `match_` helpers |
| `local macro:max "𝕊" noWs n:superscript(term) : term => \`(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)` | 2 | SmoothPoincare, SmoothPoincareClearing | sphere notation, reviewed in R4 |

None of these adds or changes a declaration; they only clear caches. Every declaration still goes through the
kernel, and Comparator-style checking compares elaborated statements, so a cache reset cannot make a false
statement pass. It can at most change which auxiliary names are generated. Verdict: benign, bank-wide.

Also counted (statement-meaning, not soundness): 66 challenge files adjust instances locally
(`attribute [local instance]`, `attribute [-instance]`), 24 declare notation, 4 use `set_option`
(beyond the `backward.*` compatibility options), 2 use `export`/`unif_hint`, 1 uses `default_instance`/instance
priority. These matter only to a human reading a statement and are covered by each challenge's own fidelity
review.

## Statement reviews (five subagents; probes re-run by the main session)

Labels: PROVED-IN-LEAN (probe), READ-AND-COMPARED, SUSPECTED, RECALLED. Probe files are in this folder,
Mathlib only, no `sorry` / `axiom` / `native_decide`; each re-run by me with `G9-H07`.

### YamabeFamily — NARROWER THAN HEADLINE (no defect found)

Statement (`YamabeFamily.lean:117–130`): ∃ c > 0 and X : ℕ → Type with C^∞ manifold structures over ℝ⁴
and Borel σ-algebras such that each X i is an exotic S⁴ (homeomorphic to the unit sphere in ℝ⁵, not
C^∞-diffeomorphic to it) satisfying `YamabeBounds (X i) c`: every smooth metric has a unique volume measure
and ‖R⁻‖₂ ≥ c, and −8√2π ≤ Y(X i) ≤ −c; and X i, X j are not diffeomorphic for i ≠ j (unoriented).

Against the sources (main session read both): the family-381 headline (`CONTENTS.md`, family 381) and the
paper *Polynomial monopole degrees and infinitely many exotic four-spheres*, Theorem `D:main`
(`build/D-intro.tex:32–43`), claim Y(X) ≤ −8√2π and ‖R_g⁻‖₂ ≥ 8√2π for every metric, for infinitely many
pairwise non-diffeomorphic smoothings, and the same for the spin of L(n,1). The Lean has only "some c > 0" in
both upper bounds and omits the lens-space clause; it adds a per-member lower bound −8√2π ≤ Y, which the
subagent reports paper D does not claim for its own family (`D-thm.tex:156–160`, READ by subagent) and which the
Lean obtains for a different, Lean-only family of fillings (`Surgery.filling`), with the bound from the
*exact Yamabe invariant* paper's construction. So the statement is not a transcription of any one theorem.
Anyone citing it for the constant 8√2π would be overclaiming.

| # | Point | Label |
|---|---|---|
| 1 | `≃ₘ⟮𝓡 4, 𝓡 4⟯` is Mathlib's C^∞ `Diffeomorph`; `ExoticFourSphere` unfolds by `Iff.rfl` | PROVED-IN-LEAN |
| 2 | `Sphere4` is definitionally SmoothPoincare's `𝕊⁴` with the standard instances | PROVED-IN-LEAN |
| 3 | the standard sphere, and anything diffeomorphic to it, is not "exotic" (predicate not trivial) | PROVED-IN-LEAN |
| 4 | any `ExoticFourSphere` refutes `SmoothConjectureFor.{0} 4`: the family statement implies the SmoothPoincare challenge at universe 0 | PROVED-IN-LEAN |
| 5 | the bounds force c ≤ 8√2π and a finite Y; R⁻ has positive L² norm for every metric; the Yamabe infimum ranges over a nonempty set (u = 1) | PROVED-IN-LEAN |
| 6 | the coordinate curvature formulas have the right signs and normalisation: for h = e^{y₀²}·δ the challenge's Christoffel/Ricci/contraction give R = −6(1+y₀²)e^{−y₀²}, the textbook conformal-change value | PROVED-IN-LEAN |
| 7 | Yamabe quotient constants (6, L⁴, square root) match the paper for n = 4 | READ-AND-COMPARED |
| 8 | solution definitions identical to the challenge's apart from docstrings and namespaces | READ-AND-COMPARED (subagent diff) |
| 9 | the solution's c is `scalarGap` = 4·a·√24·π with a chosen by `Classical.epsilon`; no specific value is proved | READ-AND-COMPARED; value SUSPECTED |

Probes: `YamabeProbe1.lean` (challenge lines 12–115 verbatim plus SmoothPoincare's `SmoothConjectureFor`;
12 lemmas) and `YamabeProbe2.lean` (curvature formulas; 3 lemmas). Main-session re-run: both
**G9-H07 exit 0**, every lemma `[propext, Classical.choice, Quot.sound]` (Probe2 has only linter warnings).
`lean/docs/381.md` does not link this challenge; `formalization.yaml:2292–2294` registers it.

### HoneycombBridgeMassSupport — statement FAITHFUL to its target, NARROWER THAN THE FAMILY HEADLINE; docstring STALE

Statement: ∃ c, C > 0 with c(1+h)^{−1/4} ≤ B_h ≤ C(1+h)^{−1/4} for every h ≥ 0, where B_h = `bridgeMass h` is
the ENNReal sum, over self-avoiding paths in the height-h strip of the honeycomb lattice from the fixed bottom
port `up 0 0` to any top cell, of κ^(cells visited) with κ = 1/√(2+√2) (critical fugacity); B_0 = 1.

**The "Trusted reference hole" docstring (line 71).** Main session read the cited source:
`preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/build/sections/inputs.tex:13`
is the first sentence of Proposition `c:finite` ("For every integer h ≥ 0, B_h ≍ (1+h)^{−1/4}"), which that
paper takes as an input from a companion paper. So "trusted reference hole" describes the estimate's role in
the chords paper (a cited input, and a `sorry` in the challenge). It does not describe the Lean solution,
which proves the estimate with no hypotheses: `BridgeMass.lean:114` from `physical_bridge_mass_lower/upper`.
Subagent trace (READ): transfer-matrix eigenvalue limit (`CommonEigenline.lean`), Yang–Baxter spectral
interpolation, finite functional and residual formula (`PhysicalMass.lean:48–179`); the exponent −1/4 =
3(y − z)/8 with z = 8/3 = √(64/9) (`LaplaceProducts.lean:295`) and y = 2 (`FiniteFunctional.lean:40`),
derived, not assumed; the two Prop-valued definitions in the chain are proved theorems
(`PhysicalFunctional.lean:11`, `ConfluentInterpolation.lean:575`). The phrase "trusted reference" occurs
nowhere else in the repo. Verdict: **STALE** wording, provided the build and audit below confirm no `sorry`
and standard axioms (they are the decisive check).

| # | Point | Label |
|---|---|---|
| 1 | cells are triangles; `Adj` gives exactly 3 neighbours, symmetric, edge length 1/√3: the honeycomb lattice | PROVED-IN-LEAN |
| 2 | κ = 1/√(2+√2) and 2κ·cos(π/8) = 1 (critical fugacity, Duminil-Copin–Smirnov convention) | PROVED-IN-LEAN; convention RECALLED |
| 3 | the start port is unique and each terminal cell has exactly one top port: B_h is one fixed bottom port summed over all top ports | PROVED-IN-LEAN |
| 4 | B_h > 0 for all h; B_1 = 2(√2 − 1) exactly (every height-1 bridge runs straight left or right) | PROVED-IN-LEAN |
| 5 | the upper bound forces B_h → 0, so neither side is trivially true | PROVED-IN-LEAN |
| 6 | the estimate is the bridge-mass theorem of the companion paper (stated there for large h), extended to all h by 4 and finiteness (`StripExhaustion.lean:170`, B_h ≤ 1) | READ-AND-COMPARED |
| 7 | the family headline (diameter n^{3/4+o(1)} for uniform walks) and the chords paper's main theorem are not formalised; `docs/237.md:22–26` says so | READ-AND-COMPARED |
| 8 | context: μ = √(2+√2) (Duminil-Copin–Smirnov), B_h → 0 (Beaton et al.); a two-sided h^{−1/4} bound was, to the reviewer's knowledge, open; the companion paper claims it | RECALLED |

Probes: `HoneycombProbe1.lean` (13 lemmas), `HoneycombProbe2.lean` (`classify`, `rayBridge_bijective`,
`bridgeMass_one`, `mono`). Main-session re-run: both **G9-H07 exit 0**; every lemma depends on at most
`[propext, Classical.choice, Quot.sound]` (`adj_up_iff`, `adj_down_iff`: `[propext]`; `mono`: `[propext, Quot.sound]`).

### OptimalMaxCut, VertexCover, MinUncut, DirectedFeedback — FAITHFUL (DirectedFeedback slightly WIDER)

All four are unconditional reductions or algorithm-to-decider implications; none is phrased "if P ≠ NP".
Common model (READ): Mathlib `Turing.TM2ComputableInPolyTime` (MinUncut: `TM2Computable` with an explicit
polynomial `runtime`) with a `finiteAlphabet` field covering every stack, as in UniqueGamesTheorem (R3); the
machine is fixed before the input, output length is polynomial, and the source 3SAT decoder is the one R3
probed (malformed strings are NO instances; both YES and NO instances exist).

| Challenge | Statement | Notes |
|---|---|---|
| OptimalMaxCut | for every α with α_GW < α ≤ 1, a poly-time Karp gap reduction from 3SAT to Max-Cut on simple graphs with YES ⇒ maxCut/Q ≥ y, NO ⇒ maxCut/Q ≤ n, n < α·y | α_GW = sInf over ρ ∈ [−1,1) of 2·arccos ρ/(π(1−ρ)), the paper's (1.1); PROVED-IN-LEAN 3/4 ≤ α_GW ≤ 3/(2+√2) < 0.8787 (bounded below, so not the junk 0); promise sets disjoint; any α-approximate cut decides the gap for any scale Q. Only the ratio is formalised, not the paper's Theorem 1.2 KKMO-type values |
| VertexCover | (i) for every m ≥ 4, a poly-time reduction to graphs with SAT ⇒ τ < (1/2 + 1/m)n, UNSAT ⇒ τ > (1 − 1/m)n; (ii) for α ∈ [1, 2), a poly-time α-approximation yields a poly-time 3SAT decider | gap regions disjoint, both inhabited at m = 4 (one edge; K₅), ratio → 2 (PROVED-IN-LEAN); matches paper Thm 1.1 and Cor 1.2 |
| MinUncut | one machine reading (K, φ), polynomial for each fixed K ≥ 2: SAT ⇒ opt ≤ threshold, UNSAT ⇒ K·threshold < opt, threshold ≥ 1 | every constant factor; promise sets disjoint; triangle opt 1, single edge 0 (PROVED-IN-LEAN). Source is structured formulas (harmless). The Min-2CNF-deletion corollary is not formalised |
| DirectedFeedback | for every A ≥ 1 and every language L in NP (standard verifier definition), a poly-time reduction to (digraph, k) with x ∈ L ⇒ dfvs ≤ k, x ∉ L ⇒ A·k < dfvs | wider than the paper's "from an NP-hard promise problem" (the solution contains a Cook–Levin part); cycles, dfvs and promise sets PROVED-IN-LEAN sane (dfvs of a 2-cycle 1, of one arc 0, no 1-cycles). Feedback-arc-set corollary not formalised |

**Proof route of DirectedFeedback (main session, READ).** The paper says its hardness source is the published
imperfect-completeness 2-to-1 theorem, "so the proof does not consume a Unique Games hardness theorem"
(`…directed-feedback…/build/sections/introduction.tex:104–108`). The Lean `main` (`DirectedFeedback/Main.lean:1132`)
instead calls `DFVSGames.theorem11 : Nonempty (BinaryGapReduction ε δ)` for all ε, δ ∈ (0, ½), whose
`BinaryGapReduction` structure (`Machines/MachineBinaryNameMachine.lean:763`) is textually identical to the
UniqueGamesTheorem challenge's (`UniqueGamesTheorem.lean:203`, 20 lines, whitespace-normalised diff empty;
the challenge's theorem is also named `theorem11`). The DirectedFeedback closure shares **no** file with the
UniqueGamesTheorem proof checked in R3 (and none with the other three family-102 closures): it proves its own
Unique-Games-type gap reduction in its own 224 files (via `Decoder.MatrixGap`, `FromMatrixGap.reduction`).
So it does not rely on the R3 proof, and it is a second formal route to a UG-type gap theorem; its route
differs from the paper's. (I did not compare the supporting definitions behind the two structures.)

Probes: `UGProbeMaxCut.lean`, `UGProbeVertexCover.lean`, `UGProbeCutFeedback.lean`. Main-session re-run: all three
**G9-H07 exit 0**, every printed lemma `[propext, Classical.choice, Quot.sound]` (`no_one_cycle`: `[propext]`).

### KaplanskyFinitelyPresented, OddKaplansky, GroupRingDeterminant, ListHadwiger — FAITHFUL to their papers; family-197 headline caveat extended

| Challenge | Statement | Notes |
|---|---|---|
| KaplanskyFinitelyPresented (14 lines, Mathlib only) | ∃ finite field K of characteristic 2, a finitely presented group G (Mathlib `Group.IsFinitelyPresented`) with an element of odd prime order, and a, b ∈ K[G] with ab = 1, ba ≠ 1 | implies R3's KaplanskyDirectFiniteness claim; the torsion clause is genuine; K[G] is directly finite for finite G, so the witness group is infinite (PROVED-IN-LEAN). Matches the char-2 paper's Thm 1.1, which itself says it "uses odd-order torsion and does not assert that K = 𝔽₂" |
| OddKaplansky (33 lines) | for the fixed prime p = minFac((C(1200,600)!)² + 1): a field of order p⁴, a finitely generated group with a nontrivial torsion element, ab = 1, ba ≠ 1, and the cellular map of b injective and not surjective on K^G | one (astronomically large, never computed) odd prime, not every odd characteristic, as the paper says; "prime", "odd" and the cellular-automaton clause follow from the rest (PROVED-IN-LEAN); the convention (T_c x)(g) = Σ c_u x(gu) matches the paper |
| GroupRingDeterminant (59 lines) | ∃ finitely generated G, n ≥ 1, A ∈ M_n(ℤ[G]) invertible over ℚ[G], whose regular operator T on ℓ²(Fin n × G) is invertible with 0 < det_FK(T) < 1 (unnormalised trace) | a counterexample to Lück's determinant conjecture in the invertible case; det_FK(1) = 1, junk value 1 never < 1, T pinned by A (PROVED-IN-LEAN); conventions identical to the paper's; no torsion-freeness needed or claimed |
| ListHadwiger (35 lines) | ∃ C ≥ 1, every finite nonempty graph G has ch(G) ≤ C·h(G) | ch and h are genuine min/max, not junk; equivalent (up to constant) to "K_t-minor-free ⇒ ch ≤ C(t−1)" (PROVED-IN-LEAN); matches paper Thm 1.1. `HasCliqueMinor`/`hadwigerNumber` are byte-identical to HadwigerCounterexample's (same namespace, so the two files cannot be imported together) |

**Family-197 caveat, now for all four of its challenges (main session read `CONTENTS.md:4500, 4507–4509` and
`docs/197.md:1, 11`).** The family headline claims "a finitely presented torsion-free nonsofic group whose
group algebra over 𝔽₂ is not directly finite". That claim comes from a separate preprint
(*A Torsion-Free Group Algebra That Is Not Directly Finite*, October 4) that has no Lean statement and is not
linked from `docs/197.md`. KaplanskyFinitelyPresented and OddKaplansky *assert* torsion, KaplanskyDirectFiniteness
allows it, and the field is not claimed to be 𝔽₂. Non-soficity is formalised nowhere (it would follow from
Elek–Szabó, RECALLED). `docs/197.md`'s title says "torsion-free" while its body says "odd prime order".

Probes: `KapProbe1.lean` (7 lemmas), `KapProbe2.lean` (10 lemmas), `LHProbe1.lean` (7 lemmas). Main-session
re-run: all three **G9-H07 exit 0**, every printed lemma `[propext, Classical.choice, Quot.sound]`.

### BenjaminiSchramm, CayleyPercolation — FAITHFUL (bond percolation only)

| Theorem | Statement | Matches |
|---|---|---|
| `full_main` | for every infinite, connected, locally finite, quasi-transitive multigraph (`E → Sym2 V`) with vertex Cheeger constant h_V > 0: sup_{p<p_c} ‖T_p‖ = ‖T_{p_c}‖ < ∞; p_c < p_{2→2} ≤ p_u; and ∃ p_c < p₁ < p₂ < 1 such that a.s., simultaneously for all p ∈ [p₁, p₂] (uniform-label coupling), there are infinitely many infinite clusters | paper Theorem 1.1 (`…Nonuniqueness…/build/sections/introduction.tex:58–69`) term by term |
| `critical_laws` | mean-field behaviour at p_c: triangle diagram ≤ ‖T_{p_c}‖³ < ∞; χ ≍ (p_c − p)⁻¹; θ ≍ p − p_c; cluster-size tail ≍ n^{−1/2}, intrinsic and extrinsic radius tails ≍ n^{−1} for every n ≥ 1; p_c < p_{2→2} ≤ p_exp with exponential decay below p_{2→2} | Corollary 1.3 (:257–287) |
| `cayley_main` | the same for Cayley graphs `mulCayley S` of every non-(Følner-)amenable group with a finite symmetric generating set S, 1 ∉ S | Corollary 1.2 (:80–92) |
| `arbitrary_cayley` (CayleyPercolation) | the Cayley version with CP's own (textually identical) definitions; a.s. infinitely many infinite clusters for each fixed p ∈ (p_c, p_u) | Corollary 1.2 exactly |

| # | Point | Label |
|---|---|---|
| 1 | all four theorems' hypotheses are satisfiable: F₂ with S = {a, b, a⁻¹, b⁻¹} meets each (connected, locally finite, quasi-transitive, h_V ≥ 1, not Følner-amenable); finite groups are Følner-amenable, so the predicate is not trivially false | PROVED-IN-LEAN |
| 2 | h_V > 0 forces V infinite, so the sInf ∅ = 0 convention cannot fake positivity; connected + locally finite forces V and E countable | PROVED-IN-LEAN |
| 3 | p_c = sInf{p : P_p(∃ infinite cluster) > 0}, p_u = sInf{p : P_p(∃! infinite cluster) = 1}; both sets contain 1, the events are measurable, p_c ≤ p_u | PROVED-IN-LEAN |
| 4 | p_{2→2} = sSup{p : T_p extends to a bounded operator on ℓ²(V)}: 0 is in the set, 1 is not (T_1 ≡ 1 ∉ ℓ²); ‖T_0‖ ≥ 1, so `MainConclusion` forces p_c > 0 | PROVED-IN-LEAN |
| 5 | the uniform-label coupling has the right marginals (each p gives `law p`) and is monotone; "a.s." sits outside "∀ p ∈ [p₁, p₂]" | PROVED-IN-LEAN |
| 6 | the χ law forces summability, so the real-`tsum` = 0 convention cannot satisfy it vacuously | PROVED-IN-LEAN |
| 7 | the 5 `run_elab` lines (BS:92, 108, 120, 180, 195) are the auxiliary-lemma cache reset and nothing else; CP has none | READ-AND-COMPARED |
| 8 | **scope:** bond percolation only. The paper notes Benjamini–Schramm's standing model is site percolation (:305–307) and claims bond only (:10–11); `docs/214.md`'s title does not say "bond" (same kind of title gap as family 213 in R4). The Cayley result covers every finite symmetric generating set, stronger than earlier "some generating set" results | READ-AND-COMPARED; prior results RECALLED |

Probes: `BSProbeFreeGroup.lean` (446 lines), `BSProbeThresholds.lean` (526), `BSProbeLaws.lean` (156); 16
lemmas with `#print axioms`, all `[propext, Classical.choice, Quot.sound]` (subagent). Main-session re-run: all three **G9-H07 exit 0**, every printed lemma `[propext, Classical.choice, Quot.sound]`.

## Machine checks

| Check | Result | Log |
|---|---|---|
| Sandboxed build (`G9-H03`, 24 targets: 12 solutions + 12 challenges) | exit 0 after 3,632 s, 14,331 jobs; memory peak 121 GB (guard cap 200 GB, incl. the probe checks run alongside) | `r6_build.log`, `r6_build_guard.log` |
| Warnings | only 15, all `declaration uses sorry` on the challenge theorems (BenjaminiSchramm 3, VertexCover 2, the other ten 1 each); 0 errors, no other warnings | `r6_build.log` |
| Compare (`G9-H05`, my stand-in for Comparator) | **MATCH 12/12** (17 theorems, each statement identical to the challenge); challenge-declared definitions compared per challenge: Honeycomb 13, BenjaminiSchramm 51, CayleyPercolation 21, YamabeFamily 30, KaplanskyFinitelyPresented 0 (Mathlib only), OddKaplansky 4, GroupRingDeterminant 14, ListHadwiger 6, OptimalMaxCut 55, VertexCover 57, MinUncut 36, DirectedFeedback 27; 0 universe-name differences | `compare_r6.log` |
| Axiom audit (`tools/AuditAllOpaques.lean`, solution-only list, 5,396 modules) | 176,098 theorems, 67,462 definitions; 0 axioms declared, 0 unsafe; refers to `sorryAx` / `ofReduceBool` / `trustCompiler` / `reduceBool` / `reduceNat`: all false; outside axioms actually referred to: `propext`, `Classical.choice`, `Quot.sound` only; exported vs full data (2,687 modules with separate parts): 120,282 constants, 0 missing, 0 type differences, 0 value differences; 3 min 7 s | `audit_r6_nochallenge.log` |
| Opaque constants | 26, all with values: the 12 already listed in R4 for the SmoothPoincare/Yamabe code (`orient`, `signTorsor`, `selectDen`, `selectVolume`, `representation`, the `irreducible_def` wrapper, `withArgs`, `genHyps`, and the extension handles `Jet.ext`, `Differentiate.ext`, `ext`, `extProc`) and the 14 value-locking constants of the static scan (`lockedNat`, `fixedWalkParameter`, `degreeData` in the four family-102 trees; `binomWrapped`, `pWrapped` in OddKaplansky) | `audit_r6_nochallenge.log` |
| Kernel replay, "as compiled" (`tools/Replay2.lean`, `G9-H11_replay_watchdog.sh`) | **2,043 / 2,043 new modules ok** (incl. the 12 challenge files), 0 failed, 0 kicked, guard never tripped: 2,035 modules that compiled in < 120 s (12 procs × 16 GB, idle 400 s) in 2,338 s; the 8 that took ≥ 120 s (Honeycomb Yang–Baxter/reflection-equation files, the MaxCut and MinUncut `PCP.Folding` files) separately (4 procs × 48 GB, idle 3,600 s) in 101 s, slowest `MaxCut.PCP.Folding` 74 s. The other 3,365 modules of the closure are byte-identical to files that passed the R3/R4 replays (all 3,365 found in those `ok` lists), so they were not replayed again. Merged list `tools/r6_replayed_ok.txt` equals `tools/r6_new_modules.txt` | `replay_r6.log`, `replay_r6_heavy.log`, `tools/replay_r6*/` |

Compile times (`tools/r6_compile_times.txt`, all 5,408 modules timed from the R3/R4/R6 build logs): slowest
`HoneycombChords.ReflectionEquation` 215 s; 8 modules ≥ 120 s.

## Assessment

- All twelve challenges pass every check available on this Mac: sandboxed build, statement comparison
  (MATCH 12/12, definition bodies included), axiom audit (standard three only, no `sorryAx`, no compiler trust;
  26 opaque constants, all with values), and an independent-process kernel replay of every module in the
  closures. With R6, **65 of 456** challenges are checked.
- **HoneycombBridgeMassSupport's "Trusted reference hole" docstring is stale.** It quotes the estimate's role in
  the chords paper (a cited input, `inputs.tex:13`), not the state of the Lean: the solution proves the
  two-sided (1+h)^{−1/4} bridge-mass bound with no hypotheses, the audit shows no `sorryAx`, and the replay
  re-checks it. If the proof is right, it settles a bound the reviewer recalls as open (RECALLED); the
  ~60k-line transfer-matrix / Yang–Baxter chain deserves human attention.
- **Two statements are narrower than the headline the repository advertises:**
  - YamabeFamily formalises "infinitely many pairwise non-diffeomorphic exotic S⁴s with ‖R⁻‖₂ ≥ c and
    −8√2π ≤ Y ≤ −c for some c > 0", not the headline's "Yamabe invariant at most −8√2π"; the lens-space clause
    is absent. It does imply the SmoothPoincare statement (PROVED-IN-LEAN, universe 0).
  - Family 197's headline ("finitely presented torsion-free nonsofic group … over 𝔽₂") has no Lean statement:
    KaplanskyFinitelyPresented and OddKaplansky assert torsion, nothing says 𝔽₂, and non-soficity is
    formalised nowhere. The four family-197 statements are faithful to their own papers.
- **One statement is narrower than the docs title:** BenjaminiSchramm/CayleyPercolation are bond percolation
  only, while the conjecture was posed mainly for site percolation.
- **Route note:** the DirectedFeedback proof contains its own Unique-Games-type gap reduction (structure
  textually identical to the UniqueGamesTheorem challenge's, 0 shared files with the R3 proof), whereas the
  paper says it uses the published 2-to-1 theorem.
- **Bank-wide metaprogramming read (all 715 challenge files):** only cache resets and one sphere notation;
  nothing that adds or alters a declaration.
- Not human-verified mathematics. Trust is relative to the Lean kernel on macOS plus my replay tool.
  Comparator (Linux only) and an independent kernel (nanoda / lean4lean) have not been run; all twelve JSONs
  set `enable_nanoda: false`.
