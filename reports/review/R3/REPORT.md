# R3: twelve more OpenAI challenges (ten group, algebra, combinatorics and dynamics claims, Unique Games, L = RL = BPL)

Date: 2026-12-14. Main session plus two statement-review subagents. The subagent reviews are summarized below (saved by the main session). The build, statement comparison, audit and kernel replay are main-session work, recorded in the section "Machine checks".

## Challenges
| Challenge | Headline (CONTENTS family) | Solution module | Theorem(s) | In-tree closure |
|---|---|---|---|---|
| TorsionFreeHyperbolic | torsion-free hyperbolic, not residually finite (252) | OAI.GroupTheory.Hyperbolic.Main | OAI.Release075.main | 30 |
| PeriodicGroup | infinite f.p. torsion group (247) | OAI.GroupTheory.PeriodicGroups.Main | OAI.SourceBurnside.thm_main | 64 |
| ThompsonNonamenability | Thompson's F nonamenable (248) | OAI.GroupTheory.Thompson.Main | OAI.ThompsonNonamenability.thompson_F_nonamenable_composition | 69 |
| KaplanskyDirectFiniteness | direct-finiteness counterexample (197) | OAI.RingTheory.DirectFiniteness.Main | OAI.KaplanskyCounterexample.main_theorem | 122 |
| TorsionFreeZeroDivisors | zero-divisor counterexample (196) | OAI.Algebra.GroupRing.Main | OAI.TorsionFreeZeroDivisors.main | 124 |
| HadwigerCounterexample | Hadwiger false (157) | OAI.Combinatorics.HadwigerCounterexample.Main | …exists_counterexamples, …not_hadwiger_conjecture | 289 |
| SidorenkoCounterexample | Sidorenko false (161) | OAI.Combinatorics.Sidorenko.RandomHost | OAI.SidorenkoCounterexample.main | 36 |
| ComplexCancellation | Zariski cancellation fails, dim 4 (047) | OAI.Algebra.AffineCancellation.Main | OAI.ComplexCancellation.main | 56 |
| Rokhlin | mixing ⇒ mixing of all orders (145) | OAI.Dynamics.MultipleMixing.Main | OAI.Rokhlin.mixing_all_finite_orders | 14 |
| CannonGeometricAction | Cannon's conjecture (246) | OAI.Geometry.Cannon.Main | OAI.CannonRelease.cannon | 300 |
| UniqueGamesTheorem | Unique Games Conjecture (102) | OAI.Computability.UniqueGames.Main | OAI.UniqueGamesTheorem.theorem11 | 479 |
| LogspaceEquality | L = RL = BPL (103) | OAI.Computability.Logspace.Equality | OAI.ExactDerandomization.exact_logarithmic_space_derandomization | 40 |

All 12 statement files import only Mathlib. The 12 closures (1,623 files: 1,611 OAI files plus the 12 statement files) import only Mathlib, Lean and Std. There are no outside packages and no overlap with earlier checks. Every file was copied byte-identical (`tools/r3_files.txt`).

**Static scan:**
- No sorry outside the statement files.
- No axiom, native_decide, implemented_by, extern, unsafe, run_cmd, elab or macro.
- Five `opaque` declarations, each with a value:
  - two in `PeriodicGroups.Machines.TimedExecution` (`opaque coding`);
  - three in UniqueGames: `degreeData`, `fixedWalkParameter` and the private `lockedNat`, each a subtype-valued constant with a proof.
- An `opaque` with a value is kernel-checked and adds no axiom.

## Statement reviews (subagents; verdicts READ-AND-COMPARED, probes PROVED-IN-LEAN)
| Challenge | Verdict | Notes | Probe checks |
|---|---|---|---|
| TorsionFreeHyperbolic | FAITHFUL | Rips δ-slim triangles in the Cayley graph of a finite generating set; Mathlib residual finiteness. CONTENTS also claims "not linear"; not formalized (doc says so). | 7 |
| PeriodicGroup | FAITHFUL | Contains the plain f.p. Burnside statement plus St₁₂(R) over an 𝔽₂-algebra. CONTENTS "residually finite 2-group" not formalized. | 6 |
| ThompsonNonamenability | FAITHFUL | The carrier is exactly F (dyadic PL homeomorphisms); the group law is pinned to composition; von Neumann invariant mean on ℓ^∞. | 6 |
| KaplanskyDirectFiniteness | FAITHFUL-WITH-NOTES | A finite field of characteristic 2, a f.g. group G, ab = 1 ≠ ba in K[G]. The CONTENTS #197 headline ("torsion-free", "finitely presented", "over 𝔽₂") is **not** in any Lean statement. | 3 |
| TorsionFreeZeroDivisors | FAITHFUL | f.p., torsion-free, finite 2-dimensional K(G,1), nonzero α, β ∈ 𝔽₂[G] with αβ = 0. | 3 |
| HadwigerCounterexample | FAITHFUL | Standard K_t minor model; ¬∀ G, χ ≤ h, plus quantitative data. | 6 |
| SidorenkoCounterexample | FAITHFUL | H bipartite with 35 vertices and 66 edges, all proved in the probe; t(H, G) < t(K₂, G)^66. | 8 |
| ComplexCancellation | FAITHFUL-WITH-NOTES | Explicit A with A[t] ≅ ℂ[x₁..x₅] and A ≇ ℂ[x₁..x₄]. The probe shows ℂ[x₁..x₄] meets every other clause, so the non-isomorphism clause carries the content. Dolgachev–Weisfeiler claims not formalized. | 5 |
| Rokhlin | FAITHFUL | Any probability space, invertible measure-preserving T, mixing ⇒ k-fold mixing for every k ≥ 3; the filters are not ⊥. | 7 |
| CannonGeometricAction | FAITHFUL | Boundary = based geodesic rays modulo bounded distance (equivalence with the Gromov boundary RECALLED); a proper, cocompact action on ℍ³. | 7 |
| UniqueGamesTheorem | FAITHFUL-WITH-NOTES (all notes strengthen) | For each ε, δ ∈ (0, ½), one poly-time FinTM2 maps binary 3SAT to simple bipartite F₂^s-translation unique games, alphabet fixed per (ε, δ), gap (1−ε, δ). This is a special case of UG, so at least as strong as UGC. The probe proves any such reduction has q ≥ 1/δ. | U1–U3 |
| LogspaceEquality | FAITHFUL | Custom machine: one-way read-once coins, log space on all paths, polynomial clock, errors ½ one-sided and ⅔/⅓. The probe proves no look-ahead, a runaway machine is not LogSpace, and the classes are countable (so not "everything"). | P1–P6 |

**Main-session spot checks:**
- `KaplanskyDirectFiniteness.lean` (17 lines) reads as stated.
- Of the siblings, `KaplanskyFinitelyPresented.lean:9-10` asserts a finitely presented G **with** an element of odd prime order, and `OddKaplansky` uses a field of order p⁴.
- OpenAI's own `lean/docs/197.md:25` says the formalized result uses "a finitely generated group G with torsion".
- So the torsion-free claim in the #197 title is paper-only. OpenAI's docs page says so; CONTENTS.md does not.

Probe files: `Check/Review/R3/<Name>Probe.lean` (12 files). `UniqueGamesProbeCopy.lean` and `LogspaceProbeCopy.lean` inline the challenge definitions; they are redundant and were written before the compiled modules existed.

## Machine checks (main session)
| Check | Result |
|---|---|
| Import closure plus red-flag scan (G9-H01) | 1,623 files, Mathlib/Lean/Std only. Red flags: 13 `sorry` (the challenge placeholders only) and 5 `opaque` with values |
| Sandboxed build (`r3_build.log`) | **exit 0** after 2,982 s (10,546 jobs). Peak 70 GB, which includes concurrent subagent checks (`r3_build_guard.log`). The only `sorry` warnings are the 13 challenge theorems |
| Statement comparison (`compare_r3.log`, tools/Compare.lean) | **MATCH 12/12** (13 theorems). Every challenge-declared constant is compared; the universe-name differences are 0 |
| Audit, solution and derived modules only (`audit_r3_nochallenge.log`, 1,617 modules) | 0 axioms declared, 0 unsafe, 5 opaque (listed above, all with values). sorryAx, ofReduceBool, trustCompiler, reduceBool and reduceNat are not referred to. The only axioms referred to are propext and Classical.choice |
| Statement probes (12 files) | all re-run by the main session: **lean exit 0**; `sorry` appears only in comments |
| Kernel replay, as compiled (`tools/replay_r3/`, G9-H11: 12 procs, 16 GB per worker, 600 s idle limit, 150 GB total) | **1,629/1,629 ok**: the 1,623 R3 modules (including the 12 challenge modules) plus the 6 round-3 derived files. 0 failed, 0 kicked, guard not tripped, 1,629 s |

## Assessment
All twelve challenges pass every check available on this Mac: build, statement match, a solution-only audit with standard axioms only, and a full kernel replay. In addition, two independent statement reviews (with Lean probes) found every statement faithful to its headline. The one substantive note is family 197: the "torsion-free" claim in the CONTENTS.md title is paper-only. The Lean statements have groups with torsion, which OpenAI's `lean/docs/197.md` acknowledges. Trust is relative to the Lean kernel on macOS and my replay tool; Comparator and an independent kernel have not been run.
