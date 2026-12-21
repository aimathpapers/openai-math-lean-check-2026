| # | Challenge | Round | Comparator (unmodified) | Time | Peak | Follow-up | Final |
|---|---|---|---|---|---|---|---|
| 1 | ClassicalABC | earlier | OK; nanoda accepts; Lean 4.35 accepts | 202 s | 4.5 GB | – | **both kernels accept** |
| 2 | TorsionFreeHyperbolic | R3 | OK; nanoda accepts; Lean 4.35 accepts | 64 s | 1.7 GB | – | **both kernels accept** |
| 3 | PeriodicGroup | R3 | exit 1: nanoda stack overflow (32 MB default); Lean 4.35 accepts | 115 s | 3.2 GB | bigstack: exit 0, 120 s, 3.7 GB; OK; nanoda kernel accepts the solution; Lean default kernel accepts the solution | **both kernels accept** |
| 4 | ThompsonNonamenability | R3 | OK; nanoda accepts; Lean 4.35 accepts | 52 s | 1.6 GB | – | **both kernels accept** |
| 5 | KaplanskyDirectFiniteness | R3 | OK; nanoda accepts; Lean 4.35 accepts | 148 s | 3.7 GB | – | **both kernels accept** |
| 6 | TorsionFreeZeroDivisors | R3 | OK; nanoda accepts; Lean 4.35 accepts | 114 s | 2.8 GB | – | **both kernels accept** |
| 7 | HadwigerCounterexample | R3 | OK; nanoda accepts; Lean 4.35 accepts | 61 s | 1.8 GB | – | **both kernels accept** |
| 8 | SidorenkoCounterexample | R3 | OK; nanoda accepts; Lean 4.35 accepts | 271 s | 2.8 GB | – | **both kernels accept** |
| 9 | ComplexCancellation | R3 | OK; nanoda accepts; Lean 4.35 accepts | 123 s | 2.6 GB | – | **both kernels accept** |
| 10 | Rokhlin | R3 | OK; nanoda accepts; Lean 4.35 accepts | 201 s | 4.0 GB | – | **both kernels accept** |
| 11 | CannonGeometricAction | R3 | OK; nanoda accepts; Lean 4.35 accepts | 184 s | 4.0 GB | – | **both kernels accept** |
| 12 | UniqueGamesTheorem | R3 | OK; nanoda accepts; Lean 4.35 accepts | 160 s | 3.9 GB | – | **both kernels accept** |
| 13 | LogspaceEquality | R3 | exit 1: nanoda stack overflow (32 MB default); Lean 4.35 accepts | 135 s | 3.7 GB | bigstack: exit 0, 148 s, 4.7 GB; OK; nanoda kernel accepts the solution; Lean default kernel accepts the solution | **both kernels accept** |
| 14 | CriticalPercolation | R4/R5 | OK; nanoda accepts; Lean 4.35 accepts | 173 s | 4.0 GB | – | **both kernels accept** |
| 15 | SmoothPoincare | R4/R5 | OK; nanoda accepts; Lean 4.35 accepts | 697 s | 10.0 GB | – | **both kernels accept** |
| 16 | SmoothPoincareClearing | R4/R5 | OOM-kill at 56 GB during nanoda (compare + axioms passed) | 1702 s | – GB | 1thread: exit 1, 14400 s, – GB; Finished with result: timeout; Lean – → then diag: exit 143, 12050 s, 38.6 GB; NANODA-DIAG def_eq failed while checking _private.OAI.Geometry.ExoticSphere.SlotAction.BaseChange.0.OAI.Geometry.ExoticSphere.SlotAction.PolynomialAction.baseChange_fixed; Lean – → then lean-only: exit 0, 28715 s, 34.6 GB; OK; nanoda –; Lean default kernel accepts the solution → then nanoda standalone, skip PolynomialAction.baseChange_fixed: exit 0, 28843 s, 54.0 GB; NANODA-DIAG skipped, not checked: _private.OAI.Geometry.ExoticSphere.SlotAction.BaseChange.0.OAI.Geometry.Exotic; Finished with result: success; 1 skipped | **Lean 4.35 accepts**; nanoda rejects 1 theorem (`let` gap), accepts all the rest |
| 17 | CriticalZ3 | R4/R5 | OK; nanoda accepts; Lean 4.35 accepts | 50 s | 1.5 GB | – | **both kernels accept** |
| 18 | BenjaminiSchramm | R6 | OK; nanoda accepts; Lean 4.35 accepts | 242 s | 13.7 GB | – | **both kernels accept** |
| 19 | CayleyPercolation | R6 | OK; nanoda accepts; Lean 4.35 accepts | 142 s | 3.2 GB | – | **both kernels accept** |
| 20 | YamabeFamily | R6 | OK; nanoda accepts; Lean 4.35 accepts | 717 s | 10.3 GB | – | **both kernels accept** |
| 21 | KaplanskyFinitelyPresented | R6 | OK; nanoda accepts; Lean 4.35 accepts | 148 s | 3.7 GB | – | **both kernels accept** |
| 22 | OddKaplansky | R6 | OK; nanoda accepts; Lean 4.35 accepts | 71 s | 1.7 GB | – | **both kernels accept** |
| 23 | GroupRingDeterminant | R6 | OK; nanoda accepts; Lean 4.35 accepts | 174 s | 4.4 GB | – | **both kernels accept** |
| 24 | ListHadwiger | R6 | OK; nanoda accepts; Lean 4.35 accepts | 52 s | 1.6 GB | – | **both kernels accept** |
| 25 | OptimalMaxCut | R6 | OK; nanoda accepts; Lean 4.35 accepts | 235 s | 5.8 GB | – | **both kernels accept** |
| 26 | VertexCover | R6 | OK; nanoda accepts; Lean 4.35 accepts | 72 s | 2.3 GB | – | **both kernels accept** |
| 27 | MinUncut | R6 | OK; nanoda accepts; Lean 4.35 accepts | 176 s | 4.2 GB | – | **both kernels accept** |
| 28 | DirectedFeedback | R6 | OK; nanoda accepts; Lean 4.35 accepts | 200 s | 5.5 GB | – | **both kernels accept** |
| 29 | HoneycombBridgeMassSupport | R6 | OK; nanoda accepts; Lean 4.35 accepts | 323 s | 6.8 GB | – | **both kernels accept** |
| 30 | ErdosReciprocal | R7 | OK; nanoda accepts; Lean 4.35 accepts | 2417 s | 27.8 GB | – | **both kernels accept** |
| 31 | SubexponentialSAT | R7 | exit 1: nanoda stack overflow (32 MB default); Lean 4.35 accepts | 1397 s | 29.0 GB | bigstack: exit 0, 1468 s, 26.6 GB; OK; nanoda kernel accepts the solution; Lean default kernel accepts the solution | **both kernels accept** |
| 32 | LocalSmoothing | R7 | OK; nanoda accepts; Lean 4.35 accepts | 2015 s | 15.6 GB | – | **both kernels accept** |
| 33 | SiegelZeros | earlier | OK; nanoda accepts; Lean 4.35 accepts | 406 s | 6.7 GB | – | **both kernels accept** |
| 34 | QuasiRiemannHypothesis | earlier | OK; nanoda accepts; Lean 4.35 accepts | 486 s | 10.7 GB | – | **both kernels accept** |
| 35 | DirichletSevenEighths | earlier | OK; nanoda accepts; Lean 4.35 accepts | 484 s | 9.1 GB | – | **both kernels accept** |
| 36 | HeckeSevenEighths | earlier | OK; nanoda accepts; Lean 4.35 accepts | 486 s | 9.1 GB | – | **both kernels accept** |
| 37 | PowerFreeValues | earlier | OK; nanoda accepts; Lean 4.35 accepts | 161 s | 3.6 GB | – | **both kernels accept** |
| 38 | PiExponent | earlier | OK; nanoda accepts; Lean 4.35 accepts | 645 s | 6.4 GB | – | **both kernels accept** |
| 39 | JointDickman | earlier | OK; nanoda accepts; Lean 4.35 accepts | 202 s | 5.6 GB | – | **both kernels accept** |
| 40 | MatrixExponent | earlier | OK; nanoda accepts; Lean 4.35 accepts | 264 s | 6.7 GB | – | **both kernels accept** |
| 41 | MatrixFields | earlier | OK; nanoda accepts; Lean 4.35 accepts | 2263 s | 5.0 GB | – | **both kernels accept** |
| 42 | VPVNP | earlier | OK; nanoda accepts; Lean 4.35 accepts | 1249 s | 25.7 GB | – | **both kernels accept** |
| 43 | EffectiveABC | earlier | OK; nanoda accepts; Lean 4.35 accepts | 210 s | 4.9 GB | – | **both kernels accept** |
| 44 | SharpHigherABC | earlier | OK; nanoda accepts; Lean 4.35 accepts | 261 s | 6.0 GB | – | **both kernels accept** |
| 45 | ExtendedRiemannHypothesis | earlier | OK; nanoda accepts; Lean 4.35 accepts | 378 s | 7.4 GB | – | **both kernels accept** |
| 46 | HeckeArtin | earlier | OK; nanoda accepts; Lean 4.35 accepts | 355 s | 6.6 GB | – | **both kernels accept** |
| 47 | EffectiveVojta | earlier | exit 1: comparison stops on a helper (proof-only / universe names); kernels not run | 116 s | 7.5 GB | variant: exit 0, 523 s, 8.5 GB; OK; nanoda kernel accepts the solution; Lean default kernel accepts the solution | **both kernels accept** (variant) |
| 48 | TruncatedVojta | earlier | exit 1: comparison stops on a helper (proof-only / universe names); kernels not run | 112 s | 7.6 GB | variant: exit 0, 591 s, 9.4 GB; OK; nanoda kernel accepts the solution; Lean default kernel accepts the solution | **both kernels accept** (variant) |
| 49 | UnboundedVojta | earlier | exit 1: comparison stops on a helper (proof-only / universe names); kernels not run | 102 s | 6.7 GB | variant: exit 0, 520 s, 8.1 GB; OK; nanoda kernel accepts the solution; Lean default kernel accepts the solution | **both kernels accept** (variant) |
| 50 | EffectiveZilberPink | earlier | exit 1: comparison stops on a helper (proof-only / universe names); kernels not run | 258 s | 25.2 GB | variant: exit 1, 827 s, – GB; Finished with result: oom-kill; Lean – → then variant+diag: exit 1, 1745 s, – GB; Finished with result: oom-kill; Lean – → then variant, lean-only: exit 1, 746 s, – GB; nanoda –; Lean –; Finished with result: oom-kill → then nanoda standalone: exit 1, 1568 s, – GB; Finished with result: oom-kill → then nanoda trace from 290000, 56G: exit 1, 1572 s, – GB; last start: NANODA-DIAG start 295251 OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFiber.field at 961 s rss 4.7 GB; slow: 0; Finished with result: oom-kill | see notes |
| 51 | HoffmanBasis | earlier | OK; nanoda accepts; Lean 4.35 accepts | 405 s | 7.1 GB | – | **both kernels accept** |
| 52 | MinimalFourTermException | earlier | exit 1: comparison stops on a helper (proof-only / universe names); kernels not run | 77 s | 4.7 GB | variant: exit 0, 265 s, 14.2 GB; OK; nanoda kernel accepts the solution; Lean default kernel accepts the solution | **both kernels accept** (variant) |
| 53 | ZagierMZV | earlier | OK; nanoda accepts; Lean 4.35 accepts | 401 s | 6.5 GB | – | **both kernels accept** |
| 54 | RiemannZetaValues | earlier | OK; nanoda accepts; Lean 4.35 accepts | 407 s | 7.0 GB | – | **both kernels accept** |
| 55 | CurvePeriodApproximation | earlier | OK; nanoda accepts; Lean 4.35 accepts | 401 s | 6.8 GB | – | **both kernels accept** |
| 56 | CurvePeriodSubspace | earlier | OK; nanoda accepts; Lean 4.35 accepts | 402 s | 7.0 GB | – | **both kernels accept** |
| 57 | PiPolynomialApproximation | earlier | OK; nanoda accepts; Lean 4.35 accepts | 400 s | 6.6 GB | – | **both kernels accept** |
| 58 | ExponentialPowers | earlier | OK; nanoda accepts; Lean 4.35 accepts | 430 s | 7.0 GB | – | **both kernels accept** |
| 59 | TranscendentalExpExp | earlier | OK; nanoda accepts; Lean 4.35 accepts | 431 s | 6.9 GB | – | **both kernels accept** |
| 60 | FourExponentials | earlier | OK; nanoda accepts; Lean 4.35 accepts | 402 s | 6.5 GB | – | **both kernels accept** |
| 61 | ComplexFourExponentials | earlier | OK; nanoda accepts; Lean 4.35 accepts | 402 s | 6.6 GB | – | **both kernels accept** |
| 62 | ComplexLogarithms | earlier | OK; nanoda accepts; Lean 4.35 accepts | 399 s | 6.6 GB | – | **both kernels accept** |
| 63 | PadicLogarithms | earlier | OK; nanoda accepts; Lean 4.35 accepts | 206 s | 4.5 GB | – | **both kernels accept** |
| 64 | AlgebraicIndependenceEPi | earlier | OK; nanoda accepts; Lean 4.35 accepts | 434 s | 7.0 GB | – | **both kernels accept** |
| 65 | AlgebraicIndependenceExpPi | earlier | OK; nanoda accepts; Lean 4.35 accepts | 433 s | 7.0 GB | – | **both kernels accept** |
| 66 | SchanuelDiscrepancies | earlier | OK; nanoda accepts; Lean 4.35 accepts | 556 s | 9.4 GB | – | **both kernels accept** |
| 67 | PadicSchanuel | earlier | OK; nanoda accepts; Lean 4.35 accepts | 551 s | 9.3 GB | – | **both kernels accept** |
| 68 | Schanuel | earlier | OK; nanoda accepts; Lean 4.35 accepts | 558 s | 9.4 GB | – | **both kernels accept** |
