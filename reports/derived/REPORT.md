# New theorems derived from OpenAI's abc, Schanuel, RH and π-exponent proofs (Lean, kernel-checked)

Date: 2026-12-14. Written by the checking session; nothing here is from OpenAI's repository.
Question being answered: "are there other things that can be done with these proofs? Other proofs than abc?"

Rounds 1–2: nine files. Round 3 adds six (cubefull pairs, exponential towers, explicit abc bounds, RH ⇒ Lindelöf, Cookson Hills, the generalized Flint Hills series). In rounds 1–2 each file derives a classical consequence that is an **open problem without abc / Schanuel** (RECALLED) and is **not in OpenAI's repository**: no hit for these names in its Lean files or its 779 preprint titles. For Schanuel, the paper states the five-constant corollary in TeX only (`main.tex:227–230`); none of it is in its Lean. Each is derived from OpenAI's kernel-checked `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` or `OAI.NumberTheory.Transcendence.schanuel`.

## Round 1 (pilots, main session + three agents)
| File | Theorem | Statement |
|---|---|---|
| `Brocard.lean` (177 lines) | `G9Derived.Brocard.brocard_finite` | `{n : ℕ \| ∃ m, n ! + 1 = m ^ 2}.Finite`: Brocard's equation has finitely many solutions (known: n = 4, 5, 7) |
| `PowerfulTriples.lean` (183 lines) | `G9Derived.PowerfulTriples.powerful_triples_finite` | `{n \| Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2)}.Finite`, where `Powerful n := 0 < n ∧ ∀ p prime, p ∣ n → p² ∣ n`: only finitely many runs of three consecutive powerful numbers (Erdős conjectured there are none) |
| `FermatCatalan.lean` (233 lines) | `G9Derived.FermatCatalan.fermatCatalan_finite` | the set of power triples (x^p, y^q, z^r) with x^p + y^q = z^r, x, y, z, p, q, r > 0, gcd(x, y) = 1 and 1/p + 1/q + 1/r < 1 is finite: the finiteness part of the Fermat–Catalan conjecture |

## Round 2 (three agents; every file re-checked by the main session)
| File | Main theorems | Statement |
|---|---|---|
| `Pillai.lean` (282 lines) | `G9Derived.PillaiEq.pillai_finite`, `perfPow_pairs_finite`, `perfPow_gaps_finite` | for each k ≥ 1, `{(a,b,x,y) \| a,b,x,y ≥ 2 ∧ b^y = a^x + k}` is finite (Pillai's conjecture); only finitely many perfect powers n have n + k a perfect power; for every G only finitely many perfect powers are followed by another within distance G (gaps between perfect powers tend to infinity) |
| `NonWieferich.lean` (262 lines) | `G9Derived.NonWieferichPrimes.nonWieferich_infinite` | `{p \| p.Prime ∧ ¬ p^2 ∣ 2^(p-1) - 1}.Infinite` (Silverman 1988) |
| `ErdosWoods.lean` (176 lines) | `G9Derived.ErdosWoodsThree.erdosWoods_three_finite` | `{(x,y) \| 1 ≤ x < y ∧ ∀ i ≤ 2, rad(x+i) = rad(y+i)}.Finite` (Erdős–Woods with three terms, finitely many exceptions; Langevin) |
| `NagellLjunggren.lean` (281 lines) | `G9Derived.NagellLjunggrenEq.nagellLjunggren_finite` | `{(x,y,n,q) \| x,y ≥ 2, n ≥ 3, q ≥ 2, (x−1)·y^q + 1 = x^n}.Finite`, i.e. (x^n−1)/(x−1) = y^q has finitely many solutions (known: (3,11,5,2), (7,20,4,2), (18,7,3,3), all checked as members) |
| `WeakHall.lean` (304 lines) | `G9Derived.HallWeak.weakHall` | ∀ ε > 0 ∃ c > 0, for coprime x, y > 0 with x³ ≠ y²: c·x^(1/2−ε) ≤ \|x³ − y²\| (Hall's conjecture, coprime form) |
| `SchanuelConstants.lean` (502 lines) | `G9Derived.SchanuelConstants.eight`, `five`, `e_pi_logpi`, `e_pi`, `pi_log2_two_pow_pi` | e, π, log π, e^π, e^e, π^e, π^π, e^{π²} are algebraically independent over ℚ; also the paper's five (e, π, log π, e^π, π^e), and π, log 2, 2^π. Includes a reusable transfer lemma: if z is ℚ-linearly independent and every z_k and exp z_k is algebraic over ℚ(y) (|y| = |z|), then Schanuel ⇒ y algebraically independent |

## Round 3 (four agents; every file re-checked by the main session; reports `reports/gen9/G9-DR01`…`DR04`)
| File | Main theorems | Statement | Conditional part draws on |
|---|---|---|---|
| `CubefullPairs.lean` (151) | `G9Derived.CubefullPairs.cubefull_pairs_finite` | `{n \| Cubefull n ∧ Cubefull (n+1)}.Finite`, where `Cubefull n := 0 < n ∧ ∀ p prime, p ∣ n → p³ ∣ n` (abc, ε = 1/4, gives n < K¹²) | Mathlib plus PowerfulTriples |
| `SchanuelTower.lean` (368) | `e_tower3`, `e_tower3_real`, `e_tower4`, `tower_algebraicIndependent`, `piTower_algebraicIndependent`, `pi_tower3` | e, e^e, e^(e^e) are algebraically independent over ℚ (in ℂ and ℝ), and so is every finite e-tower; π, e^π, e^(e^π), … likewise | Mathlib plus SchanuelConstants |
| `ExplicitBounds.lean` (648) | `brocard_explicit(_numeral)`, `powerful_triples_explicit`, `erdosWoods_three_explicit`, `fermatCatalan_explicit`, `pillai_explicit`, `weakHall_explicit` | explicit bounds from OpenAI's effective abc (`explicit_abc_bound`, constant `cutoff δ = 3^2^(2^(2^N))^50)^3`). For example, every Brocard solution has n < 8·2^(2^(2^256000)^50)^3 + 106483. All bounds are five-level towers | Mathlib plus the round-1/2 files (the `_of_explicit` lemmas) |
| `Lindelof.lean` (942) | `lindelof`, `lindelof_uniform` (from `lindelof_of_RH`, `lindelof_uniform_of_RH`) | ∀ ε > 0 (real) ∃ C > 0, ∀ σ ≥ 1/2, \|t\| ≥ 1: ‖ζ(σ+it)‖ ≤ C\|t\|^ε. RH ⇒ Lindelöf, instantiated with OpenAI's `riemannHypothesis` | **Mathlib plus its own file only** (Borel–Carathéodory, Hadamard three circles, a Mathlib-only growth bound ‖ζ‖ ≤ 35\|t\|) |
| `CooksonHills.lean` (212) | `cooksonHills`, `flintHills` | Σ 1/(n³cos²n) converges; via \|cos n\| ≥ \|sin 2n\|/2 it reduces to Flint Hills; it needs only μ(π) < 5/2 | Mathlib plus six general `OAI.NumberTheory.PiExponent.Analysis` modules (summation and spacing lemmas, not the π-specific ones) |
| `SinSeries.lean` (602) | `summable_iff`, `lt_of_summable` | Σ 1/(n^a\|sin n\|^b) converges ⇔ a > max(1, b), for all real a and real b ≥ 0 (OpenAI's TeX states it for a, b > 0). The divergence half is unconditional and Mathlib-only | the same five general Analysis modules |

## How each file is built
- **Two-step structure.**
  - `AbcHyp` (or `SchanuelHyp`) is a Mathlib-only copy of the statement, with `n.primeFactors.prod id` for the radical.
  - The theorem `…_of_abc (h : AbcHyp)` / `…_of_schanuel` derives the consequence using **Mathlib only**.
  - The hypothesis is then discharged by OpenAI's theorem. `rfl`/`Iff.rfl` examples tie `AbcHyp` to OpenAI's `radical`.
- **Mathlib-only, checked mechanically.** `DepsTool.lean` defines `#g9_deps`, which walks the full transitive constant closure (types and values) of a theorem and lists every source module outside Mathlib/core. Run in `DepsCheckAbc.lean` and `DepsCheckSchanuel.lean` (compiled, `derived_build3.log`):
  - every conditional theorem (12 checked) draws only on Mathlib plus its own file (17,000–46,500 constants each);
  - the controls `brocard_finite` and `eight` show OAI modules (100,520 and 177,078 constants), so the check sees library constants.
- **Axioms.** Every theorem is pinned with `#guard_msgs in #print axioms` to `[propext, Classical.choice, Quot.sound]`. That covers the conditional theorems, `abcHyp`/`schanuelHyp` and the final theorems. Negative controls (copies with a wrong pin) fail with exit 1 (run by the agents).
- **Sanity examples** (non-vacuity), among others:
  - Brocard 4, 5, 7.
  - Pillai (2,3,3,2) for k = 1 and (3,2,2,4), (181,2,2,15) for k = 7.
  - Non-Wieferich: 3 and 5 are in the set. 1093 and 3511 are not; these two use `decide +kernel`, which is kernel evaluation of 2^1092 with Lean's built-in GMP arithmetic, not `native_decide`. No main theorem depends on them.
  - Erdős–Woods: (2,8) and (6,48) agree for two terms but not three.
  - All three known Nagell–Ljunggren solutions.
- **Ineffective.** The bounds are not explicit, because K comes from the ineffective abc form. OpenAI's explicit abc (tower constant) would make them explicit in principle but useless for search.
- **Proof ideas** for round 1 are in the file headers. Round 2 follows the sketches in `reports/gen9/G9-CQ01_consequences_of_checked_theorems.md`. Deviations:
  - integer-power bookkeeping instead of rpow (Pillai ε = 1/6, Nagell–Ljunggren ε = 1/20);
  - a membership form of the Schanuel transfer lemma;
  - log π irrational proved from the transcendence of π over ℚ(e).

## Finding: OpenAI's abc and Schanuel libraries cannot be imported together
A file importing both fails: `environment already contains 'OAI.NumberTheory.Transcendence.Hermite.jets'`. The modules `OAI.NumberTheory.Transcendence.Hermite` (in the abc closure) and `OAI.NumberTheory.Transcendence.Exponential.ME.Hermite` (in the Schanuel closure) are byte-identical copies at different paths. This is harmless for soundness, but the two developments are mutually incompatible Lean environments, hence the two dependency-check files.

## Checks run by the main session
| Check | Result |
|---|---|
| Text scan: sorry, admit, axiom, native_decide, implemented_by, extern, set_option, unsafe, opaque, run_cmd, ofReduceBool | none (DepsTool's `elab` command is my own tooling) |
| Statements read against the intended theorems | as intended (tables) |
| `G9-H07` re-run of each file | lean exit 0, no output (round 1: 3.7–4.7 s; round 2: 6–62 s under load) |
| Sandboxed compile | `derived_build.log` (round 1), `derived_build2.log` (all nine; the first DepsCheck failed with the import clash above), `derived_build3.log` (dependency checks): exit 0 |
| Kernel replay, as compiled | round 1: `tools/replay_derived/` 3/3 ok; all 12 derived and dependency-check modules: `tools/replay_mx/` (run together with the 948 matrix modules) 960/960 ok, 0 failed |
| Round 3: G9-H07 re-run of the six files | lean exit 0. Only message: an unused-`push_cast` linter warning in Lindelof.lean:309. Axiom lines all [propext, Classical.choice, Quot.sound] |
| Round 3: sandboxed compile | `derived_build4.log`: 6 files plus 4 dependency-check files, exit 0 after 110 s |
| Round 3: `#g9_deps` (`DepsCheckR3{Abc,Schanuel,Lindelof,Pi}.lean`) | conditional theorems as in the round-3 table (17,000–60,000 constants). The controls `cubefull_pairs_finite`, `brocard_explicit`, `e_tower3`, `lindelof` and `cooksonHills` show OAI modules (100k–177k constants) |
| Round 3: kernel replay | `tools/replay_r3/` (run together with the 1,623 R3 challenge modules): **1,629/1,629 ok**, including all six round-3 derived files |

## Caveat
These are theorems *relative to OpenAI's Lean development*. They are exactly as trustworthy as OpenAI's abc and Schanuel proofs as checked here: statement match, standard axioms, and a kernel replay by my own replay tool. They are not yet confirmed by an independent kernel (nanoda / lean4lean) or by OpenAI's Comparator, which needs Linux.
