# VPVNP (VP ≠ VNP over every field): check report

Date: 2026-12-14. Written by the checking session; nothing here is from OpenAI's repository.
Challenge: `ComparatorChallenges/VPVNP.{json,lean}` (family 379: "Paths, trees and grids separate Valiant's hierarchy", "Circuit lower bounds for Hamiltonian cycle and the permanent", "Euclidean geometry in the asymptotic spectrum of tensors", all Nov 24, 2026).

## What is claimed (statement read by the main session)
`OAI.Computability.VPVNP.Standalone.vp_ne_vnp (F) [Field F] : IsVP ≠ IsVNP`, as predicates on families `p : (n : ℕ) → MvPolynomial (Fin n × Bool) F`. The definitions are in the challenge file and use Mathlib only:
- `Computes s p`: a table of `s` binary gates (+, −, ×) whose operands are variables, scalars (free) or earlier gates, with `p` available at the end.
- `PFamily`: number of variables and total degree polynomially bounded.
- `IsVP`: `PFamily` and polynomial-size `Computes`.
- `IsVNP`: `PFamily` and `p n = ∑_{y : W n → Bool} g n(x, y)` for a VP family `g` with polynomially many witness variables.

These are Valiant's standard nonuniform classes, with arbitrary field constants. This is the algebraic analogue of P vs NP, and it is open (RECALLED).

## Checks
| Check | Result |
|---|---|
| Import closure + red-flag scan (G9-H01, over repo + patched packages) | 3,248 files: 3,190 in-tree OAI + 14 complexitylib + 13 cslib + 31 lemmata; outside: Mathlib, Lean, Std, Batteries. Only red flags: the challenge `sorry`; 45 `local macro` tactic shorthands (no `elab`, `syntax`, `run_cmd`, `initialize` in the text) |
| Outside packages | fetched as pinned tarballs into `../deps/{complexitylib,cslib,lemmata}/` (`src/` pristine, `patched/` after `patch -p1` with the repo's `patches/*-lean4341.patch`, read in full: import renames for this Mathlib, proof-script repairs, removal of a lake artifact-cache setting; no red flags). Only closure files copied; lakefile gives each library its upstream `autoImplicit` |
| Sandboxed build (`vp_build.log`) | exit 0, 4,264 s, memory peak 54 GB; only warning: the challenge `sorry` |
| Statement comparison (G9-H05, `compare_VPVNP.log`) | MATCH 1/1 (6 challenge-declared constants compared; universe names agree) |
| Audit without the challenge (`audit_vp_nochallenge.log`) | 3,247 modules, 73,230 theorems, 50,007 definitions, 0 axioms declared, 0 unsafe; `sorryAx` not referred to; outside axioms only `propext`, `Classical.choice`; no `ofReduceBool` / `trustCompiler` / `reduceBool` / `reduceNat`; exported vs full data consistent (4,136 compared, 0 differences). 1 opaque: `Cslib.Logic.Modal.ext._@…_hyg.3` in `Cslib.Tactic.GrindAttrs`, the extension handle created by core Lean's `register_grind_attr modal` (tooling, not mathematics) |
| Unpacked meaning (`Check/VpUnpack.lean`, G9-H07 exit 0, pin passes) | `G9Vp.vp_subset_vnp`: every VP family is VNP (empty witnesses), in OpenAI's own definitions. `G9Vp.exists_vnp_not_vp`: ∃ p over `Fin n × Bool`, `IsVNP p ∧ ¬ IsVP p`; axioms `[propext, Classical.choice, Quot.sound]` |
| Kernel replay, as compiled (`tools/replay_vp/`, `tools/replay_vp_heavy/`) | **3,248/3,248 ok**, 0 failed |

## Kernel replay
G9-H11 "as compiled" replay of all 3,248 modules (including the challenge file): 12 workers × 16 GB, idle limit 300 s, guard 150 GB (not tripped). Result after two passes (1,504 s): 3,247 ok, 0 failed, 1 kicked by the watchdog, `OAI.Computability.VPVNP.CompressorShrinkPassSegments` (173 lines, 478 s to compile). Replayed alone (1 worker, 120 GB, idle 3,600 s): ok, 51 constants, 236 s. Total: **3,248/3,248 ok**.

## Assessment
Lean, as run here, accepts OpenAI's proof that VP ≠ VNP over every field, in Valiant's standard nonuniform model. Every check available on macOS passes: statement match, standard axioms, VP ⊆ VNP shown in their definitions, and the as-compiled kernel replay. What remains, as with abc and ω: an independent kernel (nanoda / lean4lean), OpenAI's Comparator on Linux, and mathematical review of the papers.

## Notes
- The solution `Standalone.vp_ne_vnp` reduces to an internal `VPVNP.vp_ne_vnp` (classes in `OAI/Computability/VPVNP/Classes.lean`) through `Valiant.Project.isVP_iff` / `isVNP_iff`. The challenge-facing definitions sit in `Valiant/ProjectModel.lean`, which G9-H05 compared constant by constant.
- OpenAI's docs (`lean/docs/379.md`) also claim, in Lean, VF ⊊ VBP ⊊ VP (challenge `ArithmeticHierarchy`, 21,408 files, not checked here). They also claim an explicit VNP-complete family, homogeneous of degree n and multilinear in 2n variables, with circuit size > n^C for every C, uniformly in each characteristic.
