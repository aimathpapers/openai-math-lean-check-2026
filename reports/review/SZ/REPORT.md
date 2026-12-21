# SiegelZeros check — "no Landau–Siegel zeros" (2026-12-13)

Written by the checking session. Repository under test: `github.com/openai/math` at `0a7d702`
(clone unchanged, `git status` clean). Challenge `lean/ComparatorChallenges/SiegelZeros.{lean,json}`;
solution module `OAI.NumberTheory.SiegelZeros.Main`; paper
`preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026` (OpenAI, 1 Oct 2026, 774 lines of
TeX, paper.tex sha256 b011ba9c1f55ee21…).

## Statement (challenge, Mathlib-only file)

∃ c > 0, ∀ q ≥ 3, ∀ χ : DirichletCharacter ℂ q, χ primitive, χ ≠ 1, all values real →
∀ β ∈ (0,1), `χ.LFunction β = 0` → c ≤ (1 − β) log q.

This is the logarithmic Landau–Siegel zero statement, in exactly the form of the paper's Theorem 1
(paper.tex lines 66–73). No explicit c, nothing about computability of c (docs/003.md says so too).

## Results (PROVED-IN-LEAN unless stated)

| Check | Result |
| --- | --- |
| Import closure (G9-H01, text only) | 306 OAI files (70,124 lines) + 12 files created by `lean/patches/PrimeNumberTheoremAnd-lean4341.patch` under `PrimeNumberTheoremAnd/SiegelZeros/` (not upstream; NOTICE credits PrimeNumberTheoremAnd, Kebekus, Cipollina). Those 12 import only Mathlib and each other. Red-flag scan: 0 sorry / axiom / native_decide / reduceBool / implemented_by / extern / unsafe / opaque / #eval / macro / elab / csimp. 8 files import `Lean.Elab.Tactic.Omega` (only for `omega`). |
| Staging | 306 files copied byte-identical (cmp); 12 patch files extracted with `scripts/gen9/G9-H12_extract_patch_files.py` (refuses anything but pure file creations; line counts checked against hunk headers). Patch sha256 0890432340c00259…. |
| Build (G9-H03, no-network sandbox, upstream Mathlib d13f23b only) | exit 0, 358 s, 9,242 jobs. Only warnings: the challenge file's two `sorry`s. Slowest file 84 s. |
| Statement comparison (G9-H05 / tools/Compare.lean) | Both theorem names: statement identical to challenge; 46 Mathlib/Lean constants reached, same source modules; RESULT: MATCH. |
| Own phrasing (`Check/SiegelStatementOnly.lean`, imports only Mathlib) | `NoSiegelZeros`: "real" written as χ² = 1, conclusion as β ≤ 1 − c/log q. Sanity checks compiled: `LFunction χ = LSeries χ` on Re s > 1 and `LFunction χ` entire for χ ≠ 1 (so it is the analytic continuation); the quadratic character mod 3 is primitive, ≠ 1, χ² = 1 (hypotheses satisfiable — not vacuous for a formal reason). |
| Closure (`Check/SiegelClosed.lean`) | `NoSiegelZeros` proved from each of the two OAI theorems; `#guard_msgs in #print axioms` pins both to exactly [propext, Classical.choice, Quot.sound]. |
| Axiom audit (tools/Audit.lean, reads .olean data directly) | 320 proof + check modules: 6,710 theorems, 1,153 definitions, 0 axioms declared, 0 unsafe, 0 opaque; no reference to sorryAx, ofReduceBool, reduceBool, trustCompiler; outside axioms referred to directly: propext, Classical.choice. (With the challenge file included, sorryAx appears — from its two `sorry`s only.) |
| Kernel replay (tools/Replay2.lean via G9-H11 watchdog, 12 procs × 16 GB cap) | 321/321 ok, 0 failed, 0 kicked, guard not tripped, 244 s; 7,896 declarations re-checked (= audit count + 2 challenge constants). All modules are plain (non-module-system) files, so this equals the stock leanchecker method. Logs `tools/replay_siegel/`. |

## Not done / caveats

- Same kernel as the compiler (Lean 4.34.1 C++ kernel). No independent kernel (nanoda / lean4lean); Comparator itself not run (Linux only).
- Trust in Mathlib's definitions `DirichletCharacter.LFunction`, `IsPrimitive`, `conductor` (sanity-checked above, not audited).
- Mathematics of the paper: READ, not verified. The argument (8 pages): a real zero with (1−β)log q → 0 forces almost all log-weighted prime mass up to q^γ onto primes with χ(p) = −1 (Lemma 2, Hadamard product); an interpolation determinant Δ over K = Q(√d, √2) on the box {0..N−1}⁴, rows θ^{α1} σ(θ)^{α2} στ(θ)^{α3} chosen greedily by the weight α1 + H(α2+α3), is nonzero (interpolation lemma via a nearest-lattice-point argument); Frobenius θ^p ≡ σθ or στθ mod p at χ(p) = −1 primes gives p^{Σ⌊α1/p⌋} | Δ; Hadamard's inequality gives the size bound; log U vs (3/4) log U (U = N^{4/3}) gives 1 ≤ 7/8. The Lean names (WeightedTorusJets, Bezout boundary) match the paper's remark that the rows are a rectangular multiplicity estimate on the torus.
- Granville, arXiv:2611.40179 (30 Nov 2026) describes "OpenAI's proof that there are no Siegel zeros" (abstract verified earlier; paper not read).

## Files

`build_abc/PrimeNumberTheoremAnd/SiegelZeros/` (12), `build_abc/OAI/NumberTheory/SiegelZeros/` (306),
`build_abc/ComparatorChallenges/SiegelZeros.{lean,json}`, `Check/SiegelStatementOnly.lean`,
`Check/SiegelClosed.lean`, `tools/siegel_modules.txt`, `siegel_build.log`, `siegel_check.log`,
`audit_siegel.log`, `audit_siegel_nochallenge.log`, `tools/replay_siegel/`. lakefile.toml gained a
`PrimeNumberTheoremAnd` lean_lib (commented).
