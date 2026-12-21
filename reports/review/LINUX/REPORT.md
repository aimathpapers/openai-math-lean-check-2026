# Comparator + nanoda on Linux (Framework desktop), 2026-12-18

Requested by the user on 2026-12-18: copy the build folder to their Framework Linux desktop and run the official
checker (Comparator) together with an independent kernel (nanoda) on the challenges already checked on the Mac.

## Machine and access

- Framework desktop (AMD Ryzen AI Max 300 series, 32 threads, 125 GB RAM of which ~60 GB were free; the rest is
  held outside any process, probably reserved for the integrated GPU), Ubuntu 24.04.4, Linux 7.0.0-28,
  systemd 255, Landlock ABI v8, `vm.max_map_count` = 1,048,576.
- Reached over Tailscale SSH (check mode; the user approved the login). Nothing was installed system-wide and no
  shell start-up file was changed. Everything lives in `~/openai_math/`:
  `build_abc/` (the copy), `challenges/` (the repository's challenge JSONs and `.lean` files, as data),
  `configs/` (my run configs), `tools/`, `logs/`, `fw_comparator.sh`, `fw_batch.sh`.

## Tools (all built from source on the Framework, `~/openai_math/tools/setup.log`)

| Tool | Version | Notes |
|---|---|---|
| Lean | v4.34.1 (commit `5045d00`) for the project; v4.35.0 (`eb6cafb`) for Comparator | via elan, `ELAN_HOME` inside `tools/` |
| Comparator | `leanprover/comparator` @ `865edc1` (2026-10-14), toolchain v4.35.0 | README: deprecated in favour of core `lake comparator` / `lake check` from v4.35.0; the project is on v4.34.1, so the standalone tool is the right one |
| lean4export | tag `v4.34.0` (`076e8e5`) rebuilt with v4.34.1 | must read the project's v4.34.1 `.olean` files; the commits between this tag and the revision Comparator parses (`5a9a355`) are toolchain bumps only; both write export format 3.1.0 |
| landrun | `Zouuup/landrun` @ `573aa72` (main), Go 1.27.5 | README requires the main branch |
| nanoda | `ammkrn/nanoda_lib` @ `7aa17cf` (0.4.33), Rust 1.100.1, `cargo build --release` | independent type checker written in Rust |

So each solution is accepted only if **two kernels** accept it: nanoda, and the Lean v4.35.0 kernel compiled into
Comparator. Both differ from the v4.34.1 kernel that compiled the proofs on the Mac.

## Sandbox

- Comparator's own sandbox: `lake build` of the challenge and solution modules and both `lean4export` runs go
  through landrun (read-only project, writes only to `.lake`, no network).
- Its README requires an extra guard on Linux < 7.1:
  `systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user`. I used
  `RestrictAddressFamilies=~AF_UNIX AF_INET AF_INET6`, because landrun on this kernel does not enforce its
  UDP and UNIX-socket rules (it warns). Checked inside such a unit: TCP and UDP sockets for UNIX, IPv4 and IPv6
  are all refused (errno 97).
- Memory: `MemoryMax=56G`, `MemorySwapMax=0`; time: `RuntimeMaxSec=14400` per challenge. The cap is enforced
  (a 1 GB test unit was OOM-killed at 1.0 G). `lake env` and landrun children stay in the unit's cgroup. systemd
  255's end-of-run "Memory peak" line is wrong for these units (it printed 256 K after a 2 GB allocation), so
  the wrapper prints the cgroup's own `memory.peak` (`CGROUP-PEAK-BYTES`).
- Run configs: each is the repository's JSON with `"enable_nanoda": true` added or forced. Nothing else is changed:
  the same theorem names, the same `definition_names`, the same `permitted_axioms`
  (propext, Quot.sound, Classical.choice).

## Copy of the build folder

- 224 GB, 738,849 files. 215 GB of it is `.lake/build`: 37 GB of `.olean`-side files and **178 GB of generated C
  code** (`.lake/build/ir`).
- Lake on Linux treats the Mac-built `.olean` files as up to date (Mathlib: "All targets up-to-date (2645 jobs)"),
  but it counts an OpenAI module as out of date while that module's `.c` file is missing. So the C code had to be
  copied too.
- Final dry-run comparison: everything identical except 16 files Lake or git rewrote on Linux (compiled
  lakefile, package `.git/index`) and one symlink's permissions.
- One stream (openrsync with `--relative`) placed 52 GB one directory too deep. It was moved into place on the
  Framework before any run; the final comparison above is after that.
- Comparator's own `lake build` steps print "Replayed …" / "Build completed": nothing was recompiled on Linux, so
  these runs check the Mac-built `.olean` files. Comparator's README accepts a fully pre-built `.lake` "obtained
  through other means and without compromising your checking environment". Ours was built in my macOS sandbox
  (no network, writes only inside the build folder), from solution files with zero red flags in the text scans.

## Results

**Context added 2026-12-21, after these runs:** other independent checks have been published.
- A. Sutherland (https://math.mit.edu/~drew/) checked the abc, ERH, Schanuel, Leopoldt, Vojta, Zilber–Pink and
  other families with `lake comparator` v4.36 and several kernels on 192-core, 384 GB machines. Every challenge
  passes, EffectiveZilberPink included: default kernel 3 h 12 min, nanoda 10 min.
- M. Rubinstein checked ERH on 12 December.
- Bulk Comparator runs on October snapshots cover most of the other challenges here.
- OpenAI's commit `d8a83e9` (15 December) edited challenge files to remove the auxiliary-proof mismatches that we
  handled with the proof-irrelevant variant. That Comparator limitation is known (comparator issue 59).
- nanoda pull request 71 (open) removes the eager `let` substitution behind the SmoothPoincareClearing rejection,
  but its write-up reports only performance failures.
- The full-body blow-up matches Lean issue 17213.
- We found no other public check of VPVNP, YamabeFamily, ErdosReciprocal or SmoothPoincareClearing.
- Details and links: `publication/paper/main.tex`, §1 and the appendix.


**Summary.** 68 challenges: CriticalZ3, ClassicalABC and the 66 from rounds R3–R7 and the earlier number-theory and
transcendence rounds. Here "both kernels accept" means Comparator printed "Your solution is okay!", with
"nanoda kernel accepts the solution" and "Lean default kernel accepts the solution" in the same log.

| Outcome | Count | Challenges |
|---|---|---|
| Unmodified Comparator, default settings: both kernels accept | **59** | all except the 9 below |
| Unmodified Comparator, nanoda with a 1 GiB thread stack: both kernels accept | 3 | PeriodicGroup, LogspaceEquality, SubexponentialSAT. With the default 32 MiB stack, nanoda overflowed while the Lean kernel accepted. |
| Proof-irrelevant Comparator variant: both kernels accept | 4 | TruncatedVojta, UnboundedVojta, EffectiveVojta, MinimalFourTermException. The unmodified Comparator stops on proof-only differences in helpers; see below. |
| Unmodified Comparator: Lean v4.35.0 kernel accepts; nanoda accepts all but one theorem | 1 | SmoothPoincareClearing. "Your solution is okay!" with `enable_nanoda: false` (7 h 59 min, peak 34.6 GB). nanoda rejects one private theorem because of how nanoda handles `let`; Lean's own kernel accepts that theorem and rejects it once the `let`s are substituted the way nanoda does. nanoda alone, skipping only that theorem, accepts the other 370,660 declarations (8 h, peak 54.0 GB). See the paragraph below. |
| Open | 1 | EffectiveZilberPink: under the variant, the comparison and the axiom check pass. Then nanoda is OOM-killed at 56 GB, with 4 threads (827 s) and with one worker (1,745 s); Comparator itself holds both exports in memory meanwhile. Round four: the Lean v4.35.0 kernel alone (746 s) and nanoda alone, outside Comparator (1,568 s, after 295,000 of 332,761 declarations), were also OOM-killed at 56 GB. Cause: one 13-line lemma, `CohomologyFiber.field`, on which both kernels' equality search explodes once every definition body is visible, as in Comparator's export. With imports loaded as the compiler loads them, Lean's kernel accepts it in seconds. See the paragraph below. |

The Lean v4.35.0 kernel has not rejected any of the 68. It has accepted 67. On EffectiveZilberPink it ran out of
memory at the 56 GB cap.
nanoda has accepted 66 of the 68, and every declaration of SmoothPoincareClearing but one. Its only rejection is
that one theorem, explained below. On EffectiveZilberPink it ran out of memory at 56 GB.

**SmoothPoincareClearing: the Lean v4.35.0 kernel accepts the whole challenge. nanoda rejects one theorem because of
how it handles `let` (shown below with Lean's own kernel).**
- First run, 4 workers: OOM-killed at 56 GB after 28 min, inside nanoda.
- Second run, one worker, 1 GiB stack, 4 h limit: nanoda's worker panicked with
  `assertion failed: self.def_eq(u, v)` in `assert_def_eq`. That is nanoda's way of saying it could not show two
  terms definitionally equal. The unit was stopped at the 4-hour limit. The log does not name the declaration, and
  the Lean kernel step never started.
- Third run, `tools/nanoda_diag/`. Its checking logic is unchanged; it adds progress lines and, on failure, prints
  the declaration's name. nanoda checked 300,000 of the 370,661 declarations in 11,315 s, then rejected
  `_private.OAI.Geometry.ExoticSphere.SlotAction.BaseChange.0.OAI.Geometry.ExoticSphere.SlotAction.PolynomialAction.baseChange_fixed`.
  This is a private theorem at `OAI/Geometry/ExoticSphere/SlotAction/BaseChange.lean:456` (log:
  `logs/SmoothPoincareClearing.diag.log`; peak 38.6 GB).
  - Its proof builds the two halves of `DerivedBimodule.TwoSidedBaseChange w` with `Compare.fst` and
    `Compare.snd`. It proves their `pay` hypotheses by `(by intros; rfl)`, which asks the kernel to unfold
    `DerivedBimodule.barAugmentation w` until both sides match.
  - The public theorem `PolynomialAction.baseChange` (line 481) is the only place that uses it.
- What Comparator did after nanoda's panic. I first misread this as a stall, so here is the corrected reading.
  - The log shows "Running nanoda kernel on solution", then the panic. It shows neither "nanoda kernel rejected the
    solution" nor "Running Lean default kernel on solution". Comparator's code (`verifyMatch` in `Main.lean`)
    prints both and then runs the Lean kernel in-process.
  - Comparator's own output is buffered. It reaches the log only when Comparator starts a child process that shares
    its output (`lake build`, nanoda), or when Comparator exits. This shows in the line order of every log:
    "Building …" appears before the `landrun` line of its build, but "Exporting …" appears only after the `landrun`
    line of its export, whose output Comparator captures. So the missing lines do not show a stall.
  - nanoda kept running after the panic. The unit's CPU time (3 h 20 min 52 s) matches its wall time
    (3 h 20 min 49 s), so a core was busy to the end. At 14:43:09 nanoda had exited, Comparator's CPU time was
    still the 2 min 33 s it had spent before nanoda started, and one Comparator thread was running. So nanoda took
    some minutes to exit after the panic, probably tearing down its 38 GB heap. Comparator had then just begun its
    next step, the Lean kernel.
  - I stopped Comparator at 14:43:25 (exit 143 after 12,050 s), believing it stalled. That cut short the Lean
    kernel step it had just begun. The Lean-only run below does that step in full.
  - The 4-hour run (CPU 3 h 59 min ≈ wall) very likely ended the same way. Its last ~40 minutes were probably
    nanoda's teardown, then Comparator's Lean kernel, ended by the time limit with the output still buffered.
- The Lean v4.34.1 kernel has accepted this module twice on the Mac: when it was compiled, since every declaration
  passes through the kernel, and in the R5 independent replay (`tools/r5_replayed_ok.txt`, line 1,872).
  An earlier draft of this paragraph cited `tools/replayed_ok_as_compiled_all.txt`. That list has no ExoticSphere
  modules.
- Round three (`fw_followups3.sh`), step 1, pinned down the failure.
  - Tool: `tools/nanoda_diag2/`. The checking logic is again unchanged. On failure it prints which call failed and
    both sides. It then reduces both sides to weak head normal form and follows them down to the first argument
    pair it cannot equate, printing their types at each step. `NANODA_DIAG_ONLY` restricts checking to the named
    declarations.
  - Input: a lean4export of the closure of the public `PolynomialAction.baseChange` (16 s, 361 MB). nanoda checked
    only `baseChange_fixed`, since every declaration before it had been accepted in the full run. The failure
    reproduced in 3 s (`probes/r3/nanoda_only.log`).
  - Where it fails: an application argument. In `Compare.fst … (j := FunctorOver.of j)`, the binder expects
    `FunctorOver C D s.obj`. The argument `FunctorOver.of j` has type `FunctorOver C D j.obj`. nanoda cannot show
    `s.obj ≡ j.obj`. Neither side reduces further, and their types are definitionally equal.

**Cause: nanoda's handling of `let`, not the proof.** A read-only Lean probe (`probes/letprobe.lean`, output in
`probes/out/letprobe.log`) shows this.

- The stored proof term has three `let`s, from the tactic block (`let t' : FunctorOverHom A C := FunctorOver.of t`,
  and likewise `i'` and `j'`).
  - Each declared type is `FunctorOverHom X Y`. That is
    `FunctorOver X.toCategory Y.toCategory (fun i => i)` (`OAI/CategoryTheory/DG/ModuleLocalization.lean:504`).
  - Each value's own type is `FunctorOver X Y f.obj`.
  - These categories have objects indexed by `Unit`: the object type unfolds to `PUnit.{1}`. So every `f.obj` is
    a function `PUnit → PUnit`.
- Lean's kernel, asked directly (`Lean.Kernel.isDefEq`, v4.34.1):

  | Pair | Kernel answer |
  |---|---|
  | `s.obj =?= fun i => i` | true |
  | `j.obj =?= fun i => i` | true |
  | `s.obj =?= j.obj` | **false** |

  When one side is a lambda, the kernel eta-expands the other side. Then unit-eta closes the goal: any two
  elements of a structure with no fields are equal. When neither side is a lambda, no rule applies. So the
  algorithm's definitional equality is not transitive here, although the declarative theory proves
  `s.obj ≡ j.obj`.
- Lean's kernel keeps the declared type. Its `let` rule introduces `j'` as a local of type
  `FunctorOverHom C D`, so the binder check becomes `s.obj ≡ fun i => i`, which holds.
- nanoda substitutes the value. Its `infer_let` (`src/tc.rs`, `self.ctx.inst(body, &[val])`) puts the value into the
  body and drops the annotation. The argument's type is then re-inferred as `FunctorOver C D j.obj`, and the check
  becomes `s.obj ≡ j.obj`, which its algorithm, like Lean's, cannot show.
- The decisive test: the probe had Lean's kernel check two copies of the theorem in a scratch environment.

  | Copy | Lean v4.34.1 kernel |
  |---|---|
  | The stored proof term | **accepted** (27 ms) |
  | The same term with every `let` substituted into its body, as nanoda does | **rejected**: "application type mismatch" at `Compare.fst … (FunctorOver.of j)`, the argument nanoda reports |

So the theorem is accepted by the reference kernel and holds in the declarative theory. nanoda's rejection is a
completeness gap in nanoda: it erases `let` annotations, and with eta and unit-eta that can lose typability. This
is the only declaration nanoda has rejected in all 68 runs. Round four ran nanoda over the whole export with only
this theorem skipped, and it accepted every other declaration (step 3 below).

- Round three, step 2: the unmodified Comparator on SmoothPoincareClearing with `enable_nanoda: false`
  (`logs/SmoothPoincareClearing.leanonly.log`). **Result: "Running Lean default kernel on solution.", "Lean default
  kernel accepts the solution", "Your solution is okay!"**, exit 0 after 28,715 s (7 h 59 min; unit CPU time
  7 h 58 min), peak 34.6 GB. The comparison and the axiom check passed again, as in every earlier run.
  - Why it took 8 hours, against 12 minutes for SmoothPoincare (same statement, both kernels): Comparator re-checks
    the whole export on one thread. In the Mac's per-module replay (R3–R7), this challenge's import closure holds
    3,637 OpenAI modules, 65 of which took over 60 s each, together about 4.7 h beyond the ~4 s every module costs.
    The slowest is `OAI.CategoryTheory.HorizontalBar.ExternalProduct` (1,213 s). SmoothPoincare's closure has
    2,616 modules and none over 60 s. (Script: `scripts/closure_times.py`, reading the replay logs in `tools/replay_*/`.)
- Round four (`fw_followups4.sh`), 2026-12-19 23:13 to 2026-12-20 07:58, one job at a time:
  1. EffectiveZilberPink, Lean v4.35.0 kernel only, under the proof-irrelevant variant
     (`fw_comparator_pi_leanonly.sh`; the unmodified Comparator stops before any kernel runs). **OOM-killed at the
     56 GB cap after 746 s** (`logs/EffectiveZilberPink.pileanonly.log`). Comparator's output is buffered and was
     lost with the kill, so the log does not show which step it had reached; by the timing it was past both exports.
  2. EffectiveZilberPink, nanoda alone (`fw_nanoda_standalone.sh`): the same lean4export and target list as
     Comparator (export 170 s, 4.70 GB, peak 25.5 GB), then `nanoda_diag2` with Comparator's nanoda settings and
     one worker. **OOM-killed at 56 GB after 1,568 s** (`probes/r4/EffectiveZilberPink.nanoda.log`). Progress was
     steady to declaration 265,000 of 332,761 (482 s), then slowed: 295,000 at 956 s, then no further progress line
     before the kill. No declaration was rejected before that.
  3. SmoothPoincareClearing, nanoda alone on the full export (154 s, 4.76 GB), skipping only `baseChange_fixed`
     (`NANODA_DIAG_SKIP`). **Accepted: "Checked 370661 declarations with no typechecker errors"**, exit 0 after
     28,843 s (8 h), peak 54.0 GB (`probes/r4/SmoothPoincareClearing.nanoda.log`). The count includes the one
     skipped declaration ("skipped 1"), so 370,660 were checked, among them the ~70,000 that the full run never
     reached. nanoda also printed "1 pretty printer errors: Unable to print axioms": that comes from
     `print_success_message`, which asks for the axioms to be printed with no output configured
     (`src/pretty_printer.rs:385`); it is not a typechecker error, and the permitted-axiom check is part of
     checking.
- Round five, the traced run: `tools/nanoda_diag3` (`scripts/patch_diag3_trace.py`, checking logic unchanged)
  prints every declaration's name, time and memory from index 290,000 on (`scripts/fw_nanoda_trace.sh`, log
  `probes/r4/EffectiveZilberPink.trace.log`). Result below.

**EffectiveZilberPink: both kernels blow up on one lemma when every definition body is visible; with imports loaded
as the compiler loads them, Lean's kernel accepts it in seconds.**
- The traced nanoda run went from declaration 290,000 to 295,250 without any declaration taking over 2 s. It started
  declaration 295,251, `OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFiber.field`, at 961 s with
  4.7 GB resident, and was still on it when the 56 GB cap killed it at 1,572 s.
- The lemma is `OAI/NumberTheory/Transcendence/IteratedPeriods/FrameComparison.lean:38`, 13 lines. Its proof ends
  with `rw [c.lift_comp']; exact ⟨.rfl, .rfl⟩`: the two sides must be shown definitionally equal.
- Lean's own kernel, same machine, same toolchain (v4.34.1), two ways:

  | Environment | Lean v4.34.1 kernel |
  |---|---|
  | Imports loaded as the compiler loads them: a `module` file's imports at the exported level, so bodies the library does not expose stay hidden (`tools/Replay2.lean`, as in R3–R7) | all 35 constants of `FrameComparison`, `field` included, **accepted in 3.6 s**, peak 2.9 GB (`probes/out/replay_fc.log`) |
  | Every body visible, as in a lean4export of the solution, which is what Comparator's Lean step and nanoda check (`scripts/fieldprobe.lean`: plain file, imports in full, kernel check of a copy of `field`) | **OOM-killed at the 14 GB cap within 87 s** (`probes/out/fieldprobe_14G.log`); rerun with a 56 GB cap and 1 h limit: **OOM-killed at 56 GB after 385 s** (`probes/out/fieldprobe.log`), so memory grew steadily at roughly 9 GB a minute, with no sign of levelling off |

  The Mac's results agree: the module compiled in 16 s and passed the as-compiled replay in 7 s
  (`tools/replay_light/pass1/chunk_aaam.log`), and it is not among the 9,894 modules that passed the stock
  (all bodies visible) replay (`tools/replayed_ok_stock_method.txt`).
- Reading: with more definitions transparent, the kernel's lazy unfolding can choose to unfold definitions that
  were opaque during compilation, and here the search explodes before it finds the match. This is a cost of the
  checking setup, not a flaw in the proof. Making a definition transparent only adds definitional equalities, so a
  proof the kernel accepts with some bodies hidden is valid in the full theory. Each hidden body is itself checked
  in its own module.
- What this means for Comparator: its full-export check of EffectiveZilberPink needs far more than 56 GB with
  either kernel, more than any machine available here could give it. (Sutherland reports a pass on 384 GB machines;
  see the context note under Results.) The comparison and the axiom check pass (under the variant), and Lean's
  kernel has accepted, as compiled, all 13,808 OpenAI modules in the closure's import graph on the Mac
  (`tools/replayed_ok_as_compiled_all.txt`; script `scripts/closure_covered.py`). The challenge's
  Comparator verdict stays open.

<!-- TABLE START (generated by make_table.py from logs/SUMMARY.txt and logs/FOLLOWUPS.txt) -->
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
<!-- TABLE END -->

## Comparator rejects five challenges on helper proofs (proof-only differences): first the three Vojta challenges

EffectiveVojta, TruncatedVojta and UnboundedVojta fail Comparator's statement comparison, before any kernel runs:

```
uncaught exception: Const does not match between challenge and target 'OAI.NumberTheory.Vojta.IsOrder._proof_3'
uncaught exception: Const does not match between challenge and target 'OAI.NumberTheory.EffectiveVojta.Generator.height._proof_1'
```

**What Comparator compares** (`Comparator/Compare.lean` @ `865edc1`, lines 36–58, and `Util.lean` `runForUsedConsts`):
it walks every constant reachable from the target statements. Every constant that is not a target must be
*identical* in the two exports (derived `BEq` on `ConstantInfo`), including the **proof** of every helper theorem,
and the walk follows proofs too.

**Probe.** To list *every* difference, not just the first, I wrote a read-only Lean script. It imports one module
and repeats Comparator's walk. For every constant it visits, it records the kind, universe names, `Expr.hash` of
the type and value, and the other fields (hints, safety, `all`, inductive, constructor and recursor data). It ran
once on each side, under the same no-network systemd unit (14 GB cap, <1 GB used, ~6 s each), and builds nothing.
A stdlib Python script (`python3 -I`) then compares the two sides in two modes:
- **strict**: exactly Comparator's rule, but it carries on past mismatches;
- **proof-irrelevant**: helper theorems are compared by name, universes and type only, and their proofs are not
  followed. Definitions, inductives and everything else are still compared in full.

Files on the Framework: `~/openai_math/probes/probe_template.lean`, `probe_run.sh`, `probe_compare.py` and
`out/*.tsv`.

| Challenge | Constants walked (strict) | Strict mismatches | Proof-irrelevant mismatches |
|---|---|---|---|
| TruncatedVojta | 50,909 | 1: `Vojta.IsOrder._proof_3`, proof only | **0** (10,250 walked) |
| UnboundedVojta | 49,855 | 1: `Vojta.IsOrder._proof_3`, proof only | **0** (9,919 walked) |
| EffectiveVojta | 73,386 | 3: `Generator.height._proof_1`, `ModelContact.Graph._proof_1`, `Generator.Realizes._proof_1`, proof only | **0** (10,918 walked) |

The strict mode reproduces both names that Comparator reported first. No target statement differs.

**What the helper proofs are.** I printed them on both sides:

| Helper | Type (identical) | Challenge proof | Solution proof |
|---|---|---|---|
| `IsOrder._proof_3`, `Graph._proof_1`, `Realizes._proof_1` | `∀ {F : Type} [Field F], IsLocalRing F` | `(Field.henselian F).toIsLocalRing` | `ValuationRing.isLocalRing F` |
| `Generator.height._proof_1` | `∀ {F : Type} [Field F], Nonempty (List F)` | `instNonemptyOfMonad`, with nontriviality via `IsRegularLocalRing`/`Field.henselian` | `instNonemptyOfMonad`, with nontriviality via `Field.toEuclideanDomain` |

**Why they differ.** The challenge files begin `public import Mathlib`, so all of Mathlib is in scope, while the
solution modules import narrower sets. Instance search elaborates the same source text and finds different
routes to "a field is a local ring". The source text of `IsOrder` is identical on both sides (checked).

**Assessment.**
- The target statements are unaffected. Up to proof irrelevance, every definition and type reachable from the
  targets is identical. Lean's kernel treats any two proofs of the same proposition as definitionally equal, so
  helper proofs cannot change what a statement means.
- On the published repository as built here, these three challenges do not pass the unmodified Comparator.
  `history.md` mentions that "some Comparator configurations were fixed", so OpenAI may have used a different
  set-up.
- The kernels did not run on these three, because Comparator stops at the comparison. The solution modules
  (`Vojta.Main`, `EffectiveVojta.SolverTheorems`, `Vojta.Unbounded.RelativeTruncatedHeight`) are among the 803
  Vojta modules that passed the Lean v4.34.1 as-compiled kernel replay on the Mac on 2026-12-13
  (`tools/replayed_ok_as_compiled_all.txt`). nanoda and the v4.35.0 kernel still have to be run on them; see
  below.

### EffectiveZilberPink: helper proofs plus universe-parameter names

Comparator stops at `Transcendence.Effective.mkAlgComplex._proof_1`. The same probe (walk: 39,181 constants
strict, 9,386 proof-irrelevant) finds four differences, and no target statement differs:

| Constant | Kind | What differs |
|---|---|---|
| `Transcendence.Effective.mkAlgComplex._proof_1` | helper theorem | proof only. The type, "`⟨x, y⟩ ∈ qbar` for real algebraic `x, y`", is identical. The challenge proves inline that `I` is algebraic (via `X^2 + 1`); the solution cites the lemma `I_mem_qbar`. |
| `ZilberPink.Pink.QGrp.gal._proof_1` | helper theorem | proof only. The challenge uses `map_ratCast`; the solution uses the lemma `Groups.Fixes.rat`. |
| `Transcendence.Groups.Unipotent` | definition | universe parameter names only: `[u_1, u_2]` in the challenge, `[u_1, u_3]` in the solution |
| `Transcendence.Groups.IsUnip` | definition | the same |

The universe names were the suspicion from the earlier statement review (`ZP/REPORT.md`, where my tool had
matched them by position). Renaming both sides' parameters to canonical names by position gives identical type and
value hashes for both definitions (`Unipotent` type 878795648, value 4172079447; `IsUnip` type 3029005799, value
498332262). Universe parameters are bound variables, and every use site passes them by position; the use sites
matched exactly. **Up to proof irrelevance and universe renaming, the statements are identical.**

### MinimalFourTermException: four proofs

Comparator stops at `Vojta.Unbounded.Four.Curve.instIsPrimePolyIdeal`, an instance of the Prop-valued class
`Ideal.IsPrime`, which Lean stores as a theorem. The probe (60,266 constants walked strict, 6,956
proof-irrelevant) finds four differences. All are proof-only, and no target statement differs:
- `Four.Curve.instIsPrimePolyIdeal : ∀ s : Curve, Ideal.IsPrime s.ideal`;
- `Four.space._proof_2`;
- `Transcendence.Effective.decodeAlg._proof_2 : ZeroMemClass (IntermediateField ℚ ℝ) ℝ`;
- `Transcendence.Effective.mkAlgComplex._proof_1`, the same helper as in EffectiveZilberPink.

In each case the type hashes are equal and the proof hashes differ. **Proof-irrelevant mismatches: 0.**

### Comparator variant used to run the kernels on these five

`tools/comparator_pi/` is a copy of Comparator `865edc1`. It differs only in `Compare.lean` lines 54–77, which add
two rules:
1. A non-target theorem must agree on name, universe names, type and `all`. Its proof is not compared and not
   followed.
2. A definition is compared after its universe parameters are renamed to canonical names by position. Type,
   value, hints, safety and `all` are still compared exactly.

Everything else is unchanged: the axiom check, nanoda, and the v4.35.0 kernel replay of the full solution export,
every proof included. Results with this variant are labelled "variant".

It was built on 2026-12-19 with the same command as the original (`tools/fw_setup_tools.sh` line 27), without
network access: "Build completed successfully (15 jobs)".

| Challenge (variant) | Result | Time | Peak |
|---|---|---|---|
| TruncatedVojta | OK, nanoda accepts, Lean 4.35 accepts | 591 s | 9.4 GB |
| UnboundedVojta | OK, nanoda accepts, Lean 4.35 accepts | 520 s | 8.1 GB |
| EffectiveVojta | OK, nanoda accepts, Lean 4.35 accepts | 523 s | 8.5 GB |
| MinimalFourTermException | OK, nanoda accepts, Lean 4.35 accepts | 265 s | 14.2 GB |
| EffectiveZilberPink | compare and axioms pass; nanoda OOM-killed at 56 GB, with 4 workers (827 s) and with one worker (1,745 s). Round four: Lean 4.35 kernel only, OOM-killed at 56 GB after 746 s; nanoda outside Comparator, OOM-killed at 56 GB after 1,568 s | – | 56 GB |
