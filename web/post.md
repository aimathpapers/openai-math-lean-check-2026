---
title: "Checking OpenAI's machine proofs of the abc conjecture: what an independent check adds"
date: 2026-12-XX
author: "John Savva"
---

On 12 December, OpenAI posted about 4.45 million lines of Lean, a language for machine-checked proofs.
The release claims proofs of the abc conjecture, an extended Riemann hypothesis, Schanuel's conjecture
and much more. It came with 455 "challenge" files: formal statements that a checking tool called
Comparator tests the proofs against. It came with no build or check results.

Over the next nine days I built the relevant parts myself and checked 68 of those challenges, using two
independent proof checkers. Others got there first, and more thoroughly:

- **Andrew Sutherland (MIT)** has published checks of the abc, Riemann, Schanuel, Vojta and Zilber–Pink
  families and more. He used six different checkers on machines with 384 GB of memory.
- **Michael Rubinstein** checked the extended Riemann hypothesis on day one.
- **Earlier bulk runs by others** cover most of the remaining challenges, on October versions of the
  repository.

So this post is mainly a record of a replication, plus the few things my check adds. The details are in
the [note (PDF)](https://github.com/aimathpapers/openai-math-lean-check-2026/blob/main/paper/main.pdf), and every script and log is
on [GitHub](https://github.com/aimathpapers/openai-math-lean-check-2026).

## The replication

**The abc proof checks out.** Two independent checkers, Lean's own kernel and a separate one called
nanoda, accept a proof of the standard formal statement of abc. That statement was written by Google
DeepMind's formal-conjectures project, not by OpenAI. The proof uses only the three standard axioms.
This matches Sutherland's result.

| Result, out of 68 challenges | Count |
|---|---|
| Both checkers accept | 66 |
| Lean accepts; nanoda trips on one theorem (nanoda's fault, see below) | 1 |
| Neither checker finished within my machine's memory (Sutherland's larger machines did) | 1 |
| Rejected by either checker | **0** |

## What my check adds

1. **Four challenges nobody else seems to have checked publicly** all pass:
   - VP ≠ VNP, a major open problem in algebraic complexity;
   - a family of Yamabe metrics;
   - an Erdős problem on reciprocal sums;
   - a second, independent proof that the smooth four-dimensional Poincaré conjecture fails.

2. **Some statements come from a document nobody has seen.** Three of OpenAI's December statements
   appear in none of the twelve published manuscripts. Their proofs cite an unpublished document called
   "Main", yet OpenAI's own notes list them under the published papers.
   - One of the three, "sharp higher abc", is abc made uniform over every number field. That is much
     stronger than abc itself.

3. **One assumption is never shown to hold.** The effective Zilber–Pink theorems assume that algebraic
   models exist for every mixed Shimura variety, and nothing in the release constructs them. If a slip
   in how that assumption is written down meant it could never hold, the theorems would be true but
   empty.

4. **A bug in nanoda, not in the proof.** When a proof says "let x of type T be v", nanoda forgets T and
   works out the type from v. In one proof that loses information, and nanoda rejects a valid step.
   - Lean's own kernel accepts the original term and rejects the version with T forgotten, at exactly
     the same place.
   - A pending fix for nanoda removes the cause, but its write-up mentions only speed and memory
     problems. This case shows the cause can also produce wrong rejections.

5. **One 13-line lemma explains a memory blow-up.** The Zilber–Pink proof contains a short lemma that
   checks in about 4 seconds when the checker sees what the compiler saw. When the checker sees every
   definition in full, as Comparator requires, its memory grows by about 9 GB a minute. That is a
   concrete example of a performance problem already reported to the Lean developers.

6. **A re-check of every compiled module.** I re-checked all 46,808 compiled modules in a way that
   finishes, whereas whole-library checks of this release have been running out of memory.

## What none of this means

A machine check settles one question: does this proof prove this statement? It does not tell you
whether the statement is the one you care about, or whether anyone understands the proof. As far as I
know, no mathematician has yet reviewed the abc, Riemann or Schanuel manuscripts.

## How this was done

The checking was planned and carried out by AI agents, Anthropic's Claude, working under my direction on
my own machines. Every number above comes from a log in the repository. In the interest of disclosure:
Anthropic employs Levent Alpöge, who announced competing claims on 7 December.

**Note:** [PDF](https://github.com/aimathpapers/openai-math-lean-check-2026/blob/main/paper/main.pdf) · **Code and logs:** [github.com/aimathpapers/openai-math-lean-check-2026](https://github.com/aimathpapers/openai-math-lean-check-2026)
