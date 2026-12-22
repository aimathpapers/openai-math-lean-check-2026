# Independent check of OpenAI's December 2026 Lean release

This repository records an independent build, audit and kernel check of the Lean 4 proofs that OpenAI
published on 12 December 2026 in [`openai/math`](https://github.com/openai/math). The release claims
proofs of the abc conjecture, an extended Riemann hypothesis, Schanuel's conjecture and many other
results. We checked 68 of its 455 Comparator challenges, between 12 and 21 December 2026, on commit
`0a7d702`.

- **Note:** [`paper/main.pdf`](paper/main.pdf) (source `paper/main.tex`)
- **Web post:** https://www.beyond-plausible.com/openai-abc-lean-check/ (source: [`web/post.md`](web/post.md))

## Summary

The checkers are Lean's kernel and the independent checker [nanoda](https://github.com/ammkrn/nanoda_lib).

| Result (68 challenges, both checkers) | Count |
|---|---|
| Both checkers accept | 66 |
| Lean's kernel accepts; nanoda accepts every declaration but one theorem (a nanoda limitation, see note §4.3) | 1 |
| Neither checker finished within 56 GB (EffectiveZilberPink; others report a pass on larger machines) | 1 |
| Rejected by either checker | 0 |

Others published the headline checks first:
- A. Sutherland, https://math.mit.edu/~drew/
- M. Rubinstein, ERH
- bulk runs on October snapshots

The note says what this check adds and what it does not establish. In short, a machine check says that a
proof proves a statement. It says nothing about whether the statement is the intended one, or whether the
mathematics has been reviewed.

## Layout

| Path | Contents |
|---|---|
| `paper/` | The note: LaTeX source, PDF, and the script that builds its results table |
| `web/` | The web post (Markdown and HTML) |
| `reports/review/` | Working reports and Lean probe files: per-round reviews (R3–R7), statement-fidelity reviews (TV, EV, UV, ZP, XC, …), and the Linux Comparator report (`LINUX/REPORT.md`, with its `scripts/` and `logs/`) |
| `reports/derived/` | Theorems derived from OpenAI's results (Brocard, Pillai, Lindelöf, …) |
| `checks/` | Independent Mathlib-only restatements of the headline results, proved from OpenAI's theorems |
| `tools/` | The audit (`Audit.lean`), statement comparison (`Compare.lean`), and "as compiled" kernel replay (`Replay2.lean`) |
| `tools/mac/` | The macOS sandbox, build and replay-watchdog scripts |
| `build/` | The Lake configuration used for the clean build |
| `logs/mac/` | Build, audit, comparison and replay logs, and lists of the modules that passed replay |

## Notes on the material

- **Placeholders.** Local paths, user names and machine addresses in the logs and scripts have been
  replaced with placeholders such as `$BUILD`, `$HOME`, `$LINUX_WORK` and `linux-host`. Reproducing a
  run means pointing those at your own folders.
- **Authorship.** The checks were planned and carried out by AI agents (Anthropic's Claude), under the
  author's direction and on the author's machines. The working reports were written during the work and
  record corrections made along the way.
- **Third-party excerpts.** Some probe files quote challenge statements verbatim from `openai/math`
  (Apache-2.0) and from Google DeepMind's
  [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (Apache-2.0). Those
  excerpts remain under their original licences.
- **No OpenAI proof code is included.** To re-run anything, clone `openai/math` at the commit above.

## Licence

Apache-2.0 (see `LICENSE` and `NOTICE`). Copyright 2026 John Savva, Independent Researcher.
