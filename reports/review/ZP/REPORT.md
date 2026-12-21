# ZP review: `ComparatorChallenges/EffectiveZilberPink.lean`

Written by a review subagent on 2026-12-13 (the harness did not let it save files) and saved here by the main session. The main session re-ran `Sanity.lean`, `TrivialDatum.lean` and `Degree.lean`: all exit 0, and all 14 results depend only on `[propext, Classical.choice, Quot.sound]`.

The main session also read lines 868–892 (`System`), 926–940 (`Mixed`, `CanonicalModel`) and 994–1020 (the two theorems). Both hypotheses require `∃ (A : AdelicPoints) (s : System A) …`, where `System A` supplies a model `S D K` for every `Datum D` and every level `K`, compatible with Hecke maps and maps of data. The file declares no custom encoding instances.

**Summary:** both theorems say what the paper says, with small differences, but non-vacuity is not established. Both hypotheses require a full system of algebraic models for every Shimura datum, which nobody (neither OpenAI nor the reviewer) has constructed in Lean.

Labels: PROVED-IN-LEAN, READ-AND-COMPARED, SUSPECTED.

## 1. Verdicts

**`computable_degree_bound` (996–1004): FAITHFUL WITH DIFFERENCES.** It matches paper Thm 1.1 (main.tex 230–238; definitions 197–221). READ-AND-COMPARED:
- S, `special` and j are fixed first, then `∃ F, Computable F`, then `∀ d Y`.
- Y is irreducible and locally closed with degree ≤ d.
- Opt(Y) is a Finset with total degree ≤ F d.
- "Optimal" is Habegger–Pila's notion. Defect is dim S_Z − dim Z. Degree is that of the projective closure.
- The extra conclusion `SpecialSpec`: special sets are closed and irreducible, and least special closures exist.
- S may be any clopen union of components of M_K.

**`computable_optimal_listing` (1008–1019): FAITHFUL WITH DIFFERENCES.** It matches Thm 1.2 (240–247) and Prop. `listing` (12742–12751). READ-AND-COMPARED:
- The input is a Q̄-constructible set, given as a formula code.
- The output is exact triples (j''Z, δ(Z), j''S_Z) with `Nodup` on the decoded sets.
- The paper outputs Chow forms instead; the information is equivalent.

**Computability is genuinely enforced (PROVED-IN-LEAN).**
- Mathlib `Computable` on the standard `Primcodable` instances.
- `halting_not_computable` shows a classical decider fails the requirement.
- Input codes are finite and decode exactly.

**The class of inputs:** `Datum` (752–771) reproduces Pink's Def. 2.1 clause by clause (READ-AND-COMPARED).
- By reading, it admits modular curves, Siegel data, universal abelian schemes and G_mⁿ, and correctly excludes A¹.
- In Lean only the trivial point datum was constructed.

## 2. Issues, ranked

1. **Most serious, structural: both hypotheses need a full model system.**
   - `Mixed` (928–931) and `CanonicalModel` (934–939) require a `System A` (871–889): a normal quasi-projective model `Space` for every `Datum` and every level, with algebraic Hecke maps and morphism maps. `CanonicalModel` also needs `Canonical` Q̄-forms.
   - OpenAI never constructs one; its assembly translates to an equivalent internal hypothesis (`Pink.IsMixed`).
   - If any Lean `Datum` were spurious and had no model, `System` would be empty and both theorems vacuous, and the proofs would not detect it.
   - No spurious datum was found:
     - the datum axioms are consistent, since the trivial datum satisfies them (PROVED-IN-LEAN);
     - compact open levels exist (READ);
     - each `Space` clause holds for the genuine M_K (READ).
   - Existence of a System is Pink's thesis: standard, but formally unverified. SUSPECTED satisfiable.
2. **Low: `Canonical` is only a Q̄ stand-in for Pink's canonical model.** SUSPECTED equivalent, not proved.
3. **Low, and it widens the theorem: `Space` pins down the model only weakly.** OpenAI's comment says "weakening the identification at ramified points". Proving the theorems for more models makes them stronger.
4. **Low: the algorithms are non-uniform.** The statement is `∃ f, Computable f` for each fixed (S, special, j). That matches the theorem statements, but not the paper's uniform procedure (259–268).
5. **Info: encoding junk values are harmless.** The `degree` epsilon choice is forced (PROVED, given the Hilbert function).
6. **Info: `good` is asserted at one point only.** Equivalent to Pink's form by conjugation invariance (READ).
7. **Info: OpenAI's final assembly is not a bypass.** It proves two-way equivalences between the challenge definitions and OpenAI's internal ones, then applies OpenAI's internal theorems (`bound_and_listing`, `Theorems.lean:38–68`).

## 3. Lean tests (all exit 0, standard axioms only)

| File | Contents |
|---|---|
| `Sanity.lean` | `Primcodable` instances; `halting_not_computable`; every irreducible Y is optimal in itself; optima are nonempty subsets of Y; ∅ has no optima; special-closure facts; codes decode to √2, i and 1; formula semantics on ∅, univ, x₀ = 0 and its complement. |
| `TrivialDatum.lean` | `trivDatum : Datum`, the point datum, with every field proved. |
| `Degree.lean` | The epsilon choice is forced; the normalisation gives degrees 1, 2, 1 for Hilbert functions 1, 2d+1 and (d+1)(d+2)/2; degree ∅ = 0. |

No degeneracy attack succeeded. Tried:
- unsatisfiable `Datum` or `Space` clauses;
- `Optimal` collapsing to {Y};
- a degenerate degree;
- adele topologies with no levels;
- plots forcing `proj` to be locally constant.

## 4. Not checked

- Satisfiability itself: no `System`, `Canonical` or `AdelicPoints`, and no positive-dimensional datum such as GL₂. This is the central open point.
- Actual Hilbert functions of real subvarieties.
- That `complexTopology` is the analytic topology.
- Pink's original text (compared from knowledge; `NoCompactFactor` versus Pink's condition not checked).
- OpenAI's proof beyond the assembly.
