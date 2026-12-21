# EV review: `ComparatorChallenges/EffectiveVojta.lean`

Written by a review subagent on 2026-12-13 (the harness did not let it save files) and saved here by the main session. The main session re-ran `EV_Cuts.lean`, `EV_Encodings.lean` and `EV_Geometry.lean`: all exit 0, and all 22 results depend only on `[propext, Classical.choice, Quot.sound]`.

The main session also read lines 1030–1056. Both `solve_correct` and `prescribed_correct` require `∃ f, Partrec f ∧ …`, and the file declares no custom `Primcodable`, `Encodable` or `Denumerable` instance.

Labels: PROVED-IN-LEAN, READ-AND-COMPARED, SUSPECTED.

## 1. Verdicts

| Theorem | Verdict |
|---|---|
| `coverage` (1035) | FAITHFUL |
| `solve_correct` (1042–1045) | FAITHFUL WITH DIFFERENCES (minor; none weakens the claim) |
| `prescribed_correct` (1049–1053) | FAITHFUL WITH DIFFERENCES (same) |

Paper references, in main.tex:
- Theorem A is at 253–266, with input conventions at 268–296.
- The output form is at 895–912.
- The prescribed-constant argument is at 1008–1016.
- `coverage` is the paper's "All presentations are finite" (284).

**Mapping (READ-AND-COMPARED):**
- X is smooth, proper and integral over a number field.
- D has étale-local normal crossings, word for word as TruncatedVojta.
- A has `IsLine` and `Big`.
- A projective modification is supplied, an isomorphism over affine patches.
- Heights are `Presentation`s (paper 271–278).
- The contact datum is a proper model (paper 225–238) or equations (279–283).
- b ≥ 1 and ε > 0 rational.
- `Correct` is exactly (eq:vojta).
- `Solved` requires Z closed and ≠ univ, and C > 0.
- `prescribed_correct` takes any C : ℤ, provided topologicalKrullDim X > 0.
- The quantifier order is ∃ f, then ∀ u P α: one uniform algorithm.

**Computability is genuinely enforced.** The solver must satisfy Mathlib `Partrec` under the standard encodings.
- `junk_partrec` typechecks with the default instances.
- A choice-defined function passes only if it is extensionally partial recursive.
- The solver must terminate on promised inputs.
- `∃ f, Partrec f` is a classical existence claim and does not name an algorithm.
- OpenAI's proof does name one: `Nat.rfindOpt` over a computable proof checker (Main.lean:37, ProofSearchAlgorithms.lean:66). The search is shown to halt using compactness and saturated models (about 15k lines).

## 2. Issues, ranked

1. **Medium gap: nobody shows that `Problem` is inhabited.** If it were empty, all three theorems would be vacuous. The evidence against emptiness is OpenAI's proved `Foundations` plus the agent's partial satisfiability lemmas. SUSPECTED inhabited (e.g. ℙ¹ with three points), not proved.
2. **Low: Z is not required to contain D.** Points of D are skipped instead. The two forms are equivalent when Z∪D is proper, and D cannot contain a generic point (PROVED-IN-LEAN at the stalk level).
3. **Low: the output has the form "patch complement plus the zero set of a polynomial".** This is the paper's own form. The uniqueness of the lift (`∃!`) is extra.
4. **Low: the model contact target is any closed set with preimage D.** That allows vertical components, as the paper does. TruncatedVojta uses `closure (j '' D)`.
5. **Info: harmless meta-commands.** `run_cmd auxLemmasExt.setState`, `synthInstance.maxSize` and an instance priority change.
6. **Info: no exploitable junk values.** The choice in `Generator.height` is well defined because Mathlib's projective height is scale-invariant.

## 3. Lean tests (all exit 0, standard axioms only)

- **EV_Cuts.lean:**
  - `exception_nil`, `not_solved_nil`, `exception_one`, `not_solved_out_of_range`;
  - `junk_partrec`;
  - `junk_spec_imp_no_encoded`;
  - `junk_spec_imp_empty`: with `coverage` assumed, a constant solver meeting the spec would make `Problem` empty;
  - `classical_of_effective`, `solved_exception_contains_compl`, `encoded_basic`.
- **EV_Encodings.lean:**
  - `coeff_aeval_eq_eval`, `represents_rat_one`;
  - decoding value checks;
  - `crossing_top_field`, `crossing_dvr` (at ℤ_[2]), `not_crossing_bot_field`;
  - `jointDegree_rat` = 1, `jointDegree_I` = 2.
- **EV_Geometry.lean:**
  - `isLine_unit`;
  - `dim_spec_rat` = 0, `dim_spec_poly` = 1;
  - `idealAt_top`, `idealAt_bot`.

Not done:
- a numeric value of `projectiveHeight`;
- building a full `Problem`.

## 4. Vocabulary versus TruncatedVojta.lean

- Shared definitions are textually identical, comments aside.
- EV's `FixedRank.Canonical` adds a dimension condition. OpenAI proves the resulting bundle is the same (`FixedRank.logCanonicalBundle_eq`).
- Counting differs as in issue 4.
- Heights differ by design: EV uses presented projective heights with a computed integer constant, TruncatedVojta uses Weil heights with an existential real constant.

## 5. Not checked

- That `Problem` is inhabited.
- Mathlib's `Smooth`, `Etale`, sheafification and tensor, beyond reading.
- The internals of OpenAI's proof.
- A numeric value of `projectiveHeight`.
- The adequacy of the contact codes beyond `coverage`.
- The mathematics.
