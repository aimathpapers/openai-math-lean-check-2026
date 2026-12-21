# Are the Vojta and Zilber–Pink hypotheses ever instantiated? (checked 2026-12-21)

**Question.** Several challenge theorems carry hypotheses that are not standard Mathlib notions. If such a
hypothesis could never hold, the theorem would be vacuous and its proof would not notice. An earlier draft
of the note said that `Pair` (truncated Vojta), `Problem` (effective Vojta) and `System` (effective
Zilber–Pink) are never shown to be inhabited. This file records the check of that sentence.

**Method.** We read the source of `openai/math` at commit `0a7d702`, the challenge files and the three
solution libraries:
- `OAI/NumberTheory/Vojta` (569 files);
- `OAI/NumberTheory/EffectiveVojta` (234 files);
- `OAI/AlgebraicGeometry/ZilberPink` (2,358 files).

We searched them with grep for constructions, `Nonempty` instances and theorems that conclude each notion,
then read the hits. This is a source search, not an exhaustive semantic one. Paths below are relative to
`lean/`.

## Truncated Vojta (`ComparatorChallenges/TruncatedVojta.lean`)

**Theorem A** (`truncated_height_inequality`, line 281) is the theorem that implies abc.
- **It has no `Pair` hypothesis.** It assumes only standard data: `Smooth π`, `IsProper π` and `IsIntegral X`;
  a divisor `D` with `HasNormalCrossings`; a line bundle `A` with `IsLine` and `Big`; and a `CountingModel π`.
- **Existence of models and Weil heights is proved.**
  - `OAI/NumberTheory/Vojta/Comparison/WeilHeight.lean:76`, `theorem arithmetic (π) [IsProper π] : ArithmeticFacts π`,
    holds for every integral proper `X` over a number field.
  - `ArithmeticFacts` (`Vojta/Statements.lean:501`) includes `model : ∃ M : CountingModel π, M.S₀ = S₀ ∧ …`
    for every finite set of primes `S₀`.
  - It also includes `weil : WeilFacts π L` for every line bundle, and `WeilFacts` contains
    `height : ∃ f, Weil L f`.
- **Ample implies big, and the bridge to the challenge's `Big` is proved.**
  - `Vojta/Geometry/LineBundle/Big.lean:123` proves `IsAmple.big`.
  - `Vojta/Comparison/Variety.lean:72` proves `Represents.big_iff`, which connects it to the challenge's `Big`.
- **No concrete variety is plugged in.** Our `Review/XC/AbcFromVojtaP1.lean` assumes these facts for ℙ¹
  (`P1Data`) rather than deriving them from the library.

**Theorems B and C** (`height_bound_on_open` and `strong_bombieri_lang`, lines 381 and 405) assume
`Pair π D`. `Pair` is a proposition: the geometric pair is of log general type.
- The library proves that `Pair` is equivalent to its internal notion of log general type
  (`Vojta/Comparison/GeneralType.lean:74`, `logGeneralTypePair_iff`).
- No concrete pair is proved to satisfy it. Every occurrence of `Pair` or `GeneralType` outside a
  definition is a hypothesis.

## Effective Vojta (`ComparatorChallenges/EffectiveVojta.lean`)

- `Problem` (line 954) bundles a smooth proper integral variety, a normal-crossings divisor, a big line bundle,
  a projective modification, affine patches, two height presentations and a contact datum.
- **A builder exists.** `OAI/NumberTheory/EffectiveVojta/ProjectiveSetup.lean:73`, `Problem.onProjective`,
  builds a `Problem` from:
  - any smooth projective integral variety;
  - a normal-crossings divisor;
  - a big line bundle;
  - two presentations, a contact datum and a finite atlas.
- **Its inputs are mostly shown to exist.**
  - Presentations are proved to exist on projective varieties: `Presentation/Existence.lean:59`,
    `Presentation.nonempty`.
  - Model contact data have a constructor: `ModelContactEncoding.lean:38`.
- **No concrete `Problem` is built.** `Problem.onProjective` is used nowhere else in `OAI`.

## Effective Zilber–Pink (`ComparatorChallenges/EffectiveZilberPink.lean`)

- **Both theorems need a `System`.** `computable_degree_bound` (line 996) assumes `Mixed S special`, and
  `computable_optimal_listing` (line 1008) assumes `CanonicalModel S special`. Both are existential
  statements over a `System A` (line 871).
- **What a `System` asks for.** It chooses a quasi-projective normal variety for every mixed Shimura datum
  and level, together with Hecke and functorial maps. In substance this is the existence of canonical models
  of all mixed Shimura varieties.
- **The proofs only translate.** They convert to OpenAI's internal `Pink.System` (`ZilberPink/Pink.lean:135`)
  through `mixed_iff` and `canonical_iff` (`ZilberPink/EffectiveTheorems.lean:701` and `782`).
- **Neither is constructed anywhere in `OAI/AlgebraicGeometry/ZilberPink`.** The one `Nonempty` instance
  with "System" in its name, `Period/InternalSystem.lean:33` (`SystemData`), is unrelated.

## Conclusion

- **The earlier sentence overstated the gap.** For truncated Vojta, Theorem A has only standard hypotheses,
  and the library proves the needed models and Weil heights exist. For effective Vojta, the library reduces
  `Problem` to standard inputs.
- **What remains true.**
  - No concrete log-general-type pair is exhibited for Theorems B and C.
  - No concrete `Problem` is built.
  - No `System` is constructed at all. Zilber–Pink is the case where Lean does least to exclude vacuity.
- **The note and post now say this**; see note §4.2, "Hypotheses never instantiated".
