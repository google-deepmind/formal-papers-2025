# Local generation of languages (`arXiv:2511.21226v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mathieu Hoyrup, *"Local generation of languages"*, `arXiv:2511.21226v1`.

## Source & Attribution

- **Title**: *Local generation of languages*
- **Author(s)**: Mathieu Hoyrup
- **Copyright**: Copyright © 2025 Mathieu Hoyrup (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.21226 (`arXiv:2511.21226v1`); arXiv cs.DM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, proposition, corollary, example, and counterexample/repair across all
sections of `arXiv:2511.21226v1` (`finite.tex`, `consecutive.tex`, `distributed.tex`)
is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
`sorry`, no additional axioms, and no external theorem axioms.

- Minor Case-1 boundary discrepancies identified in the source text are formally demonstrated via
  counterexamples and proved in sharply repaired form (summarized below and detailed in
  [Formalization Notes](#formalization-notes)).
- Tacit non-degeneracy hypotheses omitted in prose statements are stated explicitly in the
  corresponding Lean signatures: `L.Nonempty` in `exists_canonical_generator` and
  `minimalGen_prodLang_iff`; `[Nontrivial I]` in `minimalGen_evLang_iff`,
  `minimalGen_odLang_iff`, and `minimalGen_ncLang_iff`; `2 ≤ n` in
  `path_generates_eqLang_exists_consec_edge`; and `[Nonempty I]`, `L.Nonempty`, `[Nontrivial B]`
  in the Section 5 chromatic topology theorems.
- At `finite.tex:713`, the inline display expression `0^k 1^{n-1-k}` (for `0 ≤ k < n`) is a
  typographical exponent slip for length-`n` non-decreasing binary words (`0^k 1^{n-k}` for
  `0 ≤ k ≤ n`, matching `1^n` and `0^n` in `finite.tex:736, 745`); `ndLang n` formalizes
  non-decreasing sequences `{x : Fin n → Bool | Monotone x}` directly.
- Open questions in Section 4.1 (`finite.tex:1027-1032`) and Section 6 (`finite.tex:1041-1055`)
  are unproved research questions in the paper rather than asserted claims.

## Module Map

All declarations live inside `namespace Papers.arxiv_2511_21226` and are re-exported by
[`Papers/arxiv_2511_21226.lean`](Papers/arxiv_2511_21226/):

- [`Defs.lean`](Papers/arxiv_2511_21226/Defs.lean) — Sections 2.1–2.3 and 3.2 definitions: `Determines`, `inputWindow`
  (`prop_well_defined`), `dualWindow`, `jointInputWindow`, `commComplex`
  (`prop_complex_dual_windows`), `GeneratesFun`, `Generates`, `mapComplex`, `restrictComplex`,
  `projLang`, `Extends`, `restrictPartial`, `toPartial`, and `Forces` (`def_partial_input`).
- [`Structural.lean`](Papers/arxiv_2511_21226/Structural.lean) — Sections 2.1–2.3: visibility diagram example
  (`fig_vis_diag`), trivial and varying-alphabet generation (`generates_top`,
  `generates_of_depFun`), singleton/full/constant languages (`ex_constant`), composition and
  projection (`prop_image`), and the canonical generation procedure (`prop_canonical`).
- [`Irreducible.lean`](Papers/arxiv_2511_21226/Irreducible.lean) — Sections 2.4–2.6: `IsPartition`, `IsIrreducibleLang`,
  `IsConnectedComplex`, `prop_irreducible`, minimal complexes of finite products
  (`minimalGen_prodLang_iff`), group symmetries (`prop_symmetries`), and realizing arbitrary finite
  simplicial complexes (`exists_realizing_lang`).
- [`Join.lean`](Papers/arxiv_2511_21226/Join.lean) — Section 2.7: simplicial joins (`coneJoin`, `suspensionComplex`),
  `prop_join`, `cor_star_singleton`, and pairwise coordinate independence (`AreIndependent`,
  `twoMissingComplex`, `cor_two_indep`).
- [`SimpleLanguages.lean`](Papers/arxiv_2511_21226/SimpleLanguages.lean) — Sections 3.1–3.3: `graphComplex` and
  `1`-skeleton connectedness, even/odd parity languages (`evLang`, `odLang`), non-decreasing binary
  and monotone multi-letter languages (`ndLang`, `prop_non_decr`), and non-constant sequences
  (`ncLang`).
- [`UpwardsClosed.lean`](Papers/arxiv_2511_21226/UpwardsClosed.lean) — Sections 3.4–3.5: `IsUpwardsClosed`,
  `IsDownwardsClosed`, `IsLConnected`, characterizations of upwards/downwards closed languages
  (`thm_L_connected`, `cor_downwards`), threshold languages (`cardGeLang`, `cardLeLang`,
  `edgeChoiceFun`), graph independent-set languages (`graphIndepLang`), and `oneOrAllLang` /
  `zeroOneOrAllLang`.
- [`UniqueOne.lean`](Papers/arxiv_2511_21226/UniqueOne.lean) — Section 4.1: `uniqueOneLang` (`U_n`), small cases
  `n = 1, 2, 3`, triangle necessity (`prop_unique_triangle`), minimal star-complete complexes
  `starCompleteComplex` (`K_a`), and classification for `3 ≤ n ≤ 5` (`lem_abc_ade`,
  `prop_unique_5`).
- [`ConsecutiveTrees.lean`](Papers/arxiv_2511_21226/ConsecutiveTrees.lean) — Sections 4.2.1–4.2.4: `eqLang` (`Eq_n(A)`),
  binary spanning-tree characterization (`prop_two_letters`), length-`3` characterization and
  alphabet monotonicity, `Fin 4` counterexamples (`prop_tree1`, `prop_tree2`), rooted-tree
  sufficient condition (`prop_sufficient`), `treeGraph2` (`fig_graph2`), and complete `Fin 4`
  tree classification.
- [`ConsecutivePaths.lean`](Papers/arxiv_2511_21226/ConsecutivePaths.lean) — Section 4.2.5: `ValidSubseq`, `IsVGood`,
  Helly-type triple-intersection lemma (`lem_combi`), branch pruning (`lem_branch`), degree-`1`
  leaf transfer (`lem_uv`), and the main path theorem for `|A| ≥ 7`.
- [`Distributed.lean`](Papers/arxiv_2511_21226/Distributed.lean) — Section 5: chromatic labeled complexes
  (`IsChromaticComplex`, `ChromaticSimplicialMap`), output and input complexes `outputComplex` and
  `inputComplex`, equivalence with `Generates`, Section 5.3 examples (`K_3` vs `K_3 - e` on
  `cardLeOne3` and `uniqueOne3`), and Section 5.4 topological proofs of irreducibility and
  constant-sequence full-complex necessity.

## Formalization Notes

Verified Case-1 discrepancies between the literal statements in `arXiv:2511.21226v1` and their
precise conditions (each witnessed by a Lean 4 counterexample and sharp repair under standard
Lean axioms) are documented in [Formalization Notes](#formalization-notes):

1. Missing singleton faces for arbitrary complexes in `thm_L_connected` (`finite.tex:810-812`),
   `cor_downwards` (`finite.tex:821-823`), and `cor_at_least` at `k = 0` (`finite.tex:832-834`).
2. `n = 2` boundary behavior of the edge-choice rule in `rmk_at_most1` (`finite.tex:844-846`).
3. Root selection in the `n = 4` path case of `consecutive.tex:172`.

All items below are Case-1 boundary discrepancies identified while formalizing Mathieu Hoyrup,
*"Local generation of languages"*, `arXiv:2511.21226v1`. Every counterexample and repaired
statement is formally proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2511_21226`.

### 1. Singleton Faces in Upwards/Downwards Closed Complex Characterizations

- **Source locations**: `finite.tex:810-812`, `finite.tex:821-823`, and `finite.tex:832-834` ( at `k = 0`) in
  `arXiv:2511.21226v1`.
- **Discrepancy**: In `finite.tex:279-281, 334-342`, a simplicial complex `K` over vertex set `I`
  need not contain every singleton `{v}` (for instance, the empty complex `⊥` has no nonempty
  simplices). Because the `1`-skeleton `K.oneSkeleton` records only `2`-element edges, omitting `{v}`
  for a vertex `v` whose output value varies in `L` leaves `K.oneSkeleton` unchanged while
  preventing `K` from generating `L`:
  - For `exFin3Lang = {x : Fin 3 → Bool | x 0 = true ∨ x 1 = true}`, the precomplex
    `{{0}, {1}, {0, 1}}` on `Fin 3` has `exFin3Lang`-connected `1`-skeleton `exFin3Graph`, yet does
    not generate `exFin3Lang` because `{2}` is missing.
  - Taking bitwise complements yields the analogous counterexample for `cor_downwards` on `Fin 3`.
  - At `k = 0` in `cor_at_least`, `cardGeLang (Fin 1) 0` is the full language `Fin 1 → Bool`; the
    empty precomplex `⊥` has a `0`-vertex-connected `1`-skeleton, yet cannot generate `Fin 1 → Bool`
    because `{0} ∉ ⊥`.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_21226.thm_L_connected_counterexample` (`UpwardsClosed.lean`)
  - `Papers.arxiv_2511_21226.cor_downwards_counterexample` (`UpwardsClosed.lean`)
  - `Papers.arxiv_2511_21226.cor_at_least_zero_counterexample` (`UpwardsClosed.lean`)
- **Sharp repairs**:
  - For general complexes (`PreAbstractSimplicialComplex`), generation holds iff `K.oneSkeleton`
    satisfies the connectivity condition and `K` contains `{v}` for every non-constant coordinate
    `v` (`generates_upwards_iff`, `minimalGen_upwards_iff`, `generates_downwards_iff`, and
    `generates_cardGeLang_iff` assuming `1 ≤ k` and `k + 1 ≤ |I|`).
  - For complexes containing all singletons (`AbstractSimplicialComplex`), the unmodified
    equivalences hold unconditionally (`generates_upwards_abstract_iff`,
    `minimalGen_upwards_abstract_iff`, `generates_downwards_abstract_iff`, and
    `generates_cardGeLang_abstract_iff` for all `k` with `k + 1 ≤ |I|`).

### 2. Two-Vertex Boundary Case in the Edge-Choice Rule for `card_{≤ 1}`

- **Source location**: `finite.tex:844-846` in `arXiv:2511.21226v1`.
- **Discrepancy**: In the explicit generation procedure for `card_{≤ 1}` on the complete graph `K_n`,
  each edge chooses one of its two endpoints, and a vertex outputs `1` iff every incident edge
  chooses it. When `n = 2`, `K_2` has a single edge `{0, 1}`, so whichever endpoint that edge
  chooses outputs `1`, and the all-zero word `(false, false)` is never produced.
- **Lean counterexample**: `Papers.arxiv_2511_21226.rmk_at_most1_counterexample_fin2`
  (`UpwardsClosed.lean`).
- **Sharp repair**: `Papers.arxiv_2511_21226.generates_cardLeLang_one_edgeChoiceFun`
  (`UpwardsClosed.lean`) proves that `edgeChoiceFun n` generates `cardLeLang (Fin n) 1` with
  communication complex contained in `K_n` for all `n ≥ 3`.

### 3. Root Choice in the `4`-Vertex Path Classification

- **Source location**: `consecutive.tex:172` in `arXiv:2511.21226v1`.
- **Discrepancy**: The bullet analyzing `4`-vertex paths `(v₀, v₁, v₂, v₃)` states that if `v₀` and
  `v₁` are consecutive then rooting the path at `v₁` satisfies the descendant condition of
  Proposition `prop_sufficient` (`consecutive.tex:92-94`). On the path `1 - 2 - 0 - 3` (where
  `v₀ = 1` and `v₁ = 2` are consecutive), rooting at `v₁ = 2` gives non-leaf vertex `0` a unique
  strict descendant `3`, which is not consecutive with `0`.
- **Lean counterexample**: `Papers.arxiv_2511_21226.path4_root_v1_counterexample`
  (`ConsecutiveTrees.lean`).
- **Sharp repair**: Rooting instead at `v₂` (here `v₂ = 0`, which is the root of the `1 - 2` branch
  and has `v₁` as an ancestor-descendant pair with the remaining branch) satisfies Proposition
  `prop_sufficient`; this repaired rooting is proved in `generates_of_path4_iso_consec` and
  `eqLang_four_tree_classification` (`ConsecutiveTrees.lean`), leaving the `n = 4` tree
  classification intact.
