# A Variant of Wythoff's Game Defined by Hofstadter's G-Sequence (`arXiv:2510.11767v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The note below records a boundary-index discrepancy found in the compiled LaTeX source `variant_of_Wythoff.tex` (`arXiv:2510.11767v3`), together with compiling counterexamples and the adjusted formulation formalized in `Papers.arxiv_2510_11767`.

1. **Definition 13 and Lemma 15 (`variant_of_Wythoff.tex`): index bounds at $n = 0$ and $n = 1$.**
   - **Compiled statement**: Definition 13 defines $f(n)$ as the unique $m \in \mathbb{Z}_{\ge 0}$ with $\lfloor n\phi \rfloor - 2 \le \lfloor m(\phi + 1) \rfloor \le \lfloor n\phi \rfloor - 1$ without explicitly restricting to $n \ge 1$, and Lemma 15 states that for any $n$, $f(n) > f(n - 1)$ if and only if $\exists m, \lfloor n\phi \rfloor = \lfloor m(\phi + 1) \rfloor + 1$, and $f(n) = h(n - 1)$.
   - **Note**: At $n = 0$, $\lfloor 0\cdot\phi \rfloor - 1 = -1 < 0 \le \lfloor m(\phi + 1) \rfloor$, so no nonnegative integer $m$ satisfies the defining interval; existence and uniqueness hold for all $n \ge 1$. At $n = 1$, $a_1(1) = 1 = a_2(0) + 1$ holds for $m = 0$, whereas $f(1) = 0$ cannot strictly exceed any $f(0) \in \mathbb{Z}_{\ge 0}$ (`h(0) = 0`); the equivalence holds for all $n \ge 2$ (as used in Corollary 1).
   - **Counterexample and formalization**: `hofstadterAuxF_no_witness_zero`, `existsUnique_hofstadterAuxF`, `forntherem_counterexample_one`, and `hofstadterAuxF_gt_pred_iff` in [`HofstadterRelation.lean`](Papers/arxiv_2510_11767/HofstadterRelation.lean).

*(Minor typographical notes handled cleanly in the formalization without affecting mathematical validity: Definition 2's terminal set matches $T = \{(x,y) : x+y \le 2\}$; Example 2 writes "horizontal move $M_2$" when $M_1$ is the horizontal move set; Theorem 5 cites Definition 16 instead of Definition 14 and writes $P_1$ for $P_2$ in an intermediate display; Lemma 21 has a typo `(x, y, z, 1)` for `(x, y, 1)`.)*

## Source & Attribution

- **Title**: *A Variant of Wythoff's Game Defined by Hofstadter's G-Sequence*
- **Author(s)**: Kahori Komaki, Ryohei Miyadera, Aoi Murakami
- **Copyright**: Copyright © 2026 Kahori Komaki, Ryohei Miyadera, Aoi Murakami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.11767 (`arXiv:2510.11767v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, preliminary lemmas, worked examples, intermediate lemmas, theorems, and corollaries of the compiled source `variant_of_Wythoff.tex` (`arXiv:2510.11767v3`), with zero `sorry`s. One boundary-index discrepancy in the compiled preprint (Definition 13 and Lemma 15 at `n ≤ 1`) is documented with compiling counterexamples and an adjusted formulation in `## Formalization Notes`.

## Module Map

### `PaperLib/` Reusable Background Modules

- [`PaperLib.Combinatorics.ImpartialGame.Misere`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/ImpartialGame/Misere.lean): general stopped game digraphs (`Digraph.stopAt`), impartial misère P/N positions (`Digraph.IsMiserePPosition`, `Digraph.IsMisereNPosition`), misère Berge kernel characterizations, sink-deletion reductions, isomorphism/induced-subgraph invariance, and evaluation on `Digraph.nimHeap`.
- [`PaperLib.Combinatorics.ImpartialGame.Wythoff`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/ImpartialGame/Wythoff.lean): classical Wythoff's game digraph (`Digraph.wythoff`), coordinate-swap automorphism, lower/upper Wythoff Beatty sequences (`wythoffLower`, `wythoffUpper`) bridged to `Beatty.fraenkelAlpha 1` / `Beatty.fraenkelBeta 1`, Rayleigh partition, step differences, and Wythoff's 1907 theorem (`isPPosition_wythoff_iff`).
- [`PaperLib.NumberTheory.Beatty.HofstadterG`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Beatty/HofstadterG.lean): Hofstadter's nested recursive sequence `Beatty.hofstadterG`, the Gault–Clint / Granville–Rasson closed-form theorem (`Beatty.hofstadterG_eq_floor`), monotonicity, unit-step increment bound, and initial values.

### `Papers/arxiv-2510.11767/` Paper Modules (`namespace Papers.arxiv_2510_11767`)

- [`Papers.arxiv_2510_11767`](Papers/arxiv_2510_11767/): root umbrella re-exporting all six paper modules.
- [`Defs.lean`](Papers/arxiv_2510_11767/Defs.lean): terminal set `T = {(x, y) : x + y ≤ 2}`, stopped digraph `wythoffVarDigraph`, queen move sets `M₁`, `M₂`, `M₃`, classical Wythoff sets `A₁`, `A₂`, `P₀`, Sprague–Grundy bridges, repaired Rayleigh intersection (`A₁_inter_A₂_eq_singleton_zero`) and `two_cases` (`n ≥ 2`), and recursive indicator `variantG`, `b₁`, `b₂`, `P₁`.
- [`VariantSequences.lean`](Papers/arxiv_2510_11767/VariantSequences.lean): interleaving lemmas (`from_n_to_p_lemma1`, `from_n_to_p_lemma2`), repaired `b₁`/`b₂` monotonicity and partition (`B₁_union_B₂`, `B₁_inter_B₂_eq_empty`), internal stability of `P₁` (`from_p1_not_p1`), and diagonal `P₀`-to-`P₁` moves (`from_p0_diag_to_p1`).
- [`VariantDomination.lean`](Papers/arxiv_2510_11767/VariantDomination.lean): worked examples around `(3, 5)`/`(10, 6)` and `(4, 7)`/`(15, 9)`, row-pair external domination lemmas (`from_n_to_p_lemma1b`, `from_n_to_p_lemma2b`), global domination (`from_not_p1_to_p1`), and the normal-play $\mathcal{P}$-position theorem (`isPPosition_wythoffVar_iff`).
- [`HofstadterRelation.lean`](Papers/arxiv_2510_11767/HofstadterRelation.lean): Gault–Clint / Granville–Rasson closed form (`hofstadterH_eq_floor`), auxiliary uniqueness (`floor_div_eq_of_upper_bounds`), repaired `hofstadterAuxF` (`1 ≤ n`) and `hofstadterAuxF_gt_pred_iff` (`2 ≤ n`), and recursive identification of `variantG` via Hofstadter's G-sequence (`variantG_eq_of_hofstadterG`, `variantGFromH_eq_variantG`).
- [`MisereVariant.lean`](Papers/arxiv_2510_11767/MisereVariant.lean): misère $\mathcal{P}$-positions `P₂`, finite sets `setA`, `setB`, `setC` on `{0, ..., 7} × {0, ..., 7}`, move-comparison lemmas (`misere_move_part1`–`4`, `misere_move_iff_wythoff_move`), and outside-`{0, ..., 7}^2` coincidence of variant misère $\mathcal{P}$-positions and classical Wythoff $\mathcal{P}$-positions (`isPPosition_wythoff_iff_isMiserePPosition_wythoffVar`).
- [`VariantNimSum.lean`](Papers/arxiv_2510_11767/VariantNimSum.lean): disjunctive sum with a one-stone Nim heap (`wythoffVarNimSum`), $\mathcal{P}$-position sets `P₃` and `P₄`, proof of `P₃ = P₄`, and the outside-`{0, ..., 7}^2` Grundy-value-`1` characterization (`grundy_wythoffVar_eq_one_iff_isPPosition_wythoff`), verified jointly on the intended-domain witnesses `(6, 10)` and `(4, 8)`.
