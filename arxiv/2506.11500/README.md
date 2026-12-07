# Intrinsic Topologies of Groups (`arXiv:2506.11500v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> S. Bardyla, L. Elliott, J. D. Mitchell, and Y. Péresse,
> *A note on intrinsic topologies of groups*,
> `arXiv:2506.11500v2` (2025).

## Scope

Every definition, lemma, proposition, theorem, and corollary in Sections 1, 2 (Theorem 1.6, Remark 2.2, and Theorem 1.19), 3 (Lemmas 3.2–3.3, Theorem 1.12, and Corollary 3.4), and 4 (Lemmas 4.1–4.3 and Theorem 1.20) is formalized in `namespace Papers.arxiv_2506_11500` from Mathlib, TauCeti, and shared `PaperLib` foundations. Lemma 4.2 is proved in sharp amended form for $x \neq y$ (`isClosed_setwiseStabilizerPair`), while the false $x = y$ diagonal case is refuted via an explicit counterexample (`setwiseStabilizerPair_self_not_isClosed`); see `## Formalization Notes`.

## Formalization Notes

1. **Lemma 4.2 (lines 795–803 of `Group_paper__Serhii_version___1_.tex`, `arXiv:2506.11500v2`)**:
   - **Note**: Lemma 4.2 states that for an infinite set $X$ and all $x, y \in X$, the setwise stabilizer $\mathrm{Sym}(X)_{\{x, y\}}$ is a closed subset of $(\mathrm{Sym}(X), \mathfrak{Z}(\mathrm{Sym}(X)))$, defining $\phi_{x, y} \in \mathrm{Sym}(X)$ by $(x)\phi_{x, y} = y$, $(y)\phi_{x, y} = x$, and fixing all other points, and identifying $\mathrm{Sym}(X)_{\{x, y\}}$ with the centralizer of $\phi_{x, y}$. When $x = y$, $\{x, x\} = \{x\}$ so $\mathrm{Sym}(X)_{\{x, x\}} = U_{x, x} = \{f \in \mathrm{Sym}(X) : f(x) = x\}$, whereas $\phi_{x, x} = \mathrm{id}_X$ commutes with every element of $\mathrm{Sym}(X)$. For every infinite set $X$, $U_{x, x}$ is a proper dense subset of $(\mathrm{Sym}(X), \mathfrak{Z}(\mathrm{Sym}(X)))$ (by Theorem 1.12 / Section 3) and therefore is not closed. Theorem 1.20 (line 839) only applies Lemma 4.2 to $y \in X \setminus \{x\}$, where $x \neq y$ holds.
   - **Counterexample**: `Papers.arxiv_2506_11500.setwiseStabilizerPair_self_not_isClosed` in [`SetwiseStabilizerCounterexample.lean`](Papers/arxiv_2506_11500/SetwiseStabilizerCounterexample.lean) proves that on $X = \mathbb{N}$ with $x = y = 0$, $\mathrm{Sym}(\mathbb{N})_{\{0, 0\}}$ is not closed in $(\mathrm{Sym}(\mathbb{N}), \mathfrak{Z}(\mathrm{Sym}(\mathbb{N})))$.
   - **Formalized statement**: `Papers.arxiv_2506_11500.isClosed_setwiseStabilizerPair` in [`SymHausdorffMarkov.lean`](Papers/arxiv_2506_11500/SymHausdorffMarkov.lean) proves that $\mathrm{Sym}(X)_{\{x, y\}}$ is closed in $(\mathrm{Sym}(X), \mathfrak{Z}(\mathrm{Sym}(X)))$ whenever $x \neq y$.

## Source & Attribution

- **Title**: *A note on intrinsic topologies of groups*
- **Author(s)**: S. Bardyla, L. Elliott, J. D. Mitchell, Y. Péresse
- **Copyright**: Copyright © 2025 S. Bardyla, L. Elliott, J. D. Mitchell, Y. Péresse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11500 (`arXiv:2506.11500v2`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are a mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (Theorems 1.8, 1.9, 1.12; Corollaries 1.13, 1.15) | [`NoAlgebraicityZariski.lean`](Papers/arxiv_2506_11500/NoAlgebraicityZariski.lean), [`NoAlgebraicityCorollaries.lean`](Papers/arxiv_2506_11500/NoAlgebraicityCorollaries.lean) | `boundedGroupZariskiTopology_four_eq_groupZariskiTopology`, `preirreducibleSpace_semigroupZariskiTopology_of_hasNoAlgebraicity`, `preirreducibleSpace_boundedGroupZariskiTopology_three`, `boundedGroupZariskiTopology_four_ne_semigroupZariskiTopology`, `boundedGroupZariskiTopology_dichotomy` |
| Section 1 & Section 2 (Theorem 1.6, Remark 2.2, Theorem 1.19) | [`MarkovTopologies.lean`](Papers/arxiv_2506_11500/MarkovTopologies.lean), [`SeparatingZariski.lean`](Papers/arxiv_2506_11500/SeparatingZariski.lean) | `groupHausdorffMarkovTopology`, `semigroupHausdorffMarkovTopology`, `semigroupFrechetMarkovTopology`, `discreteTopology_semigroupFrechetMarkov_iff`, `exists_countable_commGroup_strict_zariski_chain`, `componentGroupMulEquiv`, `exists_shelah_group_discrete_frechetMarkov_non_discrete_zariski` |
| Section 3 (Lemmas 3.2–3.3, Theorem 1.12, Corollary 3.4) | [`NoAlgebraicityZariski.lean`](Papers/arxiv_2506_11500/NoAlgebraicityZariski.lean), [`NoAlgebraicityCorollaries.lean`](Papers/arxiv_2506_11500/NoAlgebraicityCorollaries.lean) | `isTopologicalBasis_nice_zariskiSet`, `hasNoAlgebraicity_iff_forall_pEquiv`, `monoidPolyCoeffs`, `evalCoeffsRight`, `exists_mem_zariskiSet`, `not_t2Space_semigroupZariskiTopology_of_hasNoAlgebraicity`, `not_continuousMul_semigroupZariskiTopology_of_hasNoAlgebraicity` |
| Section 4 (Lemmas 4.1–4.3, Theorem 1.20) | [`SymHausdorffMarkov.lean`](Papers/arxiv_2506_11500/SymHausdorffMarkov.lean), [`SetwiseStabilizerCounterexample.lean`](Papers/arxiv_2506_11500/SetwiseStabilizerCounterexample.lean) | `isOpen_pointStabilizer_iff_isClosed`, `isClosed_setwiseStabilizerPair`, `setwiseStabilizerPair_self_not_isClosed`, `pointStabilizer_maximal_subsemigroup`, `subsemigroupClosure_insert_pointStabilizer_eq_top`, `semigroupHausdorffMarkovTopology_perm_eq_pointwise` |
