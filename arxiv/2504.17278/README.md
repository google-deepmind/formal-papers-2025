# An Upper Bound on Generalized Cospectral Mates of Oriented Graphs Using Skew-Walk Matrices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Raza, Ahmad, Shabbir, Koutsoukos, and Abbas,
*An upper bound on generalized cospectral mates of oriented graphs using skew-walk matrices*
(`arXiv:2504.17278v2`, DOI: `10.1016/j.laa.2026.06.009`, source file `simple.tex`).

All declarations are formalized inside `namespace Papers.arxiv_2504_17278` and proved strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All
definitions, lemmas, theorems, corollaries, and concrete examples in Sections 1–4 of the paper are
formalized (`Section 5` and `Section 6` are expository control-theoretic discussion and concluding
remarks with no formal theorems or lemmas).

## Formalization Notes

The notes below record minor statement-level clarifications observed while formalizing
`simple.tex` (`arXiv:2504.17278v2`). Each item is backed by a compiling witness under standard Lean
axioms in [Examples.lean](Papers/arxiv_2504_17278/Examples.lean), and the formalized statements are noted alongside it.

1. **Quantifier scope in Theorem 2.1**
   - *Source phrasing*: *"Let $D$ be a controllable oriented graph. Then there exists an oriented
     graph $C$ such that $D$ and $C$ have the same generalized skew-spectrum if and only if there
     exists a unique rational orthogonal matrix $Q$ such that: $Q^{\mathrm{T}} S(D) Q = S(C)$,
     $Qe = e$."*
   - *Note*: Under a literal outer-existential reading (both $C$ existential on the left and
     `∃! Q, Q ∈ Γ(D)` on the right), uniqueness of $Q$ fails for any controllable oriented graph
     admitting a non-permutation matrix in $\Gamma(D)$ (e.g. `ex2D` of order $6$, where both
     `1` and `ex2Q` lie in `Γ(ex2D)` and have distinct levels $1 \ne 191$), as verified in
     `Papers.arxiv_2504_17278.errata_theorem_q_existential_counterexample`. Fixing the target
     oriented graph $C$ across both sides of the equivalence (matching Li et al., 2023) yields the
     exact equivalence formalized in `Papers.arxiv_2504_17278.theorem_q` and
     `Papers.arxiv_2504_17278.theorem_q_mem_gammaSet`.

2. **Sign and small-order conventions in Lemma 2.5**
   - *Source phrasing*: *"Let $D \in \mathcal{F}_n$, then $\operatorname{rank}_2(W(D)) =
     \lceil n/2 \rceil$ and the SNF of $W(D)^{\mathrm{T}}$ is $N = \operatorname{diag}(1, \dots, 1,
     2, \dots, 2, 2b)$, where $b$ is an odd square-free integer."*
   - *Note*: Because $\det W(D) = 2^{\lfloor n/2 \rfloor} b$ can be negative (for example, $b = -1$
     for the 2-vertex oriented graph `0 → 1`, and $b = -1799$ in Example 4.1), while canonical
     Smith normal form invariant factors are positive integers, the last invariant factor is
     $2|b|$ rather than $2b$. In addition, when $n = 1$ ($\lfloor 1/2 \rfloor = 0$), the trailing
     block of length $\lfloor n/2 \rfloor$ is empty and the SNF is $(1)$, without a $2|b|$ entry.
     Both points are witnessed in
     `Papers.arxiv_2504_17278.errata_lemma_snf_structure_sign_and_small_n`, and the corresponding
     statements are proved in `Papers.arxiv_2504_17278.lemma_snf_structure` and
     `Papers.arxiv_2504_17278.lemma_snf_structure_of_two_le`.

3. **Divisibility and orthogonality variants of Lemma 3.1**
   - *Note*: In `simple.tex` (`arXiv:2504.17278v2`), Lemma 3.1 explicitly includes the hypothesis
     $k \mid x$, which is formalized directly in `Papers.arxiv_2504_17278.lemma_level_mod_of_dvd`.
     For completeness, `Papers.arxiv_2504_17278.lemma_level_mod` also proves that $k \mid x$
     follows automatically when $Q \in O_n(\mathbb{Q})$ on a nonempty vertex set, and
     `Papers.arxiv_2504_17278.errata_lemma_level_mod_counterexample` illustrates that for a general
     rational matrix $Q$ the hypothesis $k \mid x$ cannot be dropped (e.g. $Q = (2)$, $x = 1$,
     $k = 2$).

## Source & Attribution

- **Title**: *An upper bound on generalized cospectral mates of oriented graphs using skew-walk matrices*
- **Author(s)**: Muhammad Raza, Obaid Ullah Ahmad, Mudassir Shabbir, Xenofon Koutsoukos, Waseem Abbas
- **Copyright**: Copyright © 2026 Muhammad Raza, Obaid Ullah Ahmad, Mudassir Shabbir, Xenofon Koutsoukos, Waseem Abbas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17278v2 (`arXiv:2504.17278v2`); DOI: https://doi.org/10.1016/j.laa.2026.06.009; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents | Source results |
|:--- |:--- |:--- |
| [Papers/arxiv_2504_17278.lean](Papers/arxiv_2504_17278/) | Root export umbrella | — |
| [Defs.lean](Papers/arxiv_2504_17278/Defs.lean) | `orientationSign`, `skewAdjMatrix`, `skewWalkMatrix`, `finSkewWalkMatrix`, `IsControllable`, `AreGeneralizedSkewCospectral`, `IsGeneralizedSkewCospectralMate`, `IsSelfTranspose`, `IsDGSS`, `IsWDGSS`, `InFamilyF`, `gammaSet`, `level` | Sections 1–2 |
| [RationalOrthogonal.lean](Papers/arxiv_2504_17278/RationalOrthogonal.lean) | `theorem_q`, `theorem_q_mem_gammaSet`, `lemma_q`, `lemma_q_of_cospectral`, `lemma_permutation`, `lemma_level_mod`, `lemma_level_mod_of_dvd`, `lemma_dnq` | Theorem 2.1, Lemmas 2.2, 2.4, 3.1, 3.2 |
| [WalkParitySNF.lean](Papers/arxiv_2504_17278/WalkParitySNF.lean) | Walk-sum parity, `rank_skewWalkMatrix_zmod_two_le`, `two_pow_half_dvd_det_skewWalkMatrix`, `lemma_snf_structure`, `lemma_snf_structure_of_two_le`, `lemma_2_out` | Lemmas 2.5, 2.6 |
| [PrimeLevelMates.lean](Papers/arxiv_2504_17278/PrimeLevelMates.lean) | `lemma_level_dn`, `lemma_rank`, `corollary_linear_basis`, `lemma_uv`, `lemma_p_out`, `lemma_isomorphic` | Lemmas 3.3, 3.4, 3.6–3.8, Corollary 3.5 |
| [MainBounds.lean](Papers/arxiv_2504_17278/MainBounds.lean) | `theorem_main`, `theorem_main_fin`, `theorem_main_family`, `isDGSS_of_inFamilyF_of_oddPrimeFactorCount_eq_zero`, `corollary_wdgss`, `corollary_wdgss_nat`, `corollary_wdgss_fin` | Theorem 1.1, Corollary 3.9 |
| [Examples.lean](Papers/arxiv_2504_17278/Examples.lean) | Tight `n = 7` example (`ex1D`, `ex1C`, `ex1_tight_card`), `n = 6` WDGSS example (`ex2D`, `ex2D_isWDGSS`), and statement-clarification witnesses (`errata_*`) | Section 4 (Examples 4.1–4.2, Figures 1–2) |

## Statement Notes

See `## Formalization Notes` for minor statement-level clarifications regarding the quantifier
scope of Theorem 2.1, sign and `n = 1` conventions in Lemma 2.5, and the `k ∣ x` / orthogonality
variants of Lemma 3.1, each accompanied by a verified Lean 4 witness in `Examples.lean`.
