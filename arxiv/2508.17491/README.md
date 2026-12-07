# A Refinement of the Crank-Mex Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source audited: `Crank-Mex_Theorem.tex` (*A Refinement of the Crank-Mex Theorem*, George E. Andrews and Moshe Newman, `arXiv:2508.17491`, *The Ramanujan Journal* (2025), DOI `10.1007/s11139-025-01236-x`).

None.

*(Note: In the Section 2 alternating $q$-binomial identity, the tacit index bound $1 \le N$ ensuring $N - 1 \ge 0$ is made explicit as `hN : 1 ≤ N` in `Papers.arxiv_2508_17491.lemma3`.)*

## Source & Attribution

- **Title**: *A Refinement of the Crank-Mex Theorem*
- **Author(s)**: George E Andrews, Moshe Newman
- **Copyright**: Copyright © 2025 George E Andrews, Moshe Newman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17491 (`arXiv:2508.17491v1`); DOI: `10.1007/s11139-025-01236-x`; *The Ramanujan Journal* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of George E. Andrews and Moshe Newman's paper *A Refinement of the Crank-Mex Theorem* (`Crank-Mex_Theorem.tex`, `arXiv:2508.17491`). All definitions, intermediate identities, combinatorial generating-function expansions, and theorems from Sections 1–3 are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Scope note**: Section 4 (*Conclusion*) contains prose remarks on prior literature and an open question asking for a direct combinatorial proof of the refined identity using Konan's method; it makes no formal mathematical claim. In the Section 2 alternating $q$-binomial lemma (`lemma3`), the tacit index hypothesis $1 \le N$ is stated explicitly. Theorem 2 (`theorem2`) is proved for all $n \in \mathbb{N}$ (strictly generalizing the paper's $n \ge 1$ assumption, as the identity also holds at $n = 0$).

## Module Map

- `Papers/arxiv_2508_17491.lean`: top-level module re-exporting all submodules under `Papers.arxiv_2508_17491`.
- `Papers/arxiv_2508_17491/Defs.lean`: partition statistics (`onesCount`, `gtOnesCount`, `crank`, `nonOnePartsCount`), refined and total counts (`nonnegCrankCount`, `oddMexCount`, `totalNonnegCrankCount`, `totalOddMexCount`), piecewise Gaussian $q$-binomial (`gaussianBinom`), and bivariate generating functions (`mexGenFun`, `crankGenFun`).
- `Papers/arxiv_2508_17491/SeriesIdentities.lean`: algebraic and analytic rearrangements of `mexGenFun`, `gaussianBinom` quotient formulas, the Andrews–Garvan crank expansion (`andrewsGarvan_crankGenFun_eq`), telescoping prefix identity (`one_sub_add_tsum_div_qPochhammer`), double-series and tail forms of `crankGenFun`, and the finite alternating $q$-binomial lemma (`lemma3_qBinom`, `lemma3`).
- `Papers/arxiv_2508_17491/WeightedProduct.lean`: Euler product for bounded weighted integer partitions (`hasSum_partWeight_eq_tprod`), dominated Fubini helper (`hasSum_sum_finset_eq_tsum_tsum`), and no-ones generating series (`hasSum_noOnes`).
- `Papers/arxiv_2508_17491/MexGenFun.lean`: combinatorial generating-function expansion for odd mex (`hasSum_mexGenFun`).
- `Papers/arxiv_2508_17491/CrankGenFun.lean`: decomposed combinatorial generating-function expansion for nonnegative crank (`hasSum_crankGenFun_decomp`).
- `Papers/arxiv_2508_17491/MainTheorem.lean`: infinite-product clearing and $z^N$ coefficient comparison proving `mexGenFun_eq_crankGenFun`, `hasSum_crankGenFun`, `theorem2`, `theorem1`, and non-vacuity swap witnesses (`crank_mex_witnesses`).
- `## Formalization Notes`: compiled-source discrepancy log (`None.`).

## Source Correspondence

| Compiled source (`Crank-Mex_Theorem.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, Eq.: $\omega(\pi)$, $\eta(\pi)$, crank $c(\pi)$ | `onesCount`, `gtOnesCount`, `crank` |
| Section 1, `\label{thm2}`: partition counts | `nonOnePartsCount`, `nonnegCrankCount`, `oddMexCount`, `totalNonnegCrankCount`, `totalOddMexCount` |
| Section 1, Theorem 1 | `theorem1` |
| Section 1, Theorem 2 | `theorem2` |
| Section 2, $\genfrac{[}{]}{0pt}{}{A}{B}$ | `gaussianBinom`, `gaussianBinom_eq_qPochhammer_div`, `gaussianBinom_eq_qPochhammer_div_of_norm_lt_one` |
| Section 2, $M(z,q)$ and algebraic form | `mexGenFun`, `mexGenFun_eq_inv_qPochhammerInf_mul_grouped`, `mexGenFun_eq_inv_qPochhammerInf_mul`, `hasSum_mexGenFun` |
| Section 2, Andrews–Garvan expansion & $K(z,q)$ | `andrewsGarvan_crankGenFun_eq`, `crankGenFun`, `one_sub_add_tsum_div_qPochhammer`, `crankGenFun_eq_double_tsum`, `crankGenFun_eq_tail_tsum`, `hasSum_crankGenFun` |
| Section 2, Lemma (alternating $q$-binomial sum) | `lemma3_qBinom`, `lemma3` |
| Section 3, $M(z,q) = K(z,q)$ | `mexGenFun_eq_crankGenFun` |
| Non-vacuity and swap witnesses ($n = 1$ and $n = 4, k = 1$) | `crank_mex_witnesses` |
