# On 2-Color Partitions Where One of the Colors Is Multiples of $5^k$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On 2-color partitions where one of the color is multiples of $5^k$*
- **Author(s)**: Shivashankar C., HemanthKumar B., D. S. Gireesh
- **Copyright**: Copyright © 2025 Shivashankar C., HemanthKumar B., D. S. Gireesh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.10113 (`arXiv:2503.10113v1`); arXiv math.NT (2025-03-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, preliminary lemmas, generating-function identities, 5-adic valuation bounds, main Ramanujan-type congruences, and corollaries of `arXiv:2503.10113v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2503_10113`.

Specifically, the formalization establishes:
- The combinatorial definition and generating series $\sum_{n \ge 0} p_{1,\ell}(n) q^n = \frac{1}{f_1 f_\ell}$ (Eq. (1.4)) on canonical colored/weighted partition carriers.
- Ramanujan's 5-dissection $f_1 = f_{25}(R(q^5) - q - q^2 R^{-1}(q^5))$ (Eq. (4.10)) proved from bilateral Jacobi theta series and Watson's quintuple product specializations, together with Ramanathan's congruence $p_{-2}(5n + s) \equiv 0 \pmod{5}$ for $s \in \{2, 3, 4\}$ (Eq. (4.7)) and the modular equation for $R(q)^5$.
- Hirschhorn--Hunt's huffing-operator identities (Lemmas 2.1 and 2.2, Eqs. (2.1)--(2.5)) and generating functions for $p(5^k n + \delta_k)$ (Eqs. (1.2)--(1.3)).
- Theorems 3.1 and 3.2 (Eqs. (3.1), (3.3), and (3.4)) giving explicit generating functions for $p_{1, 5^{2k-1}}$ and $p_{1, 5^{2k}}$ across arithmetic progressions modulo powers of $5$.
- Lemmas 4.1--4.4 (Eqs. (4.1)--(4.5)) bounding the 5-adic valuations of the Hirschhorn--Hunt matrix entries and coefficient arrays.
- Theorem 1.1 (Eqs. (1.11)--(1.15)) establishing all five infinite families of congruences for $p_{1, 5^{2k-1}}(n)$ and $p_{1, 5^{2k}}(n)$ modulo powers of $5$, along with corollaries recovering Wang's congruences (Eqs. (1.6)--(1.8)) for $p_{1,5}(n)$ and Ranganath's congruences (Eqs. (1.9)--(1.10)) for $p_{1,25}(n)$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (Eqs. (1.2)--(1.4), $M$, $\mathbf{x}_k$) | [`Definitions.lean`](Papers/arxiv_2503_10113/Definitions.lean) | `TwoColorMultPartition`, `twoColorMultPartitionCount`, `twoColorMultPartitionSeries_mul_euler_eq_one`, `huffingFive`, `deltaFivePow`, `hhMatrix`, `hhCoeff` |
| Section 4 (Eqs. (4.7) and (4.10)) | [`QuintupleProduct.lean`](Papers/arxiv_2503_10113/QuintupleProduct.lean), [`FiveDissection.lean`](Papers/arxiv_2503_10113/FiveDissection.lean) | `quintuple_product_five_one_int`, `quintuple_product_five_two_int`, `rogersRamanujan`, `pentagonalSeries_five_dissection`, `ramanathan_pNegTwo_congruence` |
| Section 2 (Modular equation for $R(q)^5$ & Lemmas 2.1--2.2: Eqs. (2.1)--(2.5)) | [`HirschhornHuntBase.lean`](Papers/arxiv_2503_10113/HirschhornHuntBase.lean), [`HirschhornHunt.lean`](Papers/arxiv_2503_10113/HirschhornHunt.lean) | `rogersRamanujan_modular_eq`, `hh_huffing_pow`, `hh_lemma_Gu`, `hh_lemma_H6i_add_one`, `hh_lemma_H6i_add_two`, `hh_lemma_H6i` |
| Section 1 (Eqs. (1.2)--(1.3)) & Section 3 (Theorems 3.1--3.2: Eqs. (3.1), (3.3), (3.4)) | [`GeneratingFunctions.lean`](Papers/arxiv_2503_10113/GeneratingFunctions.lean) | `hh_gf_odd`, `hh_gf_even`, `offsetOdd`, `offsetEvenOddBeta`, `offsetEvenEvenBeta`, `twoColorMult_gf_odd`, `twoColorMult_gf_even_oddBeta`, `twoColorMult_gf_even_evenBeta` |
| Section 4 (Lemmas 4.1--4.4: Eqs. (4.1)--(4.5)) & Section 1 (Theorem 1.1: Eqs. (1.11)--(1.15); Wang: Eqs. (1.6)--(1.8); Ranganath: Eqs. (1.9)--(1.10)) | [`Congruences.lean`](Papers/arxiv_2503_10113/Congruences.lean) | `five_pow_dvd_hhMatrix`, `five_pow_dvd_hhCoeff_odd`, `five_pow_dvd_seqYOdd`, `five_pow_dvd_seqYEven_odd`, `five_pow_dvd_seqYEven_even`, `twoColorMult_congruence_c1`--`c4`, `twoColorMult_congruence_c6`, `wang_congruences_cor`, `ranganath_congruences_cor` |
| Root re-export | [`arxiv_2503_10113.lean`](Papers/arxiv_2503_10113/) | Imports and re-exports all seven paper modules |

## Formalization Notes

- **Floor brackets in Lemma 4.1 (Eq. (4.1))**: In `main.tex`, Lemma 4.1 (Eq. (4.1)) is printed as $\pi(m_{i,j}) \ge (5j - i - 1)/2$ without floor brackets, which does not hold literally when $5j - i - 1$ is odd (for example, on the diagonal entry $m_{1,1} = 5$, where $\pi(5) = 1 < 3/2$). The proofs of Lemmas 4.3 and 4.4 in `main.tex` apply Lemma 4.1 with floor brackets, matching Hirschhorn and Hunt's Lemma 4.1. Accordingly, `five_pow_dvd_hhMatrix` and `fiveVal_hhMatrix` in [`Congruences.lean`](Papers/arxiv_2503_10113/Congruences.lean) formalize the intended bound $\pi(m_{i,j}) \ge \lfloor (5j - i - 1)/2 \rfloor$ (equivalently, $5^{\lfloor (5j - i - 1)/2 \rfloor} \mid m_{i,j}$).
- **Equation numbering in Theorem 1.1 and Section 1**: Theorem 1.1 consists of five congruence families, Eqs. (1.11)--(1.15), formalized by `twoColorMult_congruence_c1` (Eq. (1.11)), `twoColorMult_congruence_c2` (Eq. (1.12)), `twoColorMult_congruence_c3` (Eq. (1.13)), `twoColorMult_congruence_c4` (Eq. (1.14)), and `twoColorMult_congruence_c6` (Eq. (1.15)); the source `.tex` file contains a commented-out equation between Eqs. (1.14) and (1.15) that does not appear in the compiled paper. Likewise, Wang's three congruences (Eqs. (1.6)--(1.8)) and Ranganath's two congruences (Eqs. (1.9)--(1.10)) are all formalized in `wang_congruences_cor` and `ranganath_congruences_cor`, respectively.
- **Explicit index convention in Lemma 2.1 (Eq. (2.1))**: Lemma 2.1 implicitly assumes $i \ge 1$; `hh_lemma_Gu` in [`HirschhornHunt.lean`](Papers/arxiv_2503_10113/HirschhornHunt.lean) makes `1 ≤ i` explicit.
