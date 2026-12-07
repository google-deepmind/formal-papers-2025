# Basis Partitions and Their Signature (`arXiv:2507.14734v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Basis partitions and their signature*
- **Author(s)**: Krishnaswami Alladi
- **Copyright**: Copyright © 2025 Krishnaswami Alladi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14734 (`arXiv:2507.14734v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview

This directory contains a complete Lean 4 formalization of Krishnaswami Alladi's paper *Basis partitions and their signature* (`arXiv:2507.14734v2`), exported through `Papers/arxiv-2507.14734.lean` inside `namespace Papers.arxiv_2507_14734` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given an integer partition $\pi$ with Ferrers–Young diagram $\mu$ of Durfee square size $k$, Dyson's successive rank vector ${\bf r}(\pi) = (r_1, \dots, r_k) \in \mathbb{Z}^k$ measures the hook differences $r_i = \mathrm{rowLen}_{i-1}(\mu) - \mathrm{colLen}_{i-1}(\mu)$ across the $k$ principal hooks. A **basis partition** (introduced by Gupta and studied by Nolan, Savage, Andrews, and Alladi) is the unique partition of minimal weight among all partitions sharing a given successive rank vector ${\bf r}$. Alladi develops a combinatorial and $q$-series theory of basis partitions around a statistic called the **signature** $\Sigma(\pi)$ (the number of distinct part sizes appearing below the Durfee square), and extends the theory to **complete basis partitions** and to **2-modular Ferrers graphs** of partitions with non-repeating odd parts ($P_{o,d}$):

1. **Ordinary Basis Partitions, Sliding, and Parity Cancellation (Sections 1–6)**:
   - Gupta's fiber observation, structural characterization of basis partitions (no row below the Durfee square equals in length a column to the right of the Durfee square), and unique existence of a basis diagram for every successive rank vector ${\bf r} \in \mathbb{Z}^k$.
   - Principal-hook bijection between **primary** basis partitions ($\Sigma(\pi) = 0$) and **Rogers–Ramanujan** (gap-$\ge 2$) partitions $R(n)$, together with column-to-row subset sliding generating all $2^{\nu_s(\pi)}$ basis partitions associated with a Rogers–Ramanujan partition $\pi$ (**Theorems 1, 2, 4(i), and 4(ii)**).
   - Bivariate $q$-series collapse at $z = -1$, combinatorial Franklin-type block-sliding involution on Type B and Type R basis diagrams proving $b_e(n) - b_o(n) = 1$ on perfect squares and $0$ otherwise (**Theorem 3**), and the conjugation involution establishing that $b(n)$ is odd if and only if $n$ is a square.
2. **Prescribed Signature and Vector Partitions (Section 7)**:
   - Binomial-weighted Rogers–Ramanujan identity for basis partitions of prescribed signature $j$ and Durfee size $k$ (**Theorem 5**), $q$-binomial expansion of $q^{k^2}(-zq; q)_k / (q; q)_k$, extraction of the coefficient of $z^j$, and bijection with bipartite vector partitions $(\pi_3, \pi_2)$ where $\pi_3$ has $j$ parts $\ge 2$ with gaps $\ge 3$ and $\pi_2 \in R$ has parts $\ge 2j + 1$ (**Theorem 6**).
3. **Complete Basis Partitions (Section 8)**:
   - Combinatorics of complete basis partitions (whose non-Durfee arms/legs realize every positive length $< k$), signature-parity equidistribution for all $n \ge 2$ (**Theorem 7**), and $D_3$-weighted enumeration of $b_c(n)$ with $4 \mid b_c(n)$ for $n \ge 5$ (**Theorem 8** and Equation `(8.4)`).
4. **Basis and Minimal Basis Partitions in $P_{o,d}$ via 2-Modular Graphs (Section 9)**:
   - Bijection between partitions with non-repeating odd parts ($P_{o,d}$) and 2-modular Ferrers graphs (`TwoModGraph`), 2-modular successive ranks, backward dynamic-programming construction and structural characterization of **minimal basis partitions** in $P_{o,d}$ (**Theorems 9 and 10**), and exact parameterization of rank fibers (`rankFiberEquiv`, cardinality $2^{|\mathrm{ones}(G(\mu))|}$).
   - Principal-hook bijection between primary 2-modular graphs and **special partitions** $\Psi(n)$ together with 2-modular sliding (**Theorem 11**), two-case $q$-series decompositions, $(b, z)$-weighted parity cancellation in $P_{o,d}$ (**Theorem 12**), $\ell$-signature parity cancellation for minimal basis partitions (**Theorem 13**), and Andrews' bivariate generating series $G(a, z; q)$.

---

## Module Architecture

| File | Contents |
| :--- | :--- |
| `Papers/arxiv-2507.14734.lean` | Root umbrella module re-exporting all 17 submodules. |
| `Papers/arxiv-2507.14734/Defs.lean` | Core definitions for ordinary partitions: successive ranks, signature $\Sigma(\pi)$, basis/primary/Rogers–Ramanujan/complete-basis predicates, strict-gap counts $\nu_s$, and $D_3$-weights. |
| `Papers/arxiv-2507.14734/BasisCore.lean` | Durfee arm/leg multiplicities, constructive `Papers.arxiv_2507_14734.basisOfRankVector`, disjointness characterization (`Papers.arxiv_2507_14734.isBasisDiagram_iff_basisChar`), and `Papers.arxiv_2507_14734.signature_eq_bottomDistinctCount`. |
| `Papers/arxiv-2507.14734/RankVectors.lean` | Unique basis diagram per rank vector (`Papers.arxiv_2507_14734.existsUnique_basisDiagram_of_rankVector`, `Papers.arxiv_2507_14734.basisDiagramEquivRankVector`), Gupta's fiber counts (`Papers.arxiv_2507_14734.gupta_rankVector_fiber_card`), and diagonal hook bijection (`Papers.arxiv_2507_14734.primaryEquivRogersRamanujan`). |
| `Papers/arxiv-2507.14734/SlidingBijection.lean` | Column-to-row sliding bijection (`Papers.arxiv_2507_14734.slidingEquivBasis`) and **Theorems 1, 2, 4(i), 4(ii), and 5** (`Papers.arxiv_2507_14734.theorem_1`, `Papers.arxiv_2507_14734.theorem_2`, `Papers.arxiv_2507_14734.theorem_4_i`, `Papers.arxiv_2507_14734.theorem_4_ii`, `Papers.arxiv_2507_14734.theorem_5`). |
| `Papers/arxiv-2507.14734/FranklinInvolution.lean` | Type B / Type R trichotomy, Franklin block-sliding involution (`Papers.arxiv_2507_14734.franklinDiagram`, `Papers.arxiv_2507_14734.franklinDiagram_involutive`, `Papers.arxiv_2507_14734.franklinBasisEquiv`), **Theorem 3** (`Papers.arxiv_2507_14734.theorem_3`, `Papers.arxiv_2507_14734.theorem_3_int`), and conjugation parity (`Papers.arxiv_2507_14734.odd_basisTotalCount_iff_isSquare`). |
| `Papers/arxiv-2507.14734/GeneratingSeries.lean` | Formal power series in $R\llbracket X \rrbracket$ for Sections 2 and 5 (`Papers.arxiv_2507_14734.eq_2_1_durfee_series`, `Papers.arxiv_2507_14734.eq_2_3_basis_series`, `Papers.arxiv_2507_14734.eq_2_6_hirschhorn_factor`, `Papers.arxiv_2507_14734.eq_5_2_basis_sig_series`, `Papers.arxiv_2507_14734.eq_5_3_theta_series`). |
| `Papers/arxiv-2507.14734/SignaturePartitions.lean` | Master gap-$d$ staircase bijection, $q$-binomial expansion (`Papers.arxiv_2507_14734.eq_7_2_qbinom_expansion`), fixed-signature generating series (`Papers.arxiv_2507_14734.eq_7_3_fixed_sig_series`), and **Theorem 6** (`Papers.arxiv_2507_14734.theorem_6`, `Papers.arxiv_2507_14734.theorem_6_antidiagonal`). |
| `Papers/arxiv-2507.14734/CompleteBasis.lean` | Combinatorics of complete basis partitions (`Papers.arxiv_2507_14734.isCompleteBasis_iff_succRank_ne_succ`), primary-distinct / $D_3$ bijections (`Papers.arxiv_2507_14734.primaryDistinctEquivD3`), sliding bijection, and signature polynomial identities. |
| `Papers/arxiv-2507.14734/CompleteSeries.lean` | Repaired Section 8 generating series (`Papers.arxiv_2507_14734.repaired_eq_8_2_coeff`, `Papers.arxiv_2507_14734.repaired_eq_8_3_coeff`), **Theorem 7** (`Papers.arxiv_2507_14734.theorem_7`, `Papers.arxiv_2507_14734.theorem_7_even`), **Theorem 8** (`Papers.arxiv_2507_14734.theorem_8_repaired`), divisibility by $4$ for $n \ge 5$ (`Papers.arxiv_2507_14734.remark_8_4_dvd_four`), and counterexamples to the printed misprints. |
| `Papers/arxiv-2507.14734/TwoModularGraph.lean` | 2-Modular Ferrers graphs (`Papers.arxiv_2507_14734.TwoModGraph`), bijection with odd-distinct partitions (`Papers.arxiv_2507_14734.twoModEquivOddDistinct`), conjugation, 2-modular successive ranks, and basis/minimal-basis/primary predicates in $P_{o,d}$. |
| `Papers/arxiv-2507.14734/TwoModularCoords.lean` | Coordinate representation (`Papers.arxiv_2507_14734.TwoModGraph.ofCoords`, `Papers.arxiv_2507_14734.TwoModGraph.ext_coords`) of 2-modular Ferrers graphs in terms of Durfee corner parity, even multiplicities, and odd-corner indicators. |
| `Papers/arxiv-2507.14734/MinimalBasis.lean` | Backward dynamic-programming sign recurrence (`Papers.arxiv_2507_14734.optOddSign`), constructive minimal-basis builder (`Papers.arxiv_2507_14734.minBasisOfRankVector`), Lipschitz DP lower bound, and **Theorems 9 and 10** (`Papers.arxiv_2507_14734.theorem_9`, `Papers.arxiv_2507_14734.theorem_10`). |
| `Papers/arxiv-2507.14734/RankFibers.lean` | Exact rank-vector fiber bijection (`Papers.arxiv_2507_14734.rankFiberEquiv`, `Papers.arxiv_2507_14734.card_rankFiber`) of cardinality $2^{|\mathrm{ones}(G(\mu))|}$ and counterexample (`Papers.arxiv_2507_14734.erratum_allowable_hooks_counterexample`) to literal geometric allowable hooks. |
| `Papers/arxiv-2507.14734/SpecialPartitions.lean` | 2-Modular sliding equivalence (`Papers.arxiv_2507_14734.slidingEquivBasis2Mod`), principal-hook bijection with special partitions (`Papers.arxiv_2507_14734.primary2ModEquivSpecial`), repaired **Theorem 11** (`Papers.arxiv_2507_14734.theorem_11_repaired_count`, `Papers.arxiv_2507_14734.theorem_11_repaired_poly`), and counterexamples at $n = 5$ and $n = 7$. |
| `Papers/arxiv-2507.14734/TwoModularSeries.lean` | Two-case $q$-series decomposition for basis partitions in $P_{o,d}$ (`Papers.arxiv_2507_14734.eq_9_5_case2_series`, `Papers.arxiv_2507_14734.eq_9_6_case1_series`, `Papers.arxiv_2507_14734.eq_9_8_basis2Mod_refined_coeff`), cancellation at $z = -1$ (`Papers.arxiv_2507_14734.eq_9_11_parity_collapse`), and **Theorem 12** (`Papers.arxiv_2507_14734.theorem_12`). |
| `Papers/arxiv-2507.14734/MinimalBasisSeries.lean` | Two-case $\ell$-signature $q$-series decomposition for minimal basis partitions in $P_{o,d}$ (`Papers.arxiv_2507_14734.minBasis2ModCase1Series`, `Papers.arxiv_2507_14734.minBasis2ModCase2Series`, `Papers.arxiv_2507_14734.minBasis_case_sum_eq_coeff`). |
| `Papers/arxiv-2507.14734/MinimalBasisParity.lean` | Refined minimal-basis generating identity (`Papers.arxiv_2507_14734.eq_9_10_minBasis2Mod_refined_coeff`), collapse at $\zeta = -1$ (`Papers.arxiv_2507_14734.eq_9_14_minBasis_parity_collapse`), **Theorem 13** (`Papers.arxiv_2507_14734.theorem_13_repaired`, `Papers.arxiv_2507_14734.theorem_13_pos`), and Andrews' bivariate series (`Papers.arxiv_2507_14734.andrewsSeriesGDurfee`, `Papers.arxiv_2507_14734.eq_9_17_andrews_at_zero`, `Papers.arxiv_2507_14734.eq_9_17_andrews_at_one`). |

---

## Theorem & Equation Map (TeX ↔ Lean)

| Source Item | Mathematical Content | Public Lean Declaration(s) |
| :--- | :--- | :--- |
| Sections 1–2 (Rank Fibers & Characterization) | Gupta's fiber count, unique basis diagram per rank vector ${\bf r} \in \mathbb{Z}^k$, disjointness characterization, and signature as distinct bottom rows | `Papers.arxiv_2507_14734.gupta_rankVector_fiber_card`, `Papers.arxiv_2507_14734.existsUnique_basisDiagram_of_rankVector`, `Papers.arxiv_2507_14734.basisDiagramEquivRankVector`, `Papers.arxiv_2507_14734.isBasisDiagram_iff_basisChar`, `Papers.arxiv_2507_14734.signature_eq_bottomDistinctCount` |
| Eqs. `(2.1)`–`(2.6)` | Durfee, basis, Hirschhorn, primary, and Rogers–Ramanujan $q$-series | `Papers.arxiv_2507_14734.eq_2_1_durfee_series`, `Papers.arxiv_2507_14734.eq_2_2_durfee_from_basis`, `Papers.arxiv_2507_14734.eq_2_3_basis_series`, `Papers.arxiv_2507_14734.eq_2_5_rr_series`, `Papers.arxiv_2507_14734.eq_2_5_primary_series`, `Papers.arxiv_2507_14734.eq_2_6_hirschhorn_factor` |
| **Theorems 1 & 2** (`thm:1`, `thm:2`) | Weighted Rogers–Ramanujan and primary-partition enumerations $b(n, k) = \sum_{\pi \in R(n),\, \nu(\pi)=k} 2^{\nu_s(\pi)} = \sum_{\pi \in P(n),\, \nu(\pi)=k} 2^{\nu_s(\pi)}$ | `Papers.arxiv_2507_14734.theorem_1`, `Papers.arxiv_2507_14734.theorem_2`, `Papers.arxiv_2507_14734.slidingEquivBasis` |
| Eqs. `(5.2)`–`(5.3)` | Signature-refined generating series $q^{k^2}(-zq; q)_k / (q; q)_k$ and theta-series collapse at $z = -1$ | `Papers.arxiv_2507_14734.eq_5_2_basis_sig_series`, `Papers.arxiv_2507_14734.eq_5_3_theta_series` |
| **Theorem 3** & Section 6 (`thm:3`) | Signature parity $b_e(n) - b_o(n) = 1$ on squares and $0$ otherwise via the Franklin involution, plus conjugation parity of $b(n)$ | `Papers.arxiv_2507_14734.theorem_3`, `Papers.arxiv_2507_14734.theorem_3_int`, `Papers.arxiv_2507_14734.franklinBasisEquiv`, `Papers.arxiv_2507_14734.odd_basisTotalCount_iff_isSquare` |
| **Theorem 4** (`thm:4`) | Signature-weighted polynomial identities $\sum_{j=0}^k b(n, k, j) z^j = \sum (1+z)^{\nu_s(\pi)}$ over $R(n)$ (`theorem_4_i`) and primary partitions $P(n)$ (`theorem_4_ii`) | `Papers.arxiv_2507_14734.theorem_4_i`, `Papers.arxiv_2507_14734.theorem_4_ii` |
| **Theorem 5** (`thm:5`) | Binomial-weighted Rogers–Ramanujan identity $b(n, k, j) = \sum_{\pi \in R(n),\, \nu(\pi)=k} \binom{\nu_s(\pi)}{j}$ for fixed $n, k, j$ | `Papers.arxiv_2507_14734.theorem_5` |
| Eqs. `(7.1)`–`(7.3)` | $q$-Binomial expansion and fixed-signature series $q^{(3j^2+j)/2}(q; q)_j^{-1} \sum_{i \ge 0} q^{i^2+2ij}(q; q)_i^{-1}$ | `Papers.arxiv_2507_14734.eq_7_1_total_sig_coeff`, `Papers.arxiv_2507_14734.eq_7_2_qbinom_expansion`, `Papers.arxiv_2507_14734.eq_7_3_fixed_sig_series` |
| **Theorem 6** (`thm:6`) | Bijective enumeration of $B(n; j)$ by vector partitions $(\pi_3, \pi_2)$ | `Papers.arxiv_2507_14734.theorem_6`, `Papers.arxiv_2507_14734.theorem_6_antidiagonal` |
| Eqs. `(8.2)`–`(8.3)` | Repaired generating series for complete basis partitions $b_c(n)$ and $b_c(n; j)$ with denominator $(q; q)_k$ | `Papers.arxiv_2507_14734.repaired_eq_8_2_fixed_durfee`, `Papers.arxiv_2507_14734.repaired_eq_8_3_fixed_durfee`, `Papers.arxiv_2507_14734.repaired_eq_8_2_coeff`, `Papers.arxiv_2507_14734.repaired_eq_8_3_coeff` |
| **Theorem 7** (`thm:7`) | Complete-basis signature parity equidistribution for $n \ge 2$ (`B_{c,e}(n) = B_{c,o}(n)`, hence `2 ∣ b_c(n)`) | `Papers.arxiv_2507_14734.theorem_7`, `Papers.arxiv_2507_14734.theorem_7_even` |
| **Theorem 8** & Eq. `(8.4)` (`thm:8`) | $D_3$-weighted formula for $b_c(n)$ and divisibility $4 \mid b_c(n)$ for $n \ge 5$ | `Papers.arxiv_2507_14734.theorem_8_repaired`, `Papers.arxiv_2507_14734.remark_8_4_dvd_four` |
| **Theorem 9** (`thm:9`) | Unique minimal basis 2-modular Ferrers graph (partition in $P_{o,d}$) for every ${\bf r} \in \mathbb{Z}^k$ | `Papers.arxiv_2507_14734.theorem_9`, `Papers.arxiv_2507_14734.minBasisOfRankVector` |
| **Theorem 10** (`thm:10`) | Structural characterization of minimal basis partitions in $P_{o,d}$ (length-disjointness + corner `1` when $r_k = 0$) | `Papers.arxiv_2507_14734.theorem_10`, `Papers.arxiv_2507_14734.TwoModGraph.minBasis2ModChar`, `Papers.arxiv_2507_14734.remark_1_not_converse` |
| Section 9 (Rank Fibers) | Exact bijection between basis partitions in $P_{o,d}$ of rank ${\bf r}$ and subsets of $\mathrm{ones}(G(\mu))$ (cardinality $2^{|\mathrm{ones}(G(\mu))|}$) | `Papers.arxiv_2507_14734.rankFiberEquiv`, `Papers.arxiv_2507_14734.card_rankFiber` |
| **Theorem 11** (`thm:11`) | Special-partition identities $b_{o,d}(n) = \sum_{\tilde\pi \in \Psi(n)} 2^{\ell^*(\tilde\pi)}$ and signature polynomial $\sum_j b_{o,d}(n; j) z^j = \sum_{\tilde\pi \in \Psi(n)} (1 + z)^{\ell^*(\tilde\pi)}$ | `Papers.arxiv_2507_14734.theorem_11_repaired_count`, `Papers.arxiv_2507_14734.theorem_11_repaired_poly`, `Papers.arxiv_2507_14734.primary2ModEquivSpecial` |
| Eqs. `(9.5)`–`(9.8)`, `(9.11)`–`(9.13)` & **Theorem 12** (`thm:12`) | Two-case $(b, z)$-refined $q$-series for $P_{o,d}$, collapse at $z = -1$, and parity theorem for $B_e(n, b) - B_o(n, b)$ | `Papers.arxiv_2507_14734.eq_9_5_case2_series`, `Papers.arxiv_2507_14734.eq_9_6_case1_series`, `Papers.arxiv_2507_14734.eq_9_7_basis2Mod_coeff`, `Papers.arxiv_2507_14734.eq_9_8_basis2Mod_refined_coeff`, `Papers.arxiv_2507_14734.eq_9_11_parity_collapse`, `Papers.arxiv_2507_14734.theorem_12` |
| Eqs. `(9.9)`–`(9.10)`, `(9.14)`–`(9.16)` & **Theorem 13** (`thm:13`) | Two-case $\ell$-signature $q$-series for minimal basis partitions in $P_{o,d}$ and parity theorem $M_e(n) - M_o(n) = 1$ iff $n = 0$ or $n = 2k^2 - 1$ ($k \ge 1$) | `Papers.arxiv_2507_14734.eq_9_9_minBasis2Mod_coeff`, `Papers.arxiv_2507_14734.eq_9_10_minBasis2Mod_refined_coeff`, `Papers.arxiv_2507_14734.eq_9_14_minBasis_parity_collapse`, `Papers.arxiv_2507_14734.theorem_13_repaired`, `Papers.arxiv_2507_14734.theorem_13_pos` |
| Eq. `(9.17)` | Andrews' bivariate Durfee summands $a^k q^{k^2}(-zq; q)_k / (q; q)_k$ and specializations at $(1, 0)$ and $(1, z)$ | `Papers.arxiv_2507_14734.andrewsSeriesGDurfee`, `Papers.arxiv_2507_14734.eq_9_17_andrews_at_zero`, `Papers.arxiv_2507_14734.eq_9_17_andrews_at_one` |

---

## Formalization Notes

During the Lean 4 formalization of `basis-ptns-milne-vol-LaTeXVersion-new.tex` (`arXiv:2507.14734v2`), four minor typographical or boundary discrepancies in the `v2` preprint were identified, formally verified via concrete counterexamples under the paper's standing definitions, and formalized in their exact repaired forms (with all dependent results proved). Two additional discrepancies that appeared in `arXiv:2507.14734v1` (Theorems 8 and 11) were already corrected by the author in `arXiv:2507.14734v2`; their `v1` counterexamples are retained alongside the `v2`-faithful theorems for completeness:

### 1. Missing $q$-Pochhammer Denominator $(q; q)_k$ in Equations `(8.2)` and `(8.3)`

- **Source location**: `basis-ptns-milne-vol-LaTeXVersion-new.tex`, Section 8, Equations `(8.2)` (`eq:8.2`) and `(8.3)` (`eq:8.3`), `arXiv:2507.14734v2`.
- **Printed formula**: Equation `(8.2)` writes
  $$1 + \sum_{k=1}^{\infty} \frac{2^{k-1} q^{(3k^2 - k)/2} (1 + q^k)}{1 - q^k} = \sum_{n=0}^{\infty} b_c(n) q^n,$$
  and Equation `(8.3)` writes $(1 - q^k)$ in the denominator of the signature-refined series $\sum_{n, j} b_c(n; j) z^j q^n$.
- **Discrepancy**: In a primary distinct partition of Durfee size $k \ge 1$, the columns to the right of the Durfee square contain every length $1, 2, \dots, k - 1$ with multiplicity at least $1$ (contributing $q^{1 + 2 + \dots + (k - 1)} / (q; q)_{k-1}$) together with an optional multiplicity of columns of length $k$ (contributing $(1 + z q^k / (1 - q^k)) = (1 + (z - 1) q^k) / (1 - q^k)$ before sliding, or $(1 + z q^k) / (1 - q^k)$ when weighted by $(1 + z)^{k-1}$). Multiplying the two factors gives the full $q$-Pochhammer denominator $(q; q)_k = \prod_{j=1}^k (1 - q^j)$, not the single factor $(1 - q^k)$. At $n = 6$, there are $b_c(6) = 4$ complete basis partitions ($(6)$, $(4, 2)$, $(2, 2, 1, 1)$, $(1, 1, 1, 1, 1, 1)$), whereas the literal $(1 - q^k)$ formula gives coefficient $2$.
- **Lean declarations**:
  - Counterexamples: `Papers.arxiv_2507_14734.erratum_eq_8_2_counterexample`, `Papers.arxiv_2507_14734.erratum_eq_8_3_counterexample` (in `Papers/arxiv-2507.14734/CompleteSeries.lean`).
  - Repaired identities: `Papers.arxiv_2507_14734.repaired_eq_8_2_fixed_durfee`, `Papers.arxiv_2507_14734.repaired_eq_8_3_fixed_durfee`, `Papers.arxiv_2507_14734.repaired_eq_8_2_coeff`, `Papers.arxiv_2507_14734.repaired_eq_8_3_coeff`.

### 2. Historical `v1` Note: Left-Hand Side $b(n)$ vs. $b_c(n)$ in Theorem 8 (Corrected in `v2`)

- **Source location**: `basis-ptns-milne-vol-LaTeXVersion-new.tex`, Section 8, Theorem 8 (`thm:8`), `arXiv:2507.14734v2`.
- **Version status**: `arXiv:2507.14734v1` printed $b(n)$ on the left-hand side of Theorem 8, whereas `arXiv:2507.14734v2` already corrected the left-hand side to $b_c(n)$. Accordingly, `Papers.arxiv_2507_14734.theorem_8_repaired` directly matches the `v2` statement.
- **Historical `v1` check**: At $n = 4$, the total number of basis partitions is $b(4) = 3$ (namely $(4)$, $(2, 2)$, and $(1, 1, 1, 1)$), whereas $(2, 2)$ has Durfee size $k = 2$ with empty non-Durfee arms and legs and therefore omits length $1 < k$. Thus there are $b_c(4) = 2$ complete basis partitions of $4$ (namely $(4)$ and $(1, 1, 1, 1)$), matching $\sum_{\pi \in D_3(4)} \omega(\pi) = \omega((4)) = 2$.
- **Lean declarations**:
  - `v1` counterexample: `Papers.arxiv_2507_14734.erratum_thm_8_counterexample` (in `Papers/arxiv-2507.14734/CompleteSeries.lean`).
  - `v2`-faithful theorem: `Papers.arxiv_2507_14734.theorem_8_repaired` (and dependent `Papers.arxiv_2507_14734.remark_8_4_dvd_four`).

### 3. Backward-Propagated Sign Test in Section 9 Step 3 (Construction of Minimal Basis Partitions)

- **Source location**: `basis-ptns-milne-vol-LaTeXVersion-new.tex`, Section 9, Step 3 prose and Figure 4 (`newfig4.eps`), `arXiv:2507.14734v2`.
- **Printed prose**: After computing the adjusted rank difference $\delta_{k-1} = r_{k-1} - r^*_k$ (where $r^*_j = r_j + o_j$ denotes the shifted rank transmitted from hook $j$ to hooks $1, \dots, j - 1$, with $o_j \in \{-1, 0, +1\}$ the odd-corner indicator of hook $j$), Step 3 states that the remaining successive ranks equal "$r_{k-1}$ if it is even, or $r_{k-1} + 1$ if $r_{k-1} > 0$ and odd, or $r_{k-1} - 1$ if $r_{k-1} < 0$ and odd".
- **Discrepancy**: Because hook $k$'s inner corner contributes $o_k$ to hook $k - 1$'s rank equation $r_{k-1} - r^*_k = \delta_{k-1} = 2(e_{R, k-1} - e_{B, k-1}) + o_{k-1}$, minimizing the weight of hook $k - 1$ requires choosing $o_{k-1} \in \{-1, +1\}$ according to the sign of the *adjusted* odd integer $\delta_{k-1} = r_{k-1} - r^*_k$ (setting $o_{k-1} = +1$ when $\delta_{k-1} > 0$ and $o_{k-1} = -1$ when $\delta_{k-1} < 0$), not the unadjusted sign of $r_{k-1}$. Indeed, the paper's own worked example in Figure 4 (`newfig4.eps`) for ${\bf r} = (1, -4, 1, 2, -5)$ has $r_5 = -5$ ($o_5 = -1$, $r^*_5 = -6$ in Figure 2), $r_4 = 2$ ($o_4 = 0$, $r^*_4 = 2$ in Figure 3), and $r_3 = 1 > 0$, giving $\delta_3 = r_3 - r^*_4 = 1 - 2 = -1 < 0$; Figure 4 accordingly sets $o_3 = -1$ (placing the odd $1$ in the bottom leg of hook $3$, so $r^*_3 = r_3 - 1 = 0$), following the sign of $\delta_3$.
- **Lean declarations**:
  - Exact backward-DP sign recurrence and minimal-basis constructor: `Papers.arxiv_2507_14734.optOddSign`, `Papers.arxiv_2507_14734.minBasisOfRankVector` (in `Papers/arxiv-2507.14734/MinimalBasis.lean`).
  - Unique existence and characterization theorems: `Papers.arxiv_2507_14734.theorem_9`, `Papers.arxiv_2507_14734.theorem_10`.

### 4. Rank-Vector Fiber Parameterization vs. Literal Geometric Allowable Hooks in Section 9

- **Source location**: `basis-ptns-milne-vol-LaTeXVersion-new.tex`, Section 9 prose following Remark 1, `arXiv:2507.14734v2`.
- **Printed prose**: After proving Theorems 9 and 10, the prose calls a principal hook containing a $1$ an "allowable hook" if replacing that $1$ by $2$ and placing a new $1$ at the opposite end of the hook has a $2$ immediately to the left of (or above) the position where the new $1$ is introduced (including a corner $1$ inside the $k \times k$ Durfee square), asserting that a minimal basis partition $\mu$ with $\alpha$ allowable hooks spawns $2^\alpha$ basis partitions in $P_{o,d}$ sharing the same rank vector.
- **Discrepancy**: Flipping the odd-corner sign $o_j \mapsto -o_j$ at any level $j$ shifts $\delta_j$ and $\delta_{j-1}$ by multiples of $2$, which in a basis 2-modular graph is always absorbed by adjusting the *even* multiplicities $|e_{R, j} - e_{B, j}|$ and $|e_{R, j-1} - e_{B, j-1}|$ by $1$ (preserving the rank vector ${\bf r}$ while changing the total size), regardless of whether an adjacent $2$ is present at the opposite end of hook $j$ in $G(\mu)$. For ${\bf r} = (2, 1)$, the minimal basis partition is $\mu = (6, 5) \in P_{o,d}$ of size $11$, whose single `1` lies at the right end `(1, 2)` (0-indexed; `(2, 3)` 1-indexed) of hook $2$, while the opposite end `(2, 1)` (3rd row, 2nd column) has no node `(2, 0)` immediately to its left (`colLen 0 = 2`), so `allowableHookCount G(μ) = 0` (giving $2^0 = 1$); yet $(8, 6, 3) \in P_{o,d}$ of size $17$ is a second basis partition with rank vector $(2, 1)$, and the true rank-vector fiber has exact cardinality $2^{|\mathrm{ones}(G(\mu))|} = 2^1 = 2$.
- **Lean declarations**:
  - Literal geometric count and counterexample at ${\bf r} = (2, 1)$: `Papers.arxiv_2507_14734.allowableHookCount`, `Papers.arxiv_2507_14734.erratum_allowable_hooks_counterexample` (in `Papers/arxiv-2507.14734/RankFibers.lean`).
  - Exact rank-fiber bijection and cardinality $2^{|\mathrm{ones}(G(\mu))|}$: `Papers.arxiv_2507_14734.rankChoiceSet`, `Papers.arxiv_2507_14734.rankFiberEquiv`, `Papers.arxiv_2507_14734.card_rankFiber`.

### 5. Historical `v1` Note: Special-Partition Block Weight in Theorem 11 (Revised in `v2`)

- **Source location**: `basis-ptns-milne-vol-LaTeXVersion-new.tex`, Section 9, Theorem 11 (`thm:11`), `arXiv:2507.14734v2`.
- **Version status**: `arXiv:2507.14734v1` defined $\ell$ as the raw count of gaps $b_i - b_{i+1} > 4$ (`specialGapCount`), which failed at $n = 5$ and $n = 7$. In `arXiv:2507.14734v2`, Theorem 11 was revised to define $\ell$ as the sum of the number of gaps $b_i - b_{i+1} > m(b_{i+1}) := 4 + [b_{i+1}]_2$ and the number of gaps $b_i - b_{i+1} > m(b_{i+1}) + 2$ when $b_i$ is odd (with $b_{k+1} = -2$). This revised `v2` weight matches `specialTrueBlockCount` $\ell^*(\tilde\pi)$ (the number of distinct right-arm column sizes of $G(\pi)$) on every special partition $\tilde\pi$, so `Papers.arxiv_2507_14734.theorem_11_repaired_count` and `Papers.arxiv_2507_14734.theorem_11_repaired_poly` faithfully formalize the `v2` statement.
- **Lean declarations**:
  - `v1` raw-gap counterexamples at $n = 5$ and $n = 7$: `Papers.arxiv_2507_14734.erratum_thm_11_five_counterexample`, `Papers.arxiv_2507_14734.erratum_thm_11_seven_gap_counterexample` (in `Papers/arxiv-2507.14734/SpecialPartitions.lean`).
  - Intrinsic block-count equivalence and `v2`-faithful Theorem 11 (both count and signature polynomial): `Papers.arxiv_2507_14734.specialTrueBlockCount`, `Papers.arxiv_2507_14734.rightArmColSizes_card_eq_specialTrueBlockCount`, `Papers.arxiv_2507_14734.theorem_11_repaired_count`, `Papers.arxiv_2507_14734.theorem_11_repaired_poly`.

### 6. Constant Term $n = 0$ in Theorem 13

- **Source location**: `basis-ptns-milne-vol-LaTeXVersion-new.tex`, Section 9, Theorem 13 (`thm:13`; compare Equation `(9.14)`), `arXiv:2507.14734v2`.
- **Printed statement**: Equation `(9.14)` correctly evaluates the $\zeta = -1$ specialization of the minimal-basis generating series to $1 + \sum_{k=1}^{\infty} q^{2k^2 - 1}$, whose constant term is $1$ (from the empty partition of $0$, which has $\ell$-signature $0$, an even integer). Theorem 13 summarizes the coefficient of $q^n$ as "$1$ if $n = 2k^2 - 1$, and $0$ otherwise" without stating $n \ge 1$.
- **Discrepancy**: For $n = 0$, $M_e(0) - M_o(0) = 1 - 0 = 1$, while $2k^2 - 1 = 0$ has no integer solution $k$.
- **Lean declarations**:
  - Boundary verification at $n = 0$: `Papers.arxiv_2507_14734.erratum_thm_13_zero` (in `Papers/arxiv-2507.14734/MinimalBasisParity.lean`).
  - Complete theorems for all $n \in \mathbb{N}$ and for $n \ge 1$: `Papers.arxiv_2507_14734.theorem_13_repaired`, `Papers.arxiv_2507_14734.theorem_13_pos`.
