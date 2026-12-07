# On Irredundant Orthogonal Arrays (`arXiv:2506.03688v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies identified during the formalization of Maryam Bajalan and Peter Boyvalenkov, *On irredundant orthogonal arrays* (`arXiv:2506.03688v1`). Each entry cites the exact location in the compiled source (`Irredundant_Orthogonal_Arrays.tex` in `arXiv:2506.03688v1`), provides a Lean counterexample on canonical mathematical objects satisfying the paper's standing hypotheses, and identifies the repaired Lean theorem.

---

### 1. Section 3.4, Theorem 6(1) (`Irredundant_Orthogonal_Arrays.tex:297`, `arXiv:2506.03688v1`)

- **Compiled statement**: When $m(q - 1) = 2r + 1$, Theorem 6(1) states that $R_q(r, m) = R_q(r, m)^\perp$ is an $\mathrm{IrOA}(q^{q^{m-1}}, q^m, q, d - 1)$ with $d = (q - b) q^{m - a - 1}$.
- **Note**: Because $R_q(r, m)$ is Euclidean self-dual of length $n = q^m$ over $\mathbb{F}_q$, its $\mathbb{F}_q$-dimension is $n / 2 = q^m / 2$, so its cardinality is $q^{q^m / 2}$. The exponent $q^{m-1}$ coincides with $q^m / 2$ in the binary case $q = 2$ (Theorem 5(1)), but differs whenever $q > 2$ (note that $m(q - 1) = 2r + 1$ forces $q$ to be even and $m$ to be odd, so $q \ge 4$ for every non-binary solution). For $q = 4$, $m = 1$, and $r = 1$ ($a = 0$, $b = 1$), we have $1 \cdot (4 - 1) = 3 = 2 \cdot 1 + 1$, and $R_4(1, 1) \subset \mathbb{F}_4^4$ has dimension $2$ and cardinality $16 = 4^2 = 4^{4^1 / 2}$, whereas $4^{4^{1 - 1}} = 4^1 = 4$.
- **Lean counterexample**: `Papers.arxiv_2506_03688.not_natCard_reedMullerCode_eq_pow_pow_counterexample` in [`GeneralizedReedMullerIrOA.lean`](Papers/arxiv_2506_03688/GeneralizedReedMullerIrOA.lean).
- **Formalized statement**: `Papers.arxiv_2506_03688.reedMullerCode_isIrredundantOA_of_eq_two_mul_add_one` in [`GeneralizedReedMullerIrOA.lean`](Papers/arxiv_2506_03688/GeneralizedReedMullerIrOA.lean), which establishes the parameters $\mathrm{IrOA}(q^{q^m / 2}, q^m, q, d - 1)$.

---

### 2. Section 3.6, Corollary 2 (`Irredundant_Orthogonal_Arrays.tex:391-400`, `arXiv:2506.03688v1`)

- **Compiled statement**: For fixed evaluation points $a = (\alpha_1, \dots, \alpha_n)$ and nonzero multipliers $v = (v_1, \dots, v_n)$ over $\mathbb{F}_q$ with even $n \le q$ and $k = n / 2$, Corollary 2 states that $\mathrm{GRS}_k(a, v)$ is MDS self-dual (and hence an $\mathrm{IrOA}(q^{n/2}, n, q, n/2)$) whenever (1) $q$ is even or (2) $q \equiv 1 \pmod 4$ and $q \ge 4^n n^2$.
- **Note**: The Euclidean dual of $\mathrm{GRS}_{n/2}(a, v)$ is $\mathrm{GRS}_{n/2}(a, u)$ where $u_i^{-1} = v_i \prod_{j \ne i}(\alpha_i - \alpha_j)$, so $\mathrm{GRS}_{n/2}(a, v)$ is self-dual if and only if $v_i^2 \prod_{j \ne i}(\alpha_i - \alpha_j)$ takes a common nonzero value for all $i$. Jin and Xing (2016, Theorem 3.2) prove the *existence* of evaluation points $a$ and nonzero multipliers $v$ with this property under conditions (1) and (2), rather than self-duality for arbitrary $(a, v)$. For example, over $\mathbb{F}_4 = \{0, 1, \omega, \omega^2\}$ ($\omega^2 + \omega + 1 = 0$) with $n = 2$, $k = 1$, $a = (0, 1)$, and $v = (1, \omega)$, the generator codeword $(1, \omega)$ has self-inner-product $1^2 + \omega^2 = \omega \ne 0$, so $\mathrm{GRS}_1(a, v)$ is not self-dual.
- **Lean counterexample**: `Papers.arxiv_2506_03688.not_isSelfDual_grsCode_gf4_counterexample` in [`MDSReedSolomonIrOA.lean`](Papers/arxiv_2506_03688/MDSReedSolomonIrOA.lean).
- **Amended theorems**: `Papers.arxiv_2506_03688.grsCode_isIrredundantOA_of_isSquare_grsNodalUnit` (exact construction from evaluation points whose nodal units are squares), `Papers.arxiv_2506_03688.exists_grsCode_isIrredundantOA_of_even_card` (existential formulation for even $q$), and `Papers.arxiv_2506_03688.exists_grsCode_isIrredundantOA_of_mod_four_eq_one` (existential formulation for $q \equiv 1 \pmod 4$, $q \ge 4^n n^2$) in [`MDSReedSolomonIrOA.lean`](Papers/arxiv_2506_03688/MDSReedSolomonIrOA.lean).

---

### 3. Section 4.2, Equation (4) and Theorem 11 (`Irredundant_Orthogonal_Arrays.tex:457-473`, `arXiv:2506.03688v1`)

- **Compiled statement**: Equation (4) states $|C| \cdot V_q(t, \rho) \ge q^n$ for a code $C \subset H_q^n$ of covering radius $\rho$, and Theorem 11 deduces $\lambda V_q(t, \rho) \ge q^{n-t}$ for any $\mathrm{OA}(M, n, q, t)$ and $V_q(t, \rho) \ge q^t$ for any $\mathrm{IrOA}(M, n, q, t)$.
- **Note**: In the ambient Hamming space $H_q^n$ of word length $n$, a Hamming ball of radius $\rho$ has volume $V_q(n, \rho) = \sum_{i=0}^\rho \binom{n}{i}(q - 1)^i$, whereas $V_q(t, \rho) = \sum_{i=0}^\rho \binom{t}{i}(q - 1)^i$ counts vectors of length $t$. When $\rho < t \le n$, $V_q(t, \rho) < V_q(n, \rho)$ and the inequalities with $V_q(t, \rho)$ fail. For instance, the binary first-order Reed–Muller code $R_2(1, 3) \subset \mathbb{F}_2^8$ is an $\mathrm{IrOA}(16, 8, 2, 3)$ of strength $t = 3$ and covering radius $\rho = 2$: $V_2(8, 2) = 37$ gives $16 \cdot 37 = 592 \ge 256 = 2^8$, whereas $V_2(3, 2) = 7$ gives $16 \cdot 7 = 112 < 256$ and $7 < 8 = 2^3$.
- **Lean counterexample**: `Papers.arxiv_2506_03688.not_le_hammingBallVolume_card_strength_counterexample` in [`MetricBounds.lean`](Papers/arxiv_2506_03688/MetricBounds.lean).
- **Amended theorems**: `Papers.arxiv_2506_03688.IsOA.pow_sub_le_lam_mul_hammingBallVolume_coveringRadius` ($\lambda V_q(n, \rho) \ge q^{n-t}$) and `Papers.arxiv_2506_03688.IsIrredundantOA.pow_le_hammingBallVolume_coveringRadius` ($V_q(n, \rho) \ge q^t$) in [`MetricBounds.lean`](Papers/arxiv_2506_03688/MetricBounds.lean).

---

### 4. Section 4.2, Theorem 12 (`Irredundant_Orthogonal_Arrays.tex:477-491`, `arXiv:2506.03688v1`)

- **Compiled statement**: Theorem 12 states that the covering radius of any $\mathrm{IrOA}(q^{n-t}, n, q, t)$ is $\rho = t$.
- **Note**: Every $\mathrm{IrOA}(q^{n-t}, n, q, t)$ satisfies $\rho \le t$ (and by Theorem 2 has $n = 2t$, $\lambda = 1$, and $d = t + 1$). However, the proof's deduction of $\rho \ge t$ relies on the $V_q(t, \rho) \ge q^t$ bound from Theorem 11. With the ambient volume $V_q(n, \rho) \ge q^t$, strict inequality $\rho < t$ is excluded only when $V_q(n, t - 1) < q^t$, and perfect $e$-error-correcting codes of length $n = 2e + 2$ have $\rho = e = t - 1 < t$. Specifically, the ternary tetracode $[4, 2, 3]_3$ (`TauCeti.tetracode`) is an $\mathrm{IrOA}(9, 4, 3, 2)$ of maximal strength $t = 2$ with $M = 9 = 3^{4 - 2}$ and covering radius $\rho = 1 < 2 = t$ (matching $V_3(4, 1) = 1 + 4 \cdot 2 = 9 = 3^2$). Non-vacuity of the standing hypotheses and of the sharp equality regime is witnessed by `Papers.arxiv_2506_03688.exists_nondegenerate_irredundantOA_coveringRadius_eq_strength`. No downstream results in the paper depend on Theorem 12.
- **Lean counterexample**: `Papers.arxiv_2506_03688.not_forall_coveringRadius_eq_strength_of_natCard_eq` (witnessed on `TauCeti.tetracode` by `Papers.arxiv_2506_03688.exists_maximalStrength_irredundantOA_coveringRadius_lt_strength`) in [`MetricBounds.lean`](Papers/arxiv_2506_03688/MetricBounds.lean).
- **Amended theorems**: `Papers.arxiv_2506_03688.IsIrredundantOA.coveringRadius_le_strength_of_natCard_eq` ($\rho \le t$ for every $\mathrm{IrOA}(q^{n-t}, n, q, t)$) and `Papers.arxiv_2506_03688.IsIrredundantOA.coveringRadius_eq_strength_of_natCard_eq_of_ballVolume_lt` ($\rho = t$ whenever $V_q(n, t - 1) < q^t$) in [`MetricBounds.lean`](Papers/arxiv_2506_03688/MetricBounds.lean).

## Source & Attribution

- **Title**: *On irredundant orthogonal arrays*
- **Author(s)**: Maryam Bajalan, Peter Boyvalenkov
- **Copyright**: Copyright © 2025 Maryam Bajalan, Peter Boyvalenkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03688 (`arXiv:2506.03688v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Maryam Bajalan and Peter Boyvalenkov, *On irredundant orthogonal arrays* (`arXiv:2506.03688v1`), in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no megatheorem axioms. Every sound definition, lemma, proposition, theorem, and corollary in the compiled source is formalized and proved without `sorry`.

Four statements in `arXiv:2506.03688v1` require counterexamples and amended formulations (detailed in `## Formalization Notes` below):

1. **Section 4.2, Theorem 12 (`Irredundant_Orthogonal_Arrays.tex:477-491`, `arXiv:2506.03688v1`)**: The compiled claim that every $\mathrm{IrOA}(q^{n-t}, n, q, t)$ has covering radius $\rho = t$ (also announced in Section 1) is refuted under all standing hypotheses by `Papers.arxiv_2506_03688.not_forall_coveringRadius_eq_strength_of_natCard_eq` via the ternary tetracode `TauCeti.tetracode` (`Papers.arxiv_2506_03688.exists_maximalStrength_irredundantOA_coveringRadius_lt_strength`), which is a maximal-strength $\mathrm{IrOA}(9, 4, 3, 2)$ with $M = 9 = 3^{4 - 2}$ and $\rho = 1 < 2$. We prove the sharp upper bound $\rho \le t$ (`IsIrredundantOA.coveringRadius_le_strength_of_natCard_eq`) and the exact sphere-covering criterion $V_q(n, t - 1) < q^t \implies \rho = t$ (`IsIrredundantOA.coveringRadius_eq_strength_of_natCard_eq_of_ballVolume_lt`). No downstream results in the paper depend on Theorem 12.
2. **Section 4.2, Equation (4) & Theorem 11 (`Irredundant_Orthogonal_Arrays.tex:457-473`, `arXiv:2506.03688v1`)**: Refuted when $V_q(t, \rho)$ uses strength $t$ instead of ambient length $n$, and proved with the repaired ambient Hamming ball volume $V_q(n, \rho)$.
3. **Section 3.4, Theorem 6(1) (`Irredundant_Orthogonal_Arrays.tex:297`, `arXiv:2506.03688v1`)**: Refuted for the cardinality exponent $q^{q^{m-1}}$ when $q > 2$, and proved with the exact self-dual cardinality $q^{q^m / 2}$.
4. **Section 3.6, Corollary 2 (`Irredundant_Orthogonal_Arrays.tex:391-400`, `arXiv:2506.03688v1`)**: Refuted for arbitrary multipliers $(a, v)$ on `GaloisField 2 2`, and proved unconditionally in the existential form (both for even $q$ via Frobenius surjectivity and for $q \equiv 1 \pmod 4$, $q \ge 4^n n^2$ via Weil's quadratic character-sum bound on hyperelliptic function fields).

## Module Organization

- [`Papers/arxiv_2506_03688.lean`](Papers/arxiv_2506_03688/): Root entry point re-exporting all seven submodules.
- [`Papers/arxiv_2506_03688/Basic.lean`](Papers/arxiv_2506_03688/Basic.lean): Definitions of orthogonal arrays (`IsOA`), maximal strength (`IsMaximalStrengthOA`), and irredundant orthogonal arrays (`IsIrredundantOA`); cardinality bounds; minimum-distance characterizations (Lemmas 1–3); extremal regimes $n = 2t$ and $M = q^{n-t}$ (Theorems 1–2); non-degenerate joint-hypothesis witness (`exists_nondegenerate_maximalStrength_irredundantOA`).
- [`Papers/arxiv_2506_03688/LinearDuality.lean`](Papers/arxiv_2506_03688/LinearDuality.lean): Linear codes as maximal-strength orthogonal arrays; the inequality $d + d^\perp \le n + 2$; Euclidean duality characterization of linear IrOAs (Theorem 3); self-dual linear codes as IrOAs (Theorem 4).
- [`Papers/arxiv_2506_03688/BinaryReedMullerIrOA.lean`](Papers/arxiv_2506_03688/BinaryReedMullerIrOA.lean): Binary Reed–Muller codes $R(r, m)$, dimension, minimum distance, Euclidean duality, and self-duality characterizations (Lemma 4), and IrOA constructions from $R(r, m)$ and $R(r, m)^\perp$ (Theorem 5, including the $r = m$ boundary case).
- [`Papers/arxiv_2506_03688/GeneralizedReedMullerIrOA.lean`](Papers/arxiv_2506_03688/GeneralizedReedMullerIrOA.lean): Generalized Reed–Muller codes $R_q(r, m)$, alternating-sum dimension formula, Euclidean duality, and minimum Hamming distance $(q - b) q^{m - a - 1}$ (Lemma 5), IrOA constructions from $R_q(r, m)$ and $R_q(r, m)^\perp$ (Theorem 6), and the $\mathrm{GF}(4)$ counterexample and repair for Theorem 6(1).
- [`Papers/arxiv_2506_03688/QuadraticCharacterSum.lean`](Papers/arxiv_2506_03688/QuadraticCharacterSum.lean): Weil quadratic character sum bound (`abs_sum_quadraticChar_prod_sub_le`) via hyperelliptic function fields and the Hasse–Weil bound, and existence of pairwise-square evaluation tuples (`exists_injective_pairwise_isSquare_sub`).
- [`Papers/arxiv_2506_03688/MDSReedSolomonIrOA.lean`](Papers/arxiv_2506_03688/MDSReedSolomonIrOA.lean): MDS codes as IrOAs (Theorem 7), MDS self-dual codes as IrOAs (Theorem 8), and generalized Reed–Solomon codes (Corollaries 1–2, counterexample for arbitrary multipliers, square nodal-unit criterion, even-$q$ existence, and $q \equiv 1 \pmod 4$ existence).
- [`Papers/arxiv_2506_03688/MetricBounds.lean`](Papers/arxiv_2506_03688/MetricBounds.lean): Minimum distance upper bounds for $\lambda > 1$ (Theorem 9, Corollary 3, Theorem 10), sphere-covering inequalities (Equation (4) and Theorem 11 counterexample and repair), covering radius at $M = q^{n-t}$ (Theorem 12 formal refutation, ternary tetracode counterexample, and amended bounds), lower bound $\lfloor t/2 \rfloor \le \rho$ (Theorem 13), and non-degenerate joint-hypothesis witnesses.

## Source-to-Lean Statement Mapping

| Source (`arXiv:2506.03688v1`) | Lean Declaration(s) in `Papers.arxiv_2506_03688` | Module |
|:--- |:--- |:--- |
| Section 2, Definition 1 | `IsOA`, `isOA_def`, `isOA_iff`, `IsMaximalStrengthOA` | `Basic.lean` |
| Section 2, Definition 2 | `IsIrredundantOA`, `isIrredundantOA_def`, `isIrredundantOA_iff` | `Basic.lean` |
| Section 2, Lemma 1 | `IsOA.lam_eq_one_iff_hammingMinDist_eq` | `Basic.lean` |
| Section 2, Lemma 2 | `IsOA.isIrredundantOA_of_lam_eq_one` | `Basic.lean` |
| Section 2, Lemma 3 | `IsOA.isIrredundantOA_iff_succ_le_hammingMinDist` | `Basic.lean` |
| Section 2, Theorem 1 | `IsOA.tfae_of_card_eq_two_mul` | `Basic.lean` |
| Section 2, Theorem 2 | `IsMaximalStrengthOA.isIrredundantOA_iff_card_eq_two_mul`, `IsOA.lam_and_hammingMinDist_of_card_eq_two_mul`, `exists_nondegenerate_maximalStrength_irredundantOA` | `Basic.lean` |
| Section 3.1, Theorem 3 | `isMaximalStrengthOA_linearCode_of_euclideanDual_ne_bot`, `isMaximalStrengthOA_euclideanDual_of_ne_bot`, `hammingMinDist_add_hammingMinDist_euclideanDual_le`, `isIrredundantOA_linearCode_iff_hammingMinDist_euclideanDual_le`, `isIrredundantOA_euclideanDual_iff_hammingMinDist_le`, `xor_isIrredundantOA_linearCode_euclideanDual`, `and_isIrredundantOA_linearCode_euclideanDual_iff` | `LinearDuality.lean` |
| Section 3.2, Theorem 4 | `isIrredundantOA_of_isSelfDual` | `LinearDuality.lean` |
| Section 3.3, Lemma 4 | `finrank_reedMullerCode_zmod_two`, `hammingMinDist_reedMullerCode_zmod_two_eq`, `euclideanDual_reedMullerCode_zmod_two_eq` | `BinaryReedMullerIrOA.lean` |
| Section 3.3, Theorem 5 | `reedMullerCode_zmod_two_isIrredundantOA_of_eq_two_mul_add_one`, `euclideanDual_reedMullerCode_zmod_two_isIrredundantOA`, `reedMullerCode_zmod_two_isIrredundantOA` | `BinaryReedMullerIrOA.lean` |
| Section 3.4, Lemma 5 | `finrank_reedMullerCode_eq_alternating_sum`, `euclideanDual_reedMullerCode_eq`, `hammingMinDist_reedMullerCode` | `GeneralizedReedMullerIrOA.lean` |
| Section 3.4, Theorem 6 | `reedMullerCode_isIrredundantOA_of_eq_two_mul_add_one`, `not_natCard_reedMullerCode_eq_pow_pow_counterexample`, `euclideanDual_reedMullerCode_isIrredundantOA`, `reedMullerCode_isIrredundantOA` | `GeneralizedReedMullerIrOA.lean` |
| Section 3.5, Theorem 7 | `isOA_of_isMDS`, `isOA_euclideanDual_of_isMDS`, `isIrredundantOA_iff_of_isMDS`, `isIrredundantOA_euclideanDual_iff_of_isMDS` | `MDSReedSolomonIrOA.lean` |
| Section 3.5, Theorem 8 | `isIrredundantOA_of_isMDS_of_isSelfDual` | `MDSReedSolomonIrOA.lean` |
| Section 3.6, Corollary 1 | `grsCode_isIrredundantOA`, `euclideanDual_grsCode_isIrredundantOA` | `MDSReedSolomonIrOA.lean` |
| Section 3.6, Corollary 2 | `not_isSelfDual_grsCode_gf4_counterexample`, `grsCode_isIrredundantOA_of_isSquare_grsNodalUnit`, `exists_grsCode_isIrredundantOA_of_even_card`, `exists_grsCode_isIrredundantOA_of_mod_four_eq_one` | `MDSReedSolomonIrOA.lean` |
| Section 4.1, Theorem 9 | `IsOA.hammingMinDist_le_card_sub_sub_one` | `MetricBounds.lean` |
| Section 4.1, Corollary 3 | `IsIrredundantOA.hammingMinDist_bounds_of_one_lt_lam`, `IsIrredundantOA.hammingMinDist_bounds_of_one_lt_lam_refined` | `MetricBounds.lean` |
| Section 4.1, Theorem 10 | `IsIrredundantOA.hammingMinDist_le_card_sub_sub_add_one_of_pow_le`, `exists_nondegenerate_irredundantOA_for_distance_bounds` | `MetricBounds.lean` |
| Section 4.2, Eq. (4) & Theorem 11 | `not_le_hammingBallVolume_card_strength_counterexample`, `IsOA.pow_sub_le_lam_mul_hammingBallVolume_coveringRadius`, `IsIrredundantOA.pow_le_hammingBallVolume_coveringRadius` | `MetricBounds.lean` |
| Section 4.2, Theorem 12 (refuted & repaired) | `not_forall_coveringRadius_eq_strength_of_natCard_eq`, `exists_maximalStrength_irredundantOA_coveringRadius_lt_strength`, `IsIrredundantOA.coveringRadius_le_strength_of_natCard_eq`, `IsIrredundantOA.coveringRadius_eq_strength_of_natCard_eq_of_ballVolume_lt`, `exists_nondegenerate_irredundantOA_coveringRadius_eq_strength` | `MetricBounds.lean` |
| Section 4.2, Theorem 13 | `IsIrredundantOA.half_strength_le_coveringRadius` | `MetricBounds.lean` |
