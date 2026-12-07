# A Universal Space of Arithmetic Functions: The Banach--Hilbert Hybrid Space $\mathbf{U}$ (`arXiv:2510.00008v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Es-said En-naoui, *"A Universal Space of Arithmetic Functions: The Banach--Hilbert Hybrid Space U"* (`arXiv:2510.00008v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Six overstated statements in `arXiv:2510.00008v1` do not hold as printed and are formally refuted under standard Lean axioms (with sharp repaired formulations proved where applicable); see **Formalization Notes** below.

## Source & Attribution

- **Title**: *A Universal Space of Arithmetic Functions:The Banach--Hilbert Hybrid Space U*
- **Author(s)**: Es-said En-naoui
- **Copyright**: Copyright © 2025 Es-said En-naoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00008 (`arXiv:2510.00008v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All Lean declarations reside in `namespace Papers.arxiv_2510_00008` and are built directly on Mathlib's canonical carriers (`ArithmeticFunction`, `LSeries`, `DirichletCharacter`, `riemannZeta`, `lp`, `NormedAddCommGroup`, `NormedSpace`, `CompleteSpace`, `ContinuousLinearMap`) under standard Lean axioms. (Note: six overstated claims in `arXiv:2510.00008v1` are formally refuted in `HybridCounterexamples.lean`, `ErrataCounterexamples.lean`, and `LogWeightedSpace.lean`; see **Formalization Notes** below.)

1. **Banach--Hilbert Hybrid Space (`Papers/arxiv-2510.00008/HybridSpace.lean` & `HybridSpaceExamples.lean`, Abstract & Section 2)**:
   - Formalizes the extended hybrid norm `hybridENorm` combining the supremum over $s > 1$ of weighted $\ell^2$ Dirichlet norms with the supremum over $x \ge 1$ of logarithmic averages of $\sum_{1 \le n \le x} f(n)/n$, together with the complex Banach space `HybridSpaceU` (`NormedAddCommGroup`, `NormedSpace ℂ`, `CompleteSpace`).
   - Proves the injective continuous linear embedding `hardyL2ToHybrid` of the Hardy--Hilbert space $\ell^2(\mathbb{N}^+)$ of square-summable Dirichlet series into `HybridSpaceU` (Abstract), membership in `HybridSpaceU` for classical bounded arithmetic functions — constant $1$ (`ArithmeticFunction.zeta`), Möbius $\mu$ (`ArithmeticFunction.moebius`), Liouville $\lambda$ (`ArithmeticFunction.liouville`), and Dirichlet characters $\chi$ (`DirichletCharacter ℂ N`) — as well as the von Mangoldt function $\Lambda$ (`ArithmeticFunction.vonMangoldt`, via the elementary logarithmic average bound $\sum_{n \le x} \Lambda(n)/n \le 2\log x$), and finiteness of the Hilbert norm component on logarithmically bounded functions.

2. **Logarithmically Weighted Supremum Banach Space (`Papers/arxiv-2510.00008/LogWeightedSpace.lean`, Section 3)**:
   - Formalizes `LogWeightedSpaceU 𝕜` (`𝕜 = ℝ` and `𝕜 = ℂ`) with norm $\|f\|_U = \sup_{n \in \mathbb{N}} \|f(n)\| / \log(2 + n)$, proving vector space structure (Proposition 3.1), norm axioms (Proposition 3.2), Banach space completeness (Proposition 3.3), and the exact closure characterization of the finitely supported subspace $U_0$ via $\lim_{n \to \infty} \|f(n)\| / \log(2 + n) = 0$ (Proposition 3.4).

3. **Bounded Linear Operators (`Papers/arxiv-2510.00008/Operators.lean`, Section 4)**:
   - Formalizes boundedness and operator norm upper bounds for pointwise multiplication $M_g$ (Definition 4.1, Proposition 4.2), Dirichlet convolution $f * g$ under the support-restricted logarithmic divisor-sum bound (`dirichletConvOfSupportBound`), finite-support multipliers (`dirichletMulOp`), and $\ell^1$-summable multipliers (`dirichletConvL1Op`) with non-vacuity witnesses (Definition 4.3, Proposition 4.4), shift operators $S_k$ (Definition 4.5, Proposition 4.6), and Cesàro averaging operators $A_N$ (Definition 4.7, Proposition 4.8).

4. **Dirichlet Series & Classical Examples (`Papers/arxiv-2510.00008/DirichletSeries.lean`, Sections 3.5, 5 & 6.2)**:
   - Formalizes absolute convergence of $\mathcal{D}(f; s) = \sum_{n=1}^\infty f(n)/n^s$ on $\operatorname{Re}(s) > 1$ with explicit bound in terms of $\|f\|_U$ (Proposition 5.1), holomorphy on right half-planes under polynomial growth bounds (Proposition 5.2), uniform vertical-line bounds on $\operatorname{Re}(s) = \sigma > 1$ (Proposition 5.3), Dirichlet convolution multiplicativity $\mathcal{D}(f * g; s) = \mathcal{D}(f; s)\mathcal{D}(g; s)$ (Proposition 5.4) and Dirichlet character twists $\mathcal{D}(f * \chi; s) = \mathcal{D}(f; s)L(s, \chi)$ (Section 6.2), and membership plus exact $L$-series formulas for $1$, $\mu$, $\lambda$, $\Lambda$, $\log$, and $\chi$ (Examples 3.5 and 5.5).
   - Section 6 of the paper (Problems 6.1–6.5) consists of open research questions and is not formalized as proved theorems.

5. **Statement Discrepancies & Counterexamples (`Papers/arxiv-2510.00008/HybridCounterexamples.lean` & `ErrataCounterexamples.lean`)**:
   - Formalizes standard-Lean-axioms counterexamples on canonical arithmetic functions for all six mathematical discrepancies in `arXiv:2510.00008v1`.

## Statement Correspondence

| Source (`New_arithmetic_space.tex`, `arXiv:2510.00008v1`) | Lean Declaration(s) (`Papers.arxiv_2510_00008`) |
| :--- | :--- |
| Abstract (`L45-47`): Banach completeness & Hilbert-space embedding | `instCompleteSpaceHybridSpaceU`, `hardyL2ToHybrid`, `norm_hardyL2ToHybrid_le`, `hardyL2ToHybrid_injective` |
| Definition 2.1 (`L90-114`): Hybrid norm & space $\mathbf{U}$ | `hilbertENorm`, `avgENorm`, `hybridENorm`, `HybridSpaceU`, `instNormedAddCommGroupHybridSpaceU`, `instNormedSpaceComplexHybridSpaceU`, `instCompleteSpaceHybridSpaceU` |
| Remark 2.2 (`L120-128`): Classical functions in $\mathbf{U}$ | `mem_hybridSpaceU_of_bounded`, `zetaHybrid`, `moebiusHybrid`, `liouvilleHybrid`, `vonMangoldtHybrid`, `dirichletCharHybrid`; disproofs for $n, \varphi, \tau, \log$ in `HybridCounterexamples.lean` |
| Proposition 3.1 (`L145-147`): Vector space structure of $U$ | `AddCommGroup (LogWeightedSpaceU 𝕜)`, `Module 𝕜 (LogWeightedSpaceU 𝕜)` |
| Proposition 3.2 (`L169-171`): Norm axioms on $U$ | `NormedAddCommGroup (LogWeightedSpaceU 𝕜)`, `NormedSpace 𝕜 (LogWeightedSpaceU 𝕜)`, `norm_def` |
| Proposition 3.3 (`L200-202`): Banach completeness of $U$ | `CompleteSpace (LogWeightedSpaceU 𝕜)`, `isComplete_logWeightedSpaceU`, `isComplete_logWeightedSpaceU_complex` |
| Proposition 3.4 (`L225-229`): Density of finitely supported $U_0$ | `finitelySupportedSubmodule`, `tendsto_truncate`, `exists_finitelySupported_norm_sub_lt`, `mem_closure_finitelySupportedSubmodule_iff`, `not_denseRange_finitelySupported` |
| Example 3.5 (`L245-258`): Classical functions in $U$ | `zetaLogWeightedReal`, `moebiusLogWeightedReal`, `liouvilleLogWeightedReal`, `vonMangoldtLogWeightedReal`, `logLogWeightedReal`; disproofs `not_memLogWeightedSpaceU_totient`, `not_memLogWeightedSpaceU_divisorCount` |
| Definition 4.1 & Proposition 4.2 (`L275-294`): Pointwise multiplication $M_g$ | `pointwiseMul`, `pointwiseMulOp`, `norm_pointwiseMulOp_apply_le`, `norm_pointwiseMulOp_le` |
| Definition 4.3 & Proposition 4.4 (`L310-331`): Dirichlet convolution $f * g$ | `dirichletConvOfSupportBound`, `norm_dirichletConvOfSupportBound_le`, `dirichletMulOp`, `norm_dirichletMulOp_le`, `dirichletConvL1Op`, `norm_dirichletConvL1Op_le`, `exists_nondegenerate_support_divisor_bound`, `exists_nondegenerate_summable_dirichletMultiplier`; disproofs `not_exists_universal_divisor_log_sq_bound`, `not_exists_universal_divisor_log_bound`, `not_memLogWeightedSpaceU_mul_self` |
| Definition 4.5 & Proposition 4.6 (`L354-371`): Shift operators $S_k$ | `shiftArith`, `shiftConst`, `shiftOp`, `norm_shiftOp_apply_le`, `norm_shiftOp_le` |
| Definition 4.7 & Proposition 4.8 (`L385-403`): Cesàro averaging operators $A_N$ | `cesaroArith`, `cesaroConst`, `cesaroOp`, `norm_cesaroOp_apply_le`, `norm_cesaroOp_le` |
| Proposition 5.1 (`L442-453`): Absolute convergence for $\operatorname{Re}(s) > 1$ | `logWeightLSeriesBound`, `lSeriesSummable_of_mem_logWeightedSpaceU`, `abscissaOfAbsConv_le_one_of_mem_logWeightedSpaceU`, `norm_lSeries_le` |
| Proposition 5.2 (`L472-477`): Holomorphy on right half-planes | `lSeries_differentiableOn_halfPlane_add_one`, `lSeries_analyticOnNhd_halfPlane_add_one`, `lSeries_differentiableOn_halfPlane`, `lSeries_analyticOnNhd_halfPlane`; disproofs `disproof_prop_5_2`, `not_exists_holomorphic_extension_lSeries_zeta_re_gt_zero` |
| Proposition 5.3 (`L491-508`): Vertical line bounds for $\sigma > 1$ | `norm_lSeries_vertical_le`, `bddAbove_vertical_lSeries`, `iSup_norm_lSeries_vertical_le` |
| Proposition 5.4 (`L516-524`): Dirichlet convolution algebra identity | `lSeries_mul_eq_mul`, `lSeries_eq_mul_of_coe_eq_mul`, `lSeries_ofMem_mul_eq_mul` |
| Example 5.5 (`L543-551`): Zeta, Möbius, von Mangoldt identities | `lSeries_zetaLogWeighted`, `lSeries_moebiusLogWeighted`, `lSeries_vonMangoldtLogWeighted` |
| Section 6.2 (`L601-607`): Dirichlet character twist identity | `dirichletCharLogWeighted`, `lSeries_mul_dirichletChar_eq`, `lSeries_mul_dirichletChar_eq_LFunction` |

## Formalization Notes

Six overstated statements in `New_arithmetic_space.tex` (`arXiv:2510.00008v1`) do not hold as printed under the paper's definitions; each is formally disproved in `Papers/arxiv-2510.00008/HybridCounterexamples.lean`, `Papers/arxiv-2510.00008/ErrataCounterexamples.lean`, and `Papers/arxiv-2510.00008/LogWeightedSpace.lean` under standard Lean axioms, with sharp repaired formulations proved where applicable:

1. **Remark 2.2 (`New_arithmetic_space.tex:120-128`, `arXiv:2510.00008v1`)**: Remark 2.2 states that $\mu, \Lambda, \lambda, \varphi, \tau, n^\alpha, (\log n)^k$, and Dirichlet characters $\chi$ belong to the hybrid space $\mathbf{U}$ of Definition 2.1 (`New_arithmetic_space.tex:94-114`). While bounded arithmetic functions ($1$, $\mu$, $\lambda$, $\chi$) and the von Mangoldt function $\Lambda$ have finite hybrid norm (`HybridSpaceExamples.lean`), the functions $n$ ($\alpha = 1 > 0$), $\varphi(n)$, $\tau(n) = \sigma_0(n)$, and $\log n$ ($k = 1 \ge 1$) have infinite logarithmic-average seminorm `avgENorm`:
   - For $f(n) = n$, $\sum_{1 \le n \le N} f(n)/n = N$, so $N / \log(2+N) \to \infty$ (`Papers.arxiv_2510_00008.avgENorm_idArith_eq_top`, `Papers.arxiv_2510_00008.not_mem_hybridSpaceU_idArith`).
   - For $f(n) = \varphi(n)$, $\sum_{1 \le n \le N} \varphi(n)/n \ge (N + 1)/2$, so the ratio diverges (`Papers.arxiv_2510_00008.avgENorm_totientArith_eq_top`, `Papers.arxiv_2510_00008.not_mem_hybridSpaceU_totientArith`).
   - For $f(n) = \tau(n) = \sigma_0(n)$, at $N = 2^{2m}$ we have $\sum_{1 \le n \le 2^{2m}} \tau(n)/n \ge \bigl(\sum_{1 \le a \le 2^m} 1/a\bigr)^2 \ge m^2 / 4$ while $\log(2 + 2^{2m}) \le 2m + 2$ (`Papers.arxiv_2510_00008.avgENorm_divisorCountArith_eq_top`, `Papers.arxiv_2510_00008.not_mem_hybridSpaceU_divisorCountArith`).
   - For $f(n) = \log n$, dyadic grouping on $[2^j, 2^{j+1}-1]$ yields $\sum_{1 \le n \le 2^{m+1}} \frac{\log n}{n} \ge \frac{m(m+1)}{4}\log 2$, outgrowing $\log(2 + 2^{m+1}) = O(m)$ (`Papers.arxiv_2510_00008.avgENorm_logArith_eq_top`, `Papers.arxiv_2510_00008.not_mem_hybridSpaceU_logArith`).
   - Non-vacuity of `HybridSpaceU` is witnessed by `Papers.arxiv_2510_00008.hybridSpaceU_nontrivial` (using `zetaHybrid`).

2. **Definition 2.1 vs. Sections 3–5 (`New_arithmetic_space.tex:94-114` vs. `137, 266`, `arXiv:2510.00008v1`)**: Section 2 defines $\|f\|_{\mathbf{U}}$ via the hybrid Hilbert + logarithmic-average norm, whereas Sections 3–5 work with the logarithmic supremum norm $\|f\|_U = \sup_{n \in \mathbb{N}} |f(n)| / \log(2 + n)$. Neither space contains the other (non-equivalence and strict non-inclusion in both directions):
   - $f(n) = \log(2+n)$ ($n \ge 1$) satisfies $\|f\|_U = 1 < \infty$ (`memLogWeightedSpaceU_logWeightArith`), yet `avgENorm (logWeightArith ℂ) = ⊤` (`Papers.arxiv_2510_00008.not_mem_hybridSpaceU_logWeightArith`).
   - Conversely, the lacunary spike $g(2^{4k}) = (-1)^k 2^k$ ($g(n) = 0$ otherwise) satisfies `hybridENorm g < ⊤` (`Papers.arxiv_2510_00008.hybridENorm_powerTwoSpikeArith_lt_top`), yet $g \notin U$ (`Papers.arxiv_2510_00008.not_memLogWeightedSpaceU_powerTwoSpikeArith`).
   - Both spaces are formalized faithfully (`HybridSpaceU` and `LogWeightedSpaceU`), and `hilbertENorm_lt_top_of_logWeighted` verifies finiteness of the Hilbert component on `LogWeightedSpaceU ℂ`.

3. **Proposition 3.4 (`New_arithmetic_space.tex:225-242`, `arXiv:2510.00008v1`)**: Proposition 3.4 asserts that finitely supported functions $U_0$ are dense in $(U, \|\cdot\|_U)$, claiming at line 233 that $\|f\|_U < \infty$ implies $\sup_{n > N} |f(n)|/\log(2+n) < \varepsilon$ for large $N$. In fact, finiteness of $\|f\|_U$ gives boundedness rather than weighted decay to $0$ at infinity: $f(n) = \log(2+n)$ ($n \ge 1$) lies in $U$ at distance $\ge 1$ from every $g \in U_0$ (`Papers.arxiv_2510_00008.one_le_norm_sub_of_finitelySupported`, `Papers.arxiv_2510_00008.not_denseRange_finitelySupported`). The sharp repair `Papers.arxiv_2510_00008.mem_closure_finitelySupportedSubmodule_iff` characterizes $\overline{U_0}$ as exactly those $f \in U$ with $\|f(n)\|/\log(2+n) \to 0$.

4. **Example 3.5 (`New_arithmetic_space.tex:245-258`, `arXiv:2510.00008v1`)**: Example 3.5 asserts that $d(n), \varphi(n), \mu(n), \lambda(n)$, and $\Lambda(n)$ belong to $(U, \|\cdot\|_U)$. While $\mu, \lambda, \Lambda, 1, \log$, and Dirichlet characters $\chi$ belong to $U$ (`DirichletSeries.lean`), $\varphi(n)$ and $d(n) = \sigma_0(n)$ exceed $O(\log(2+n))$: at $n = 2^{k+1}$, $\varphi(2^{k+1}) = 2^k$ while $\log(2 + 2^{k+1}) = O(k)$ (`Papers.arxiv_2510_00008.not_memLogWeightedSpaceU_totient`), and on cubes of Euclid primorials $d(P_k^3) = 4^{k+1}$ while $\log(2 + P_k^3) = O(2^k)$ (`Papers.arxiv_2510_00008.not_memLogWeightedSpaceU_divisorCount`).

5. **Proposition 4.4 (`New_arithmetic_space.tex:318-351`, `arXiv:2510.00008v1`)**: Proposition 4.4 assumes $\sum_{d \mid n} \log(2+d)\log(2+n/d) \le C \log^2(2+n)$ (line 322), states that a universal constant $C$ exists, and concludes $\|f * g\|_U \le C \|f\|_U \|g\|_U$ after dividing by $\log(2+n)$ (line 346). Three adjustments are needed:
   - Dividing by $\log(2+n)$ requires right-hand side $C \log(2+n)$ (exponent $1$, not $2$).
   - Neither universal inequality holds across all $n \ge 1$: at $n = 30^k$, $(k+1)^3$ divisors each contribute $\ge 1$ while $(\log(2 + 30^k))^2 = O(k^2)$ (`Papers.arxiv_2510_00008.not_exists_universal_divisor_log_sq_bound`), and at $n = 6^k$, $(k+1)^2$ divisors outgrow $\log(2 + 6^k) = O(k)$ (`Papers.arxiv_2510_00008.not_exists_universal_divisor_log_bound`).
   - Unrestricted Dirichlet convolution does not preserve $U$: `(logWeightArith ℝ) * (logWeightArith ℝ)` leaves $U$ (`Papers.arxiv_2510_00008.not_memLogWeightedSpaceU_mul_self`).
   - Sharp repaired versions are proved in `Operators.lean` under a support-restricted divisor-sum bound (`dirichletConvOfSupportBound`, `norm_dirichletConvOfSupportBound_le`), finite-support multipliers (`dirichletMulOp`, `norm_dirichletMulOp_le`), and $\ell^1$-summable multipliers (`dirichletConvL1Op`, `norm_dirichletConvL1Op_le`), each accompanied by a non-degenerate witness (`exists_nondegenerate_support_divisor_bound`, `exists_nondegenerate_summable_dirichletMultiplier`).

6. **Proposition 5.2 (`New_arithmetic_space.tex:472-488`, `arXiv:2510.00008v1`)**: Proposition 5.2 states that $|f(n)| \le C n^\alpha$ ($\alpha < 1$) implies holomorphic extension of $\mathcal{D}(f; s)$ to $\operatorname{Re}(s) > \alpha$, arguing at line 485 that $\sigma > \alpha$ yields $\alpha - \sigma < -1$. In fact $\alpha - \sigma < -1 \iff \sigma > \alpha + 1$. For $f(n) \equiv 1$ (`zetaLogWeighted`) and $\alpha = 0 < 1$, $|f(n)| \le 1 \cdot n^0$ (`Papers.arxiv_2510_00008.zeta_growth_bound_zero`), yet $\mathcal{D}(1; s) = \zeta(s)$ has a simple pole at $s = 1$ and admits no holomorphic extension to $\operatorname{Re}(s) > 0$ (`Papers.arxiv_2510_00008.not_exists_holomorphic_extension_lSeries_zeta_re_gt_zero`, `Papers.arxiv_2510_00008.disproof_prop_5_2`, `Papers.arxiv_2510_00008.not_differentiableOn_lSeries_zeta_re_gt_zero`). The repaired statements on $\operatorname{Re}(s) > \alpha + 1$ (under $|f(n)| \le C n^\alpha$) and on $\operatorname{Re}(s) > \alpha$ (under $|f(n)| \le C n^{\alpha - 1}$) are proved in `DirichletSeries.lean` (`Papers.arxiv_2510_00008.lSeries_differentiableOn_halfPlane_add_one`, `Papers.arxiv_2510_00008.lSeries_analyticOnNhd_halfPlane_add_one`, `lSeries_differentiableOn_halfPlane`, `lSeries_analyticOnNhd_halfPlane`).

Downstream results not formalized (depend on refuted claims): None — all remaining propositions in Sections 3–6 of `arXiv:2510.00008v1` rely directly on $\|f\|_U < \infty$ rather than the refuted universal density or unrestricted convolution claims.
