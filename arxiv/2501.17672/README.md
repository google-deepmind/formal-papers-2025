# Approximate Isometries of Hilbert Spaces (`arXiv:2501.17672v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Šemrl (Peter Semrl), *Approximate isometries of Hilbert spaces* (`arXiv:2501.17672v1`; *Proceedings of the American Mathematical Society*, DOI: https://doi.org/10.1090/proc/17383), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximate isometries of Hilbert spaces*
- **Author(s)**: Peter Semrl (Peter Šemrl)
- **Copyright**: Copyright © 2025 Peter Semrl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17672v1 (`arXiv:2501.17672v1`, submitted 2025-01-29); DOI: https://doi.org/10.1090/proc/17383; *Proceedings of the American Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For arbitrary complete real Hilbert spaces $H$ and $K$ (modeled universe-polymorphically on canonical `[NormedAddCommGroup] [InnerProductSpace ℝ ·] [CompleteSpace ·]` carriers without any finite-dimensionality or separability restriction) and any $\varepsilon$-rough isometric embedding $f : H \to K$ (`Metric.IsRoughIsometricEmbedding ε f`) satisfying $f(0) = 0$, Šemrl proves that there exists a real linear isometry $U : H \toₗᵢ[ℝ] K$ whose range orthogonal projection $P = (\mathrm{LinearMap.range}\, U.\mathrm{toLinearMap}).\mathrm{starProjection} : K \toL[ℝ] K$ satisfies

$$\|P f(x) - U x\| \le 2\varepsilon \qquad \text{and} \qquad \|(I - P) f(x)\| \le \sqrt{6\varepsilon \|x\| + \varepsilon^2}$$

for every $x \in H$. All declarations in `Papers/arxiv_2501_17672/` reside inside `namespace Papers.arxiv_2501_17672` and cover:
- All introductory comparison theorems of Section 1 (Hyers–Ulam 1945 Theorems 1 and 4, Omladič–Šemrl 1995 optimal $2\varepsilon$ theorem, Šemrl–Väisälä 2003 left-approximation theorem, metric-midpoint uniqueness and non-surjective Hilbert Mazur–Ulam linearity, origin-shift normalization $x \mapsto f(x) - f(0)$, and the left-inverse deduction $T = U^{-1} P$);
- Every step of Section 3's proof of Theorem 1.3 (Equations (5), (6), (7), and (8)–(10)), wired directly into `exists_linearIsometry_orthogonalProjection_approx`;
- All sharpness and optimality constructions of Section 2 on $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)` (tangential sharpness of $2\varepsilon$, negative-ray uniqueness forcing $W t = (t, 0)$, parabolic planar $\varepsilon$-isometry giving $2\varepsilon \le A$, and point-spike planar $\varepsilon$-isometry family giving $B = \varepsilon^2$ and $A \in [2\varepsilon, 6\varepsilon]$);
- A concrete infinite-dimensional non-surjective parabolic-shift witness on $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`).

## Module Map

| Module | Mathematical scope |
|:--- |:--- |
| `PaperLib/Analysis/InnerProductSpace/HyersUlam.lean` | Classical Hilbert-space Hyers–Ulam stability prerequisites: non-surjective Mazur–Ulam linearity, range completeness of linear isometries, dyadic limit linear isometry, directional inner-product $2\varepsilon$ bound, Šemrl–Väisälä adjoint left approximation, Omladič–Šemrl surjective $2\varepsilon$ equivalence, and swap-shift sharpness witness. |
| `Papers/arxiv_2501_17672/Stability.lean` | Sections 1 and 3: classical surjective $10\varepsilon$ and $2\varepsilon$ theorems, Šemrl–Väisälä left approximation, metric midpoint characterization and Hilbert isometry linearity, all Section 3 intermediate theorems, main orthogonal-projection stability theorem (Theorem 1.3), origin-shift corollary, and $T = U^{-1} P$ deduction. |
| `Papers/arxiv_2501_17672/Optimality.lean` | Section 2: surjective $2\varepsilon$ sharpness across all linear isometries $W : \mathbb{R} \to \mathbb{R}$, negative-ray uniqueness on `EuclideanSpace ℝ (Fin 2)`, parabolic planar $\varepsilon$-isometry ($2\varepsilon \le A$), point-spike planar $\varepsilon$-isometry family ($B = \varepsilon^2$), and joint optimality summary $A \in [2\varepsilon, 6\varepsilon] \wedge B = \varepsilon^2$. |
| `Papers/arxiv_2501_17672/LpShift.lean` | Infinite-dimensional non-surjective parabolic-shift $\varepsilon$-isometry `lpParabolicShift` on $\ell^2(\mathbb{N}, \mathbb{R})$. |
| `Papers/arxiv_2501_17672.lean` | Paper umbrella re-exporting `Stability`, `Optimality`, and `LpShift`. |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2501_17672` |
|:--- |:--- |
| Definition of $\varepsilon$-isometry & origin shift $x \mapsto f(x) - f(0)$ (Section 1) | `Metric.isRoughIsometricEmbedding_iff_norm`, `Metric.isRoughIsometricEmbedding_sub_apply_zero_iff`, `exists_linearIsometry_orthogonalProjection_approx_sub_apply_zero` |
| Theorem 1.1 (Equation (1)) & Omladič–Šemrl $2\varepsilon$ bound (Section 1) | `exists_linearIsometryEquiv_hyersUlamLimit_self_le_ten_mul`, `exists_linearIsometryEquiv_hyersUlamLimit_self_le_two_mul` |
| Theorem 1.2 (Equation (2), Section 1) | `exists_opNorm_eq_one_sub_le_two_mul`, `exists_opNorm_le_one_sub_le_two_mul`, `not_exists_opNorm_eq_one_left_approx_finZero` |
| Metric midpoint uniqueness & non-surjective Hilbert Mazur–Ulam linearity (Section 1) | `eq_half_add_iff_metric_midpoint`, `isometry_map_half_add_eq`, `linearIsometryOfIsometryMapZero`, `coe_linearIsometryOfIsometryMapZero`, `isLinearMap_of_isometry_map_zero` |
| Theorem 1.3 (Equations (3) and (4), Section 1) | `exists_linearIsometry_orthogonalProjection_approx` |
| Deduction of Theorem 1.2 via $T = U^{-1} P$ & $f = P f + (I - P) f$ (Section 1) | `orthogonalLeftInverse`, `norm_orthogonalLeftInverse_eq_one`, `norm_orthogonalLeftInverse_sub_le_of_starProjection_le` |
| Section 2: Sharpness of $2\varepsilon$ in Equation (3) for surjective maps | `exists_norm_starProjection_sub_ge_two_mul_swapShift` |
| Section 2: Parabolic $\varepsilon$-isometry $f : \mathbb{R} \to \mathbb{R}^2$, uniqueness of $U$, and $A \ge 2\varepsilon$ | `parabolicApproxIsometry`, `isRoughIsometricEmbedding_parabolicApproxIsometry`, `exists_neg_norm_starProjection_lt_and_gt_two_mul`, `norm_starProjection_sub_eq_two_mul_abs_of_neg_fstEuclideanTwo`, `two_mul_lt_norm_starProjection_sub_of_neg_fstEuclideanTwo`, `eq_fstEuclideanTwo_of_parabolicApproxIsometry_bound`, `norm_one_sub_starProjection_parabolicApproxIsometry`, `two_mul_le_of_parabolicApproxIsometry_bound` |
| Section 2: Point-spike $\varepsilon$-isometry $f_{\varepsilon,\delta} : \mathbb{R} \to \mathbb{R}^2$ and $B = \varepsilon^2$ | `spikeApproxIsometry`, `isRoughIsometricEmbedding_spikeApproxIsometry`, `eq_fstEuclideanTwo_of_spikeApproxIsometry_bound`, `norm_one_sub_starProjection_spikeApproxIsometry_self`, `sq_le_of_forall_pos_spikeApproxIsometry_bound`, `eq_sq_of_forall_pos_spikeApproxIsometry_bound`, `IsPlanarNormalBound`, `isPlanarNormalBound_six_mul_sq`, `mem_Icc_and_eq_sq_of_isPlanarNormalBound` |
| Section 3: Proof steps (Equations (5)–(10)) | `tendsto_and_isometry_hyersUlamLimit`, `apply_hyersUlamLimit_eq_self_of_norm_sub_le`, `apply_eq_zero_of_mem_orthogonal_range`, `apply_add_orthogonal_eq_equivRange_symm`, `norm_starProjection_sub_le_of_norm_sub_le`, `approx_isometry_scaling_bounds`, `norm_sub_hyersUlamLimit_le` |

## Formalization Notes

- **Nontriviality convention in Theorem 1.2**: The conclusion $\|T\| = 1$ in Theorem 1.2 implicitly assumes $H$ is nontrivial, since when $H = \{0\}$ every bounded linear operator $T : K \to H$ is zero and has $\|T\| = 0$. The formalization states `exists_opNorm_eq_one_sub_le_two_mul` with `[Nontrivial H]`, supplies the unconditional contraction bound $\|T\| \le 1$ in `exists_opNorm_le_one_sub_le_two_mul`, and verifies sharpness of `[Nontrivial H]` on `EuclideanSpace ℝ (Fin 0)` in `not_exists_opNorm_eq_one_left_approx_finZero`.
- **Nonnegative parameter $\varepsilon \ge 0$**: Following Mathlib's `Metric.IsRoughIsometricEmbedding`, Theorems 1.1, 1.2, and 1.3 are proved for all $\varepsilon \ge 0$, directly generalizing the paper's $\varepsilon > 0$ convention.
- **Axioms**: Every theorem in this package is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
