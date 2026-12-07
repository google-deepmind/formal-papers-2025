# Formalization of `arXiv:2501.05402v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Edge modes in modulated metamaterials based on the three-gap theorem* by Yinglai Wang, Bryn Davies, and Marc Martí-Sabaté (`arXiv:2501.05402v1`). All declarations in `Papers.arxiv_2501_05402` are verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Edge modes in modulated metamaterials based on the three-gap theorem*
- **Author(s)**: Yinglai Wang, Bryn Davies, Marc Martí-Sabaté
- **Copyright**: Copyright © 2025 Yinglai Wang, Bryn Davies, Marc Martí-Sabaté (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.05402 (`arXiv:2501.05402v1`); arXiv physics.app-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Verified exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- **Coverage**: Formalizes every compiled mathematical definition, proposition, theorem, corollary, dispersion identity, and analytical remark in Sections II, III.1, III.2, III.3, and Appendix A of `main.tex` (`arXiv:2501.05402v1`).
- **Non-theorem content**: Figures 2–4 display numerical eigenvalue sweeps (`ω²` vs. `θ`) and sample eigenvectors illustrating the theorems; those numerical plots and qualitative open questions in Section IV (`Conclusion`) carry no mathematical theorem statements beyond the verified analytical results.

## Module Architecture

| Module | Mathematical Content |
| :--- | :--- |
| [`Papers/arxiv-2501.05402.lean`](Papers/arxiv_2501_05402/) | Top-level module re-exporting all submodules |
| [`ThreeGapGeometry.lean`](Papers/arxiv_2501_05402/ThreeGapGeometry.lean) | Orbit points `C_N^θ`, distinctness criteria, sorted points, inter-mass distances `d_j`, and bridge to `Dynamics.orbitPartitionGap` |
| [`SpringChain.lean`](Papers/arxiv_2501_05402/SpringChain.lean) | Periodic spacing extensions `periodicDist`/`periodicDistZ`, finite Dirichlet matrices `K` (`unitCellMatrix`) and `K_n` (`multiCellMatrix`), quadratic form, and positive-definiteness |
| [`BlochMatrix.lean`](Papers/arxiv_2501_05402/BlochMatrix.lean) | Floquet-Bloch matrix `K̃(k)` (`blochMatrix`), infinite-chain equations (`IsFreqSolution`, `IsFloquetSolution`), `IsInPeriodicBand`, and `det K̃(0) = 0` |
| [`FiniteModes.lean`](Papers/arxiv_2501_05402/FiniteModes.lean) | Simple eigenvalues (Prop. III.1), normalized modes, universal eigenvalues (Def. III.1, Prop. III.2), `localisationFactor` (`α(ω)`), and edge localisation (Thm. III.1 & Remark) |
| [`Dispersion.lean`](Papers/arxiv_2501_05402/Dispersion.lean) | Transfer matrices `M_j(ω)` and `T(ω)` (`det T = 1`), `c_{K_{2n}}` factorization, Bloch determinant identity, cosine/Chebyshev dispersion formulas, and `2^q`-cell band-gap reduction (Prop. III.3) |
| [`BandGap.lean`](Papers/arxiv_2501_05402/BandGap.lean) | Infinite mode extension `infiniteModeSeq`, `T(ω)` eigenvalues `{α, α⁻¹}`, and band-gap equivalence (`thm_alphaGap`, Thm. III.2) with non-vacuity witnesses |
| [`ThreeGapModes.lean`](Papers/arxiv_2501_05402/ThreeGapModes.lean) | Uniform singly periodic angles (`θ = i / j`), even-`N` delocalised modes at `θ = (N - 1)/(2N)` (Prop. III.4), and odd-`N` remark at `θ = (N - 2)/(2(N - 1))` |
| [`SSHModels.lean`](Papers/arxiv_2501_05402/SSHModels.lean) | SSH-`n` partition definition (`IsSSHModel`) and exact SSH-2 / SSH-3 characterizations (Appendix A, Props. A.1–A.2) |

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Description | Lean Declaration(s) (`Papers.arxiv_2501_05402`) |
| :--- | :--- | :--- |
| §II (`eq:points`, `main.tex:128–141`) | Three-gap circle points `C_N^θ` and inter-mass gaps `d_j` | `unitOrbitPt`, `threeGapUnitSorted`, `threeGapSorted`, `threeGapUnitDist`, `threeGapDist`, `threeGapUnitDist_eq_orbitPartitionGap` |
| §II.1 (`infinite_sys_diff`, `dispersion relation`) | Infinite difference equation, Floquet solutions, `K̃(k)`, periodic bands | `IsFreqSolution`, `IsFloquetSolution`, `blochMatrix`, `blochMatrix_isHermitian`, `IsInPeriodicBand`, `exists_isFloquetSolution_iff_mem_spectrum`, `isInPeriodicBand_iff_det` |
| §II.2 (`single unit cell`, `multiple unit cell`) | Dirichlet stiffness matrices `K`, `K_n` and strict positivity `0 < ω²` | `springMatrix`, `unitCellMatrix`, `multiCellMatrix`, `unitCellMatrix_posDef`, `multiCellMatrix_posDef`, `pos_of_mem_spectrum_springMatrix` |
| §III.1 (`simple eval`, Prop. III.1) | `K_n` has `nN - 1` simple real eigenvalues with nonzero boundary values | `springMatrix_eigenvector_boundary_ne_zero`, `springMatrix_eigenspace_dim_one`, `injective_eigenvalues_springMatrix`, `prop_simple_eval` |
| §III.1 (`fixed_eval_def`, Def. III.1) | Normalized modes and universal eigenvalues across all `K_n` | `IsNormalizedMode`, `isNormalizedMode_unique_up_to_sign`, `IsUniversalEigenvalue`, `IsLocalisedMode` |
| §III.1 (`fixed K-modes`, Prop. III.2) | Every eigenvalue of `K` is universal (`c_K ∣ c_{K_n}`) | `prop_fixed_K_modes`, `charpoly_unitCell_dvd_multiCell` |
| §III.1 (`thm:alpha1`, Thm. III.1 & Remark) | Localisation iff `\|α(ω)\| ≠ 1`; left (`\|α\| < 1`) vs. right (`\|α\| > 1`) edge | `localisationFactor`, `thm_alpha1`, `remark_left_edge_of_abs_lt_one`, `remark_right_edge_of_abs_gt_one`, `delocalised_boundary_bounds_of_abs_eq_one` |
| §III.2 (`eq:dispersion_cosine`) | Cosine dispersion formula and `c_{K_2}/c_K` limit at `c_K = 0` | `det_blochMatrix_eq_dispersionFactor`, `cos_mul_eq_charpoly_ratio`, `tendsto_charpoly_ratio_dispersionFactor`, `not_isInPeriodicBand_iff_bandGap_ineq` |
| §III.2 (`prop:Proposition33`, Prop. III.3) | `c_{K_{2n}}` factorization, `n`-cell dispersion, and `n = 2^q` band-gap reduction | `multiCell_double_charpoly`, `generalized_dispersion_cosine`, `prop_pow_two_bandGap` |
| §III.2 (`main.tex:415–441`) | Transfer matrices `M_j(ω)`, `T(ω)`, `det T(ω) = 1`, Floquet eigenvalues `e^{±iNk}` | `stepTransferMatrix`, `cellTransferMatrix`, `det_cellTransferMatrix`, `charpoly_cellTransferMatrix`, `isFloquetSolution_eigenvalue_cellTransfer` |
| §III.2 (`Theorem:alphaGap`, Thm. III.2) | For `ω² ∈ σ(K)`, band gap iff `\|α(ω)\| ≠ 1` | `infiniteModeSeq`, `cellTransferMatrix_mulVec_eigen`, `thm_alphaGap`, `isLocalisedMode_iff_not_isInPeriodicBand`, `pow_two_bandGap_isLocalisedMode` |
| §III.3 (`main.tex:508`) | Uniform singly periodic angles (`θ = i / j`, `1 ≤ i < j ≤ N`) have `\|α\| = 1` | `abs_localisationFactor_eq_one_of_const_dist`, `threeGapDist_uniform_of_coprime`, `abs_localisationFactor_eq_one_of_coprime_div_N`, `abs_localisationFactor_eq_one_of_rat_lt` |
| §III.3 (`prop:alpha1`, Prop. III.4) | Even `N`, `θ = (N - 1)/(2N)`: `ω_j² = 2 - 2 cos(2π j / N)` has `α = 1` | `evenSpecialSorted`, `threeGapDist_even_special`, `evenSpecialVec`, `prop_alpha1_even`, `witness_prop_alpha1_even_four` |
| §III.3 (`main.tex:616–618`, Remark) | Odd `N`, `θ = (N - 2)/(2(N - 1))`: `ω_j² = ((N - 1)/N)(2 - 2 cos(2π j / (N - 1)))` has `α = 1` | `oddSpecialSorted`, `threeGapDist_odd_special`, `oddSpecialVec`, `remark_alpha1_odd`, `witness_remark_alpha1_odd_five` |
| Appendix A (`app:SSH`, Def. A.1, Props. A.1–A.2) | SSH-`n` models; SSH-2 iff `N = 2, θ ≠ 1/2`; SSH-3 iff `N = 3, θ ≠ 1/3, 2/3` | `unitIntervalGaps`, `IsSSHModel`, `prop_ssh2_iff`, `prop_ssh3_iff` |

## Formalization Notes

- **Canonical carriers**: Three-gap point orderings and circular gaps build directly on `Dynamics.sortedPt`, `Dynamics.circlePartitionGap`, and `Dynamics.orbitPartitionGap` from `PaperLib.Dynamics.Circle.ThreeDistance`, and finite Dirichlet tridiagonal matrices build on `Matrix.tridiagonalMatrix` and its submatrix/recurrence API from `PaperLib.LinearAlgebra.Determinant.UpperHessenberg`.
- **Distinctness convention in Appendix A and §III.3**: For rational angles `θ = p / q` (`gcd(p, q) = 1`), `unitOrbitPt θ N` is injective if and only if `N ≤ q` (`injective_unitOrbitPt_rat_iff`, noted at `main.tex:684`). Appendix A proves `prop_ssh2_iff` and `prop_ssh3_iff` under this distinctness condition (`Function.Injective (unitOrbitPt θ N)`), while §III.3 (`abs_localisationFactor_eq_one_of_rat_lt`) handles arbitrary `1 ≤ i < j ≤ N` via the deduplicated `q`-mass reduced unit cell (`q = j / gcd(i, j)`).
- **Statement discrepancies**: Two minor proof/scaling discrepancies in `main.tex` (`det K̃(k) = 1` at `main.tex:378`, and `[0, 1)` vs. `[0, N)` length scaling in Proposition III.4's proof and the odd-`N` remark at `main.tex:529, 616–618`) are documented with verifying Lean counterexamples and exact repaired theorems in [Formalization Notes](#formalization-notes).

The following minor statement discrepancies were identified in `main.tex` (`arXiv:2501.05402v1`) while formalizing the results; every theorem in the paper is verified in Lean 4 with the indicated clarifications and repairs.

### 1. Bloch Matrix Determinant vs. Transfer Matrix Determinant (`main.tex:378`)

- **Source text (`main.tex:378`, `arXiv:2501.05402v1`)**: When simplifying the dispersion relation $\det(\omega^2 I_N - \widetilde{K}(k)) = 0$ to the cosine dispersion equation (`eq:dispersion_cosine`), the text writes: *"Using the fact that $\det(\widetilde{K}(k)) = 1$ for all $k$, this simplifies to $\cos Nk = \frac{1}{2}(-1)^N \frac{c_{K_2}(\omega^2)}{c_K(\omega^2)} \prod_{j=0}^{N-1} d_j$."*
- **Discrepancy**: The Floquet-Bloch stiffness matrix $\widetilde{K}(k)$ has zero-frequency eigenvalue $0$ at $k = 0$ (with constant eigenvector $(1,\dots,1)^T$), so $\det(\widetilde{K}(0)) = 0 \neq 1$.
- **Lean counterexample & verification**:
  - `Papers.arxiv_2501_05402.blochMatrix_zero_det`: `(blochMatrix hN d 0).det = 0`.
  - `Papers.arxiv_2501_05402.blochMatrix_det_not_const_one`: `¬ ∀ k : ℝ, (blochMatrix hN d k).det = 1`.
  - `Papers.arxiv_2501_05402.det_cellTransferMatrix`: `(cellTransferMatrix hN d ωSq).det = 1` ($\det T(\omega) = 1$ for the $2 \times 2$ unit-cell transfer matrix).
  - `Papers.arxiv_2501_05402.cos_mul_eq_charpoly_ratio` and `Papers.arxiv_2501_05402.tendsto_charpoly_ratio_dispersionFactor`: the cosine dispersion equation (`eq:dispersion_cosine`) and its limit at roots of $c_K$ hold unconditionally.

### 2. Length-$N$ Scaling in the Proof of Proposition III.4 and the Odd-$N$ Remark (`main.tex:529, 547, 561, 616–618`)

- **Source text (`main.tex:529, 547, 561, 616–618`, `arXiv:2501.05402v1`)**: Inside the proof of Proposition III.4 (`prop:alpha1`, for even $N$ and $\theta = \frac{N-1}{2N}$), `main.tex:529, 547, 561` write $K = N (\cdots)$ and $d_0 = \frac{1}{2N}, d_{N-1} = \frac{1}{N}$ (corresponding to points in $[0, 1)$ rather than §II's $[0, N)$ normalization in `eq:points`), before cancelling $N$ to solve $\left(\frac{1}{N}K - \omega_j^2 I_{N-1}\right)\boldsymbol{v}_j = \boldsymbol{0}$ for $\omega_j^2 = 2 - 2\cos\frac{2\pi j}{N}$. The subsequent remark (`main.tex:616–618`) states that the statement and proof of Proposition III.4 are equivalent for odd $N$ at $\theta = \frac{N-2}{2(N-1)}$.
- **Discrepancy**:
  - For even $N$, Proposition III.4's statement holds **verbatim** under §II's $[0, N)$ normalization (`unitCellMatrix hN d`), where $d_0 = 1/2$, $d_{N-1} = 1$, and the extra factor of $N$ in `main.tex:529, 547, 561` is absent.
  - For odd $N$ at $\theta = \frac{N-2}{2(N-1)}$ under §II's $[0, N)$ normalization (`sum_threeGapDist = N`), the eigenvalues with $|\alpha(\omega_j)| = 1$ acquire the unit-cell length ratio $\frac{N-1}{N}$:
    $$\omega_j^2 = \frac{N - 1}{N}\left(2 - 2\cos\frac{2\pi j}{N - 1}\right), \qquad j \in \left\{1, \dots, \frac{N-1}{2} - 1\right\}$$
    (equivalently, $\omega_j^2 = 2 - 2\cos\frac{2\pi j}{N - 1}$ when the odd-$N$ unit cell is instead normalized to length $N - 1$).
- **Lean counterexample & verification**:
  - `Papers.arxiv_2501_05402.prop_alpha1_even`: verifies Proposition III.4 verbatim for all even $N \ge 2$ (`witness_prop_alpha1_even_four` at $N = 4, j = 1, \omega_1^2 = 2$).
  - `Papers.arxiv_2501_05402.notMem_spectrum_odd_five_two`: proves `(2 : ℝ) ∉ spectrum ℝ (unitCellMatrix h5 d)` at $N = 5, \theta = 3/8$ (showing $2 - 2\cos(\pi/2) = 2$ is not an eigenvalue of $K$ under §II's length-$N$ distances).
  - `Papers.arxiv_2501_05402.remark_alpha1_odd` and `Papers.arxiv_2501_05402.witness_remark_alpha1_odd_five`: prove the exact eigenvalue $\frac{N-1}{N}\left(2 - 2\cos\frac{2\pi j}{N-1}\right)$ (`8/5` at $N = 5, \theta = 3/8, j = 1$) with `localisationFactor = 1`.
