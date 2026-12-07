# Predicting the Response of Structurally Altered and Asymmetrical Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Melvyn Tyloo, *Predicting the response of structurally altered and asymmetrical networks*, `arXiv:2506.14609v1` (*Phys. Rev. E* **112**, L042301 (2025)).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source of Melvyn Tyloo, *Predicting the response of structurally altered and asymmetrical networks*, `arXiv:2506.14609v1` (`Arxiv.tex`), together with the repaired Lean 4 statements and concrete counterexamples.

### 1. Symmetry of the Third BCH Response Matrix $\mathbf{M}_3$ (`Arxiv.tex`, line 140)

- **Source location**: `Arxiv.tex`, line 140 (immediately following Eqs. (5)–(7) and the commutator identity $[\mathbf{A}+\mathbf{\Delta},\mathbf{A}^\top+\mathbf{\Delta}^\top] = [\mathbf{A},\mathbf{\Delta}^\top-\mathbf{\Delta}] + [\mathbf{\Delta},\mathbf{\Delta}^\top]$).
- **Source statement**:
  > "One remarks that both matrices ${\bf M}_1$ and ${\bf M}_2$ are symmetric while ${\bf M}_3$ is skew-symmetric."
- **Note**: Under the standing assumption that $\mathbf{A} \in \mathbb{R}^{N \times N}$ is symmetric ($\mathbf{A}^\top = \mathbf{A}$), the matrix
  $$\mathbf{M}_3 = [\mathbf{\Delta} - \mathbf{\Delta}^\top,\; \mathbf{M}_2], \qquad \mathbf{M}_2 = [\mathbf{A}, \mathbf{\Delta}^\top - \mathbf{\Delta}] + [\mathbf{\Delta}, \mathbf{\Delta}^\top],$$
  is **symmetric** ($\mathbf{M}_3^\top = \mathbf{M}_3$), rather than skew-symmetric. Indeed, because $\mathbf{S} := \mathbf{\Delta} - \mathbf{\Delta}^\top$ is skew-symmetric ($\mathbf{S}^\top = -\mathbf{S}$) and $\mathbf{M}_2$ is symmetric ($\mathbf{M}_2^\top = \mathbf{M}_2$), taking the transpose gives
  $$\mathbf{M}_3^\top = (\mathbf{S}\mathbf{M}_2 - \mathbf{M}_2\mathbf{S})^\top = \mathbf{M}_2^\top \mathbf{S}^\top - \mathbf{S}^\top \mathbf{M}_2^\top = -\mathbf{M}_2\mathbf{S} + \mathbf{S}\mathbf{M}_2 = \mathbf{M}_3.$$
  Note that the subsequent formulas in `arXiv:2506.14609v1`—in particular Eq. (9), Eq. (10), and Eq. (11), where $[\mathbf{M}_3]_{jj}$ appears as a generally nonzero diagonal contribution at order $t^3$—use the true definition Eq. (7) and are unaffected by this prose sign slip.
- **Amended statement & Lean formalization**:
  - General symmetry proof: `Papers.arxiv_2506_14609.bchMat₃_isSymm` in [`Defs.lean`](Papers/arxiv_2506_14609/Defs.lean), proving `(bchMat₃ A Δ).IsSymm` whenever `A.IsSymm`.
  - Concrete counterexample under all standing paper assumptions: `Papers.arxiv_2506_14609.witness_joint_and_bchMat₃_not_skewSymm` in [`SpecialCasesAndWitnesses.lean`](Papers/arxiv_2506_14609/SpecialCasesAndWitnesses.lean), instantiated on the 3-node path graph negative Laplacian with self-loops `witnessMatA` ($\mathbf{A}^\top = \mathbf{A}$, $-\mathbf{A} \succeq 0$) and skew-symmetric perturbation `witnessSkewDelta` ($\mathbf{\Delta}^\top = -\mathbf{\Delta}$), where `(bchMat₃ witnessMatA witnessSkewDelta).IsSymm`, `bchMat₃ witnessMatA witnessSkewDelta 0 0 ≠ 0`, and `(bchMat₃ witnessMatA witnessSkewDelta)ᵀ ≠ -bchMat₃ witnessMatA witnessSkewDelta`.

## Source & Attribution

- **Title**: *Predicting the response of structurally altered and asymmetrical networks*
- **Author(s)**: Melvyn Tyloo
- **Copyright**: Copyright © 2025 Melvyn Tyloo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.14609 (`arXiv:2506.14609v1`); DOI: https://doi.org/10.1103/3s3d-qr4l; Phys. Rev. E 112, L042301 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, matrix identities, error bounds, short-time asymptotic expansions, special cases, stability results, and concrete network witnesses in `arXiv:2506.14609v1` (including the Supplemental Material analytical observations) are formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms or external megatheorems.

- Figures 1–3 and Supplemental Material Figures S1–S2 in the source paper present Monte Carlo numerical simulations of random network realizations alongside the analytical formulas; their underlying mathematical definitions ($d_j(t)$ and $\lvert \sum_j d_j(t) \rvert$) and analytical behaviors (short-time invariance under perturbations sharing $\mathbf{\Delta} + \mathbf{\Delta}^\top$, $\mathcal{O}(t^4)$ global scaling for skew-symmetric perturbations, and faster decay under uniform strengthening) are formalized directly.
- A minor symmetry sign discrepancy in line 140 of `arXiv:2506.14609v1` regarding $\mathbf{M}_3$ is documented, proved in amended form (`bchMat₃_isSymm`), and illustrated by a concrete counterexample (`witness_joint_and_bchMat₃_not_skewSymm`) in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2506_14609.lean`](Papers/arxiv_2506_14609/) | Top-level umbrella importing all submodules. |
| [`Defs.lean`](Papers/arxiv_2506_14609/Defs.lean) | Impulse-response ODE trajectories (`impulseTrajectory`, `impulseTrajectory_hasDerivAt`, `eq_impulseTrajectory_of_hasDerivAt`), exact local and global squared responses (`localSquaredResponse`, `globalSquaredResponse`), response differences (`localResponseDiff`, `globalResponseDiff`), BCH matrices (`bchMat₁`, `bchMat₂`, `bchMat₃`), symmetry and trace identities (`bchMat₃_isSymm`, `trace_bchMat₁_mul_bchMat₂`, `trace_bchMat₁_sq_mul_bchMat₂`), and skew-symmetric formulas. |
| [`ExponentialTaylor.lean`](Papers/arxiv_2506_14609/ExponentialTaylor.lean) | Explicit Banach-algebra Taylor remainder bounds for `NormedSpace.exp` (`norm_exp_sub_expTaylorPoly_le`), third-order BCH series matching (`bch_coeff₂_eq`, `bch_coeff₃_eq`), and fourth-order trace matching (`trace_bch_coeff₄_eq`). |
| [`ResponseExpansions.lean`](Papers/arxiv_2506_14609/ResponseExpansions.lean) | Third-order BCH approximation error bounds $\mathcal{O}(t^4)$ locally (`exists_abs_localSquaredResponse_sub_bchLocalApprox_le`) and $\mathcal{O}(t^5)$ globally (`exists_abs_globalSquaredResponse_sub_bchGlobalApprox_le`), short-time local (`localShortTimeApprox`, Eq. (11)) and global (`globalShortTimeApprox`, Eq. (10)) Taylor expansions, same-symmetric-part invariance theorems, and short-time global response decrease under non-commuting skew-symmetric perturbations (`globalResponseDiff_skewSymm_neg_near_zero`). |
| [`SpecialCasesAndWitnesses.lean`](Papers/arxiv_2506_14609/SpecialCasesAndWitnesses.lean) | Normal-matrix sanity check (`normal_case_exact`), unaltered asymmetrical network decomposition (`symmPart`, `skewPart`, `unaltered_asymmetrical_globalResponseDiff_neg_near_zero`), non-positive eigenvalue stability (`neg_posSemidef_iff_eigenvalues_nonpos`, `localSquaredResponse_le_one_of_neg_posSemidef`), negative graph Laplacians with self-loops (`neg_lapMatrix_add_diagonal_spec`), concrete 3-node network witness (`witness_joint_and_bchMat₃_not_skewSymm`), and faster-decay results (`faster_decay_of_positive_scaling`, `witness_faster_decay`). |

## Key Paper Results

- **Eqs. (1)–(3) (Impulse response and exact matrix-exponential formula)**: `impulseTrajectory_hasDerivAt`, `eq_impulseTrajectory_of_hasDerivAt`, `localSquaredResponse_eq_exp_mul_transpose`, `globalSquaredResponse_eq_trace`.
- **Eqs. (4)–(9) & Footnote [27] (BCH matrices and approximation accuracy)**: `commutator_add_transpose_eq`, `bchMat₁_isSymm`, `bchMat₂_isSymm`, `bchMat₃_isSymm`, `exists_abs_localSquaredResponse_sub_bchLocalApprox_le` ($\mathcal{O}(t^4)$), `exists_abs_globalSquaredResponse_sub_bchGlobalApprox_le` ($\mathcal{O}(t^5)$).
- **Eq. (10) (Fourth-order global short-time expansion & asymmetry onset)**: `exists_abs_globalSquaredResponse_sub_globalShortTimeApprox_le`, `exists_abs_globalSquaredResponse_sub_of_add_transpose_eq_le`, `exists_abs_globalResponseDiff_skewSymm_le`, `globalResponseDiff_skewSymm_neg_near_zero`.
- **Eq. (11) & Figs. 2–3 (Third-order local short-time expansion)**: `exists_abs_localSquaredResponse_sub_localShortTimeApprox_le`, `exists_abs_localSquaredResponse_sub_of_add_transpose_eq_le`, `exists_abs_localResponseDiff_skewSymm_le`.
- **Special regimes & stability**: `normal_case_exact`, `unaltered_asymmetrical_globalResponseDiff_neg_near_zero`, `neg_posSemidef_iff_eigenvalues_nonpos`, `localSquaredResponse_le_one_of_neg_posSemidef`, `neg_lapMatrix_add_diagonal_spec`, `witness_joint_and_bchMat₃_not_skewSymm`, `faster_decay_of_positive_scaling`.
