# PtyGenography: Using Generative Models for Regularization of the Phase Retrieval Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Selin Aslan, Tristan van Leeuwen, Allard Mosk, Palina Salanevich
- **arXiv**: `arXiv:2502.01338v1` (https://arxiv.org/abs/2502.01338)

## Formalization Notes

1. **Intermediate inequality in the proof of Lemma 3 (`SampTA_PtyGenography.tex:246`, `arXiv:2502.01338v1`)**:
   - **Compiled statement**: In the proof of Lemma 3, the paper states that for any ${\bf f} \in \mathbb{C}^n$ and ${\bf z} \in \mathbb{C}^k$,
     $$\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\|_2 \le \sqrt{\|\mathcal{A}({\bf f}) - \mathcal{A}({\bf f}_0)\|_2^2 + \lambda^2 \|\mathcal{G}({\bf z}) - {\bf f}\|_2^2 + \|\boldsymbol{\varepsilon}\|_2^2}.$$
   - **Note**: Expanding $\|\mathcal{A}({\bf f}) - {\bf y}\|_2^2 = \|\mathcal{A}({\bf f}) - \mathcal{A}({\bf f}_0) - \boldsymbol{\varepsilon}\|_2^2$ omits the cross term $-2\,\mathrm{Re}\,\langle \mathcal{A}({\bf f}) - \mathcal{A}({\bf f}_0), \boldsymbol{\varepsilon}\rangle$, which can be positive when ${\bf f} \ne {\bf f}_0$. Consequently, the displayed inequality does not hold for arbitrary ${\bf f} \in \mathbb{C}^n$, even under all standing assumptions of Section II ($1 < \beta$, $1 < \gamma < \alpha$, $\beta\gamma < \alpha$, injectivity and bi-Lipschitz bounds for $\mathcal{A}$, $\mathcal{G}$, and $\mathcal{A} \circ \mathcal{G}$) and global optimality in Equation (3).
   - **Formal counterexample (under standard Lean axioms)**: `Papers.arxiv_2502_01338.exists_counterexample_unified_residual_sqrt_step` exhibits an explicit system on $\mathbb{C}^1, \mathbb{C}^2$ ($\alpha = 10$, $\beta = \gamma = 2$, $\lambda = 20$) satisfying all standing assumptions and Equation (3) optimality where the right-hand side is $\sqrt{200}$ while $\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\|_2 = 16 = \sqrt{256}$.
   - **Repair and impact**: The valid general optimality bound is
     $$\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\|_2 \le \sqrt{\|\mathcal{A}({\bf f}) - {\bf y}\|_2^2 + \lambda^2 \|\mathcal{G}({\bf z}) - {\bf f}\|_2^2}$$
     (`Papers.arxiv_2502_01338.unified_residual_le_sqrt_general`). At ${\bf f} = {\bf f}_0$, $\|\mathcal{A}({\bf f}_0) - {\bf y}\|_2^2 = \|\boldsymbol{\varepsilon}\|_2^2$, yielding $\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\|_2 \le \sqrt{\lambda^2 \|\mathcal{G}({\bf z}_0) - {\bf f}_0\|_2^2 + \|\boldsymbol{\varepsilon}\|_2^2}$ (`Papers.arxiv_2502_01338.unified_residual_le_sqrt`). Lemma 3 itself (`Papers.arxiv_2502_01338.unified_reconstruction_error_bound`) and all downstream results hold unchanged.

## Source & Attribution

- **Title**: *PtyGenography: using generative models for regularization of the phase retrieval problem*
- **Author(s)**: Selin Aslan, Tristan van Leeuwen, Allard Mosk, Palina Salanevich
- **Copyright**: Copyright © 2025 Selin Aslan, Tristan van Leeuwen, Allard Mosk, Palina Salanevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01338 (`arXiv:2502.01338v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions,
optimization formulations, limiting regimes, reconstruction error bounds, bias detection
inequalities, generic optimization reductions, and phase retrieval operator constructions of
`arXiv:2502.01338v1`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using canonical shared carriers (`BiLipschitzWith` from
`PaperLib.Topology.MetricSpace.BiLipschitz`, `Matrix.dftMatrix` from
`PaperLib.LinearAlgebra.Matrix.Spark`, and `EuclideanSpace` from `Mathlib`). Empirical plots
and numerical L-BFGS benchmark runs on the MNIST digits dataset in Section III.A are empirical
experiments and not mathematical theorems; the underlying mathematical operators (phase retrieval
map $\mathcal{A}({\bf f}) = |A{\bf f}|^2$, masked Fourier transform matrix
$F\,\mathrm{diag}({\bf a}_j)$, and affine PCA generative model
$\mathcal{G}({\bf z}) = G{\bf z} + {\bf b}$) and the algebraic reductions (including the
${\bf w} = {\bf 1}$ Tikhonov specializations) of Section III are formalized. See
`## Formalization Notes` for a minor note on an intermediate proof-step inequality in
Lemma 3 (`SampTA_PtyGenography.tex:246`); Lemma 3 itself holds unchanged.

## Module Structure

| Module | Source Section(s) | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2502_01338.ReconstructionError` | Sections I, II, II.A, II.B | Additive noise model ${\bf y} = \mathcal{A}({\bf f}_0) + \boldsymbol{\varepsilon}$; conventional objective (Equation (1)) and generative objective (Equation (2)); symmetric bi-Lipschitz operator bounds (`BiLipschitzWith`); Lemma 1 (`conventional_reconstruction_error_bound`, `_sq`, `_euclidean`); Lemma 2 (`generative_reconstruction_error_bound`, `_sq`, `_bias`, `_bias_sq`, `_euclidean`); Remark 2 variance comparison; Section II.B defect model and two-sided bias detection bounds (`bias_detection_bounds`). |
| `Papers.arxiv_2502_01338.UnifiedApproach` | Sections II.C, III | Unified variational objective (Equation (3), `combinedObjective`), exact $\lambda = 0$ reduction, and rigorous $\lambda \to \infty$ penalty convergence to Equation (2) (`tendsto_penalty_zero_of_isMinOn_combinedObjective`, `tendsto_iInf_combinedObjective_atTop`, `tendsto_generativeObjective_of_isMinOn_combinedObjective`); Lemma 3 (`unified_reconstruction_error_bound`, `_abs`, `_bias`, `_euclidean`) with repaired intermediate bound (`unified_residual_le_sqrt_general`); Remark 3 noise-proportional parameter scaling and vanishing-noise limit (`unified_error_tendsto_zero_of_proportional_lambda`); generic weighted optimization problem (Equation (4), `unifiedGenericObjective`) and its exact conventional, generative, combined, and Tikhonov (${\bf w} = {\bf 1}$) reductions. |
| `Papers.arxiv_2502_01338.PhaseRetrievalModels` | Sections I, II, III.A | Generalized phase retrieval map (`phaseRetrievalMap`), global phase invariance and failure of unquotiented injectivity (`not_injective_phaseRetrievalMap`), masked Fourier operator built from canonical `Matrix.dftMatrix` (`maskedFourierBlock`, `maskedFourierMatrix`, `maskedFourierPhaseRetrievalMap`), affine PCA generative model (`affineGenerativeModel`), full joint intended-domain non-vacuity (`exists_intended_domain_regularized_system`, `exists_intended_domain_full_system`), and the counterexample to the unspecialized Lemma 3 proof-step inequality (`exists_counterexample_unified_residual_sqrt_step`). |
| `Papers.arxiv_2502_01338` | All sections | Root umbrella re-exporting `ReconstructionError`, `UnifiedApproach`, and `PhaseRetrievalModels`. |
