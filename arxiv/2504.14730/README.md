# Optimizing Noise Distributions for Differential Privacy

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimizing Noise Distributions for Differential Privacy* (`arXiv:2504.14730v2`).

## Source & Attribution

- **Title**: *Optimizing Noise Distributions for Differential Privacy*
- **Author(s)**: Atefeh Gilani, Juan Felipe Gomez, Shahab Asoodeh, Flavio P. Calmon, Oliver Kosut, Lalitha Sankar
- **Copyright**: Copyright © 2025 Atefeh Gilani, Juan Felipe Gomez, Shahab Asoodeh, Flavio P. Calmon, Oliver Kosut, Lalitha Sankar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.14730 (`arXiv:2504.14730v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, remarks, propositions, lemmas, theorems, and optimization algorithms in Sections 1–4 and Appendices A–C of `arXiv:2504.14730v2` are formalized inside `namespace Papers.arxiv_2504_14730` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero conditional conjecture hypotheses.

Section 5 (*Numerical Results*) and Appendix D (*Additional Numerical Results*) present empirical benchmark evaluations and figures comparing numerically computed noise distributions against Gaussian, Laplace, Staircase, and Cactus mechanisms and contain no mathematical theorems or propositions to formalize.

## Shared Mathematical Carriers

The formalization states its definitions and theorems directly on shared upstream carriers across `Mathlib`, `TauCeti`, and `PaperLib`:

- **Rényi divergence & Hellinger integral**: `InformationTheory.renyiDiv` and `InformationTheory.hellingerIntegral` (`PaperLib.InformationTheory.Renyi.Divergence`, `.Hellinger`, `.DataProcessing`).
- **Approximate DP & Rényi DP**: `InformationTheory.IsApproxIndistinguishable` (`PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability`) and mechanism-level `InformationTheory.IsMechanismApproxDP`, `bestApproxDP`, `IsMechanismRenyiDP`, `bestRenyiDP` (`PaperLib.InformationTheory.DifferentialPrivacy.RenyiDP`).
- **Probability densities, moments & reference discrete mechanisms**: `TauCeti.Probability.Density` (`HasPDF`, `pdf`), `ProbabilityTheory.variance`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.cdf`, `TauCeti.Probability.discreteGaussianMeasure`, and `TauCeti.Probability.discreteLaplaceMeasure`.
- **Moore–Penrose pseudoinverse**: `LinearMap.IsMoorePenroseInverse` and `Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose` (`TauCeti.Analysis.InnerProductSpace.MoorePenrose`).

## Module Architecture & Section Mapping

| Paper Section (`arXiv:2504.14730v2`) | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| General Rényi DP composition & moments accountant | `PaperLib/InformationTheory/DifferentialPrivacy/RenyiDP.lean` | `IsMechanismApproxDP`, `bestApproxDP`, `IsMechanismRenyiDP`, `bestRenyiDP`, `IsMechanismRenyiDP.prod`, `bestRenyiDP_prod_le`, `IsMechanismRenyiDP.pi`, `bestRenyiDP_pi_le`, `IsMechanismRenyiDP.isMechanismApproxDP`, `bestApproxDP_le_iInf_renyiDP` |
| Section 2: Preliminaries (Definitions 2.1–2.2, Propositions 2.3–2.4, additive mechanisms) | `Papers/arxiv_2504_14730/Preliminaries.lean` | `IsEpsilonDeltaDP`, `bestEpsilon`, `IsAlphaGammaRDP`, `bestGamma_eq_sInf`, `composition_rdp`, `pi_composition_rdp`, `moments_accountant_translation`, `moments_accountant_translation_ereal`, `hellingerIntegral_additiveMechanism_eq_shift`, `renyiDiv_additiveMechanism_eq_shift`, `hellingerIntegral_withDensity_pos`, `discreteGaussianMechanism`, `discreteLaplaceNoise_singleton` |
| Section 3 & Appendix A: Minimax setup & Theorem 3.1 | `Papers/arxiv_2504_14730/SymmetryOptimality.lean` | `gPointwise`, `gMax`, `rdpMax`, `IsFeasibleNoise`, `IsSymmetricNoise`, `symmetrizeMeasure`, `isFeasibleNoise_convex`, `gPointwise_convex`, `gMax_convex`, `gPointwise_reflect`, `gMax_reflect`, `gMax_symmetrizeMeasure_le`, `rdpMax_symmetrizeMeasure_le`, `iInf_gMax_symm_eq`, `iInf_rdpMax_symm_eq`, `exists_symm_minimizer_of_minimizer`, `cont_symmetry_optimality`, `disc_symmetry_optimality` |
| Section 3.1: Symmetric piecewise-constant PDF & PMF families (Remark 3.2, Definitions 3.3–3.4) | `Papers/arxiv_2504_14730/DistributionFamilies.lean` | `binInterval`, `ae_mem_iUnion_binInterval`, `pcWeight`, `pcPdf`, `IsNormalizedWeights`, `continuousNoiseMeasure`, `discreteNoiseMeasure`, `discreteNoisePMF`, `isProbabilityMeasure_continuousNoiseMeasure`, `hasPDF_continuousNoiseMeasure`, `isSymmetricNoise_continuousNoiseMeasure`, `isSymmetricNoise_discreteNoiseMeasure`, `gObjUnrestricted`, `gObjFormula`, `gObjFormulaFin` |
| Section 3.1 & Appendix B: Expected cost & closed-form variance (Proposition 3.5) | `Papers/arxiv_2504_14730/CostAndVariance.lean` | `continuousBinAvg`, `continuousBinAvg_sq`, `expectedCost_continuousNoiseMeasure`, `expectedCost_discreteNoiseMeasure`, `integral_id_continuousNoiseMeasure`, `integral_id_discreteNoiseMeasure`, `tailSqMoment`, `tsum_tail_sq`, `variance_continuousNoiseMeasure`, `variance_discreteNoiseMeasure` |
| Appendix C & Section 4 boundary behavior: Hellinger shift alignment & closed form | `Papers/arxiv_2504_14730/ObjectiveFormula.lean` | `gMax_continuousNoiseMeasure_eq_top_of_exists_zero`, `gMax_discreteNoiseMeasure_eq_top_of_exists_zero`, `gPointwise_discreteNoiseMeasure_eq_tsum`, `gPointwise_continuousNoiseMeasure_affine_interp`, `gPointwise_continuousNoiseMeasure_le_max_endpoints`, `tsum_pcWeight_rpow_eq_gObjUnrestricted`, `gObjUnrestricted_eq_gObjFormula`, `gObjUnrestricted_eq_gObjFormulaFin`, `gObjFormula_gt_gObjUnrestricted_counterexample` |
| Section 3.2: Finite-dimensional convex optimization (Theorem 3.6 & Remark 3.7) | `Papers/arxiv_2504_14730/ConvexOptimization.lean` | `gMax_continuousNoiseMeasure_eq_discrete`, `gMax_continuousNoiseMeasure_eq_iSup`, `gMax_continuousNoiseMeasure_eq_iSup_formula`, `gMax_discreteNoiseMeasure_eq_iSup`, `convex_contFeasibleWeights`, `convexOn_sup_gObjUnrestricted`, `iInf_rdpMax_contFeasibleWeights_eq`, `iInf_rdpMax_discFeasibleWeights_eq`, `iInf_formula_ne_counterexample`, `iInf_rdpMax_contFeasibleWeights_sq_scale_invariant` |
| Section 4: Gaussian CDF bisection initialization (Algorithm 2) & optimal Gaussian $\alpha^*$ | `Papers/arxiv_2504_14730/GaussianInit.lean` | `gaussianInitWeights`, `isNormalizedWeights_gaussianInitWeights`, `bisectionLoop_width`, `algInitWeights`, `momentsAccountantAlphaObj`, `optimalGaussianAlpha`, `gaussianMomentsAccountant_eq_min_iff`, `isEpsilonDeltaDP_pi_gaussian_optimalAlpha`, `newtonAlphaStep` |
| Section 4: Linear equality constraints & Moore–Penrose preconditioning | `Papers/arxiv_2504_14730/ConstraintPreconditioning.lean` | `contConstraintMatrix`, `discConstraintMatrix`, `contConstraintMatrix_mulVec_eq_iff`, `discConstraintMatrix_mulVec_eq_iff`, `surjective_contConstraintMatrix`, `precondMatrix`, `posDef_transformedConstraintMatrix_mul_transpose`, `moorePenroseRightInverse`, `isMoorePenroseInverse_moorePenroseRightInverse` |
| Section 1 (Algorithm 1) & Section 4 (Algorithm 3): Preconditioned projected GD & end-to-end DP guarantees | `Papers/arxiv_2504_14730/PreconditionedGD.lean` | `projectedGrad`, `mulVec_pgdCandidate_eq`, `dotProduct_grad_pgdCandidate_sub`, `stepSizeUB`, `pgdCandidate_pos`, `exists_pgdCandidate_eq_zero_at_stepSizeUB`, `backtrackingStep`, `algGDLoop_pos`, `mulVec_algGDLoop_eq`, `algOptimalNoise`, `algOptimalNoise_invariants`, `algOptimalNoise_continuous_dp`, `algOptimalNoise_discrete_dp` |

See [Formalization Notes](#formalization-notes) for the shift-range condition $t \le 2N + 1$ in the objective formula of Theorem 3.6 relative to `arXiv:2504.14730v2`.

## Formalization Notes

### 1. Shift-Range Condition $t \le 2N + 1$ in Theorem 3.6 and Appendix C

- **Source location (`arXiv:2504.14730v2`)**: Section 3.2, Theorem 3.6 and its objective formula for $g_\alpha(\mathbf{p}, t)$ (`main.tex`, lines 513–530), and Appendix C (Proof of Theorem 3.6, `main.tex`, lines 1101–1134).
- **Statement discrepancy**: In Appendix C (`main.tex:1101`), the inner Hellinger integral at integer shift $t = |a| \ge 1$ is accurately reduced to the single finite sum (`gObjUnrestricted`)
  $$g_\alpha(\mathbf{p}, t) = \frac{p_N \, r}{1 - r}\bigl(r^{(1-\alpha)t} + r^{\alpha t}\bigr) + \sum_{j = -t - N}^{N} w_{t+j}^\alpha \, w_j^{1-\alpha},$$
  where $w_k = p_{|k|}$ for $|k| < N$ and $w_k = p_N r^{|k| - N}$ for $|k| \ge N$ (`pcWeight`). In `main.tex:1118-1121` and the Theorem 3.6 objective formula (`main.tex:526-528`), this sum over $j \in [-t - N, N]$ is split into three sub-sums over $[-t - N, -N - 1]$, $[-N, N - t]$, and $[N - t + 1, N]$ (`gObjFormula`), substituting $w_k = p_{|k|}$ whenever an index is treated as lying in $[-N, N]$.
  - When $1 \le t \le 2N + 1$ (equivalently $s / \Delta \le 2N + 1$, the regime in which the $(2N + 1)$-bin body region $[-N, N]$ is at least as wide as the shift $s / \Delta$), we have $-N \le N - t + 1$, the three intervals $[-t - N, -N - 1]$, $[-N, N - t]$, and $[N - t + 1, N]$ partition $[-t - N, N]$ disjointly, and every subscript $|j|$ or $|t + j|$ appearing as $p_{|\cdot|}$ satisfies $\le N$.
  - When $t \ge 2N + 2$, however, $N - t + 1 \le -N - 1$. Consequently, $[-N, N - t]$ is empty while $[N - t + 1, N]$ extends below $-N$ and overlaps $[-t - N, -N - 1]$ on $j \in [N - t + 1, -N - 1]$; in addition, indices such as $j = -N - 1$ produce $|t + j| = t - N - 1 \ge N + 1 > N$, outside the coordinate range of $\mathbf{p} = (p_0, \dots, p_N) \in [0, 1]^{N+1}$.
- **Verified counterexamples in Lean**:
  - `Papers.arxiv_2504_14730.gObjFormula_gt_gObjUnrestricted_counterexample` (`Papers/arxiv_2504_14730/ObjectiveFormula.lean`) instantiates a strictly positive normalized symmetric distribution satisfying all hypotheses of Definitions 3.3–3.4 and Theorem 3.6: $N = 1$, $r = 1/2$, $\Delta = 1$, $\alpha = 2$, $\mathbf{p} = (1/3, 1/6)$ (a centered Discrete Laplace distribution), and shift $t = s = 4 > 2N + 1 = 3$. On these parameters, `gObjFormula 1 (1/2) 2 p 4 - gObjUnrestricted 1 (1/2) 2 p 4 = 1/12 > 0`, so `gObjFormula` strictly overcounts the true Hellinger integral $H_2(P_Z \Vert T_4 P_Z)$.
  - `Papers.arxiv_2504_14730.iInf_formula_ne_counterexample` (`Papers/arxiv_2504_14730/ConvexOptimization.lean`) proves that at $N = 1$, $r = 1/2$, $\Delta = 1$, $\alpha = 2$, and $M = 4 > 2N + 1 = 3$ under quadratic cost ($C = 1$ discrete, $C = 13/12$ continuous), all four outer minimax infima using `gObjFormula` strictly exceed the true continuous and discrete minimax objectives, confirming that $M \le 2N + 1$ is sharp for the partitioned objective reformulation.
- **Formalized resolution**: Both forms are proved in `ObjectiveFormula.lean` and `ConvexOptimization.lean`:
  1. **Unrestricted shift theorem** (`tsum_pcWeight_rpow_eq_gObjUnrestricted`, `gMax_continuousNoiseMeasure_eq_iSup`, `gMax_discreteNoiseMeasure_eq_iSup`, `iInf_rdpMax_contFeasibleWeights_eq`, `iInf_rdpMax_discFeasibleWeights_eq`): holds for **all** $N \ge 1$ and all sensitivity bounds $M = s / \Delta \ge 1$ without upper restriction on $t$, using `gObjUnrestricted`.
  2. **Partitioned formula specialization** (`gObjUnrestricted_eq_gObjFormula`, `gObjUnrestricted_eq_gObjFormulaFin`, `gMax_continuousNoiseMeasure_eq_iSup_formula`, `iInf_rdpMax_contFeasibleWeights_eq_formula`, `iInf_rdpMax_discFeasibleWeights_eq_formula`): establishes exact agreement with the partitioned Theorem 3.6 objective formula (`gObjFormula` and the pure `Fin (N + 1)`-indexed `gObjFormulaFin`) whenever $M \le 2N + 1$.
