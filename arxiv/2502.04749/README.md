# Bounding User Contributions for User-Level Differentially Private Mean Estimation

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of V. Arvind Rameshwar and Anshoo Tandon, *Bounding User Contributions for User-Level Differentially Private Mean Estimation* (`arXiv:2502.04749v5`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line references below refer to the compiled LaTeX source of `arXiv:2502.04749v5` (`prelim.tex`, `bounding.tex`).

1. **Worst-case bias in dimension $d = 1$ (Lemma III.2 `\label{lem:proj2}` and Proposition III.1 `\label{lem:worst-case}`, `bounding.tex:74-76, 94-106`)**:
   - *Source statement*: States that for every $d \ge 1$ and every clipping strategy $\{a_j^{(\ell)}, b_j^{(\ell)}\}$,
     $\beta^{(d)}(\overline{f}) = \frac{1}{\sum_{\ell'} m_{\ell'}} \sum_{\ell, j} \max\{a_j^{(\ell)}, U - b_j^{(\ell)}\}$.
   - *Discrepancy*: For $d = 1$, signed per-sample errors $x_j^{(\ell)} - \Pi_{[a_j^{(\ell)}, b_j^{(\ell)}]}(x_j^{(\ell)}) \in [-a_j^{(\ell)}, U - b_j^{(\ell)}]$ are scalars that can have opposite signs across samples and cancel in the sum. For example, with $L = 2$ users contributing $m_1 = m_2 = 1$ sample in $[0, 2]$ ($U = 2$), $a_1^{(1)} = b_1^{(1)} = 2$, and $a_1^{(2)} = b_1^{(2)} = 0$, the true worst-case bias is $\beta^{(1)}(\overline{f}) = 1$, whereas $\frac{1}{2} \sum_{\ell, j} \max\{a_j^{(\ell)}, 2 - b_j^{(\ell)}\} = 2$ (`errata_lem_proj2_d_eq_one_counterexample` in `ClippingBias.lean`, and with $\varepsilon = 1$ the true worst-case error is $E_{\overline{f}}^{(1)} = 1 \ne 2$ in `errata_prop_worst_case_d_eq_one_counterexample` in `WorstCaseError.lean`).
   - *Resolution*: We prove the universal upper bound `biasError_clippedMeanEstimator_dim_one_le`, the exact $d = 1$ formula
     $\beta^{(1)}(\overline{f}) = \frac{1}{\sum_{\ell'} m_{\ell'}} \max\left\{\sum_{\ell, j} a_j^{(\ell)}, \sum_{\ell, j} (U - b_j^{(\ell)})\right\}$
     (`biasError_clippedMeanEstimator_dim_one` in `ClippingBias.lean`, with the corresponding `worstCaseError_clippedMeanEstimator_dim_one` in `WorstCaseError.lean`), and equality with the sum-of-maxima formula on the symmetric subfamily $a_j^{(\ell)} + b_j^{(\ell)} = U$ (`biasError_clippedMeanEstimator_dim_one_eq_of_symmetric`, `worstCaseError_clippedMeanEstimator_dim_one_eq_of_symmetric`), which suffices for Theorem III.1.

2. **Symmetrization shift for $d = 1$ in Lemma III.4 (`\label{lem:helper}`, `bounding.tex:157`)**:
   - *Source proof*: When $a_j^{(\tilde{\ell})} + b_j^{(\tilde{\ell})} > U$, sets $\delta = (a_j^{(\tilde{\ell})} + b_j^{(\tilde{\ell})}) - U$ and updates $b_j^{(\tilde{\ell})} \gets b_j^{(\tilde{\ell})} - \delta$.
   - *Discrepancy*: If $a_j^{(\tilde{\ell})} > U/2$ (for instance $a = b = 3/2$ with $U = 2$), shifting only $b$ yields $b - \delta = U - a = 1/2 < 3/2 = a$, violating $a \le b$ (`errata_lem_helper_naive_shift_invalid` in `ThresholdKKT.lean`).
   - *Resolution*: Replacing both endpoints by their midpoint symmetrization $a' = (U + a - b)/2$ and $b' = (U - a + b)/2$ preserves $0 \le a' \le b' \le U$, keeps $b' - a' = b - a$, and never increases worst-case error (`exists_symmetric_clippingParams_dim_one_le` in `ThresholdKKT.lean`).

3. **Necessity of $a_j^{(\ell)} = 0$ for $d \ge 2$ in Lemma III.4 (`\label{lem:helper}`, `bounding.tex:154, 158`)**:
   - *Source statement*: States that for $d \ge 2$, any estimator minimizing $E_{\overline{f}}$ *must* set $a_j^{(\ell)} = 0$ for all $\ell \in [L]$ and $j \in [m_\ell]$.
   - *Discrepancy*: Because $\max\{a_j^{(\ell)}, U - b_j^{(\ell)}\}$ is constant for $0 \le a_j^{(\ell)} \le U - b_j^{(\ell)}$ and $\eta^{(d)}(\overline{f})$ does not depend on $a_j^{(\ell)}$ when $d \ge 2$, any $a_j^{(\ell)} \in [0, U - b_j^{(\ell)}]$ achieves the same worst-case error. For $d = 2, L = 2, m = (2, 1), U = 2, \varepsilon = 2$, taking $a_1^{(1)} = 1 \ne 0$ with $b^{(1)} = (1, 1)$ and $b^{(2)} = (2)$ achieves the global minimum $2$ (`errata_lem_helper_d_ge_two_counterexample` in `ThresholdKKT.lean`).
   - *Resolution*: We prove both the existence reduction `exists_zero_lower_clippingParams_of_two_le` (showing there exists a minimizer with $a_j^{(\ell)} = 0$) and the exact necessary condition $a_j^{(\ell)} \le U - b_j^{(\ell)}$ (`a_le_sub_b_of_min_worstCaseError_of_two_le` in `ThresholdKKT.lean`).

4. **Lagrangian typos and tied multipliers in the KKT proof (`bounding.tex:182-187, 204`)**:
   - *Source proof*: Line 182–183 prints $S$ in place of $\tau$ in the Lagrangian; line 187 writes $\lambda_\tau + \sum_\ell \lambda_\ell = d/\varepsilon$ in the $d = 1$ specialization instead of $1/\varepsilon$; and line 204 assigns $\lambda_\ell = 1/2$ whenever $S^{(\ell),\star} > 0$ and $\lambda_\ell = 0$ when $S^{(\ell),\star} = 0$, which satisfies $\lambda_\tau + \sum_\ell \lambda_\ell = 1/\varepsilon$ only when $2/\varepsilon$ is an integer and there are no ties at $U m_\ell = T_\varepsilon$.
   - *Resolution*: We formulate the general KKT conditions with $\lambda_\tau + \sum_\ell \lambda_\ell = c/\varepsilon$ ($c = 1$ for $d = 1$, $c = 2d$ for $d \ge 2$) and construct explicit multipliers `lambdaTauStar`, `lambdaStar`, `muStar` in `ThresholdKKT.lean` that split residual weight uniformly across tied users at $U m_\ell = T_\varepsilon$ (`optAssignment_satisfiesOptKKT`).

## Source & Attribution

- **Title**: *Bounding User Contributions for User-Level Differentially Private Mean Estimation*
- **Author(s)**: V. Arvind Rameshwar, Anshoo Tandon
- **Copyright**: Copyright © 2026 V. Arvind Rameshwar, Anshoo Tandon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04749 (`arXiv:2502.04749v5`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and appendix results in the compiled LaTeX source (`main-isit-2026-opt-clip.tex`, `prelim.tex`, `bounding.tex`, `experiments.tex`, `app-projection.tex`) under standard Lean axioms:

- **Section II (`prelim.tex`)**:
  - Scalar interval projection $\Pi_{[a,b]}$, $\ell_1 / \ell_p / \ell_\infty$ norms on $\mathbb{R}^d$, $\ell_1$-projection relation, simplex $\Delta_M$, simplex boundary $\delta_M$, and simplex annulus $\mathsf{A}_{\alpha,\beta}$ (`Defs.lean`).
  - Heterogeneous user-level datasets $\mathcal{D} \in \mathsf{D}$ with samples in $\Delta_U$, sample mean $f(\mathcal{D})$, user-level neighbouring relation, user-level $\varepsilon$-differential privacy, user-level sensitivity $\Delta_g$, user-level $\varepsilon$-DP of the Laplace mechanism $M^{\mathrm{Lap}}_g$ (Theorem II.1), and the worst-case estimation error $E_{\overline{f}}^{(d)} = \beta^{(d)}(\overline{f}) + \eta^{(d)}(\overline{f})$ (`Defs.lean`, `PrivacyAndError.lean`).
- **Section III & Appendix A (`bounding.tex`, `app-projection.tex`)**:
  - Necessary and sufficient characterization of $\ell_1$-projections onto $\Delta_\alpha$ via Carathéodory's theorem (Lemma III.1 and Appendix A Proposition A.1), radial projection witness, canonical annulus projection $\mathsf{A}_{\alpha,\beta}(\mathbf{x})$ (Figure 1), and worst-case single-sample clipping error $\sup_{\mathbf{x} \in \Delta_U} \lVert \mathsf{A}_{\alpha,\beta}(\mathbf{x}) - \mathbf{x}\rVert_1 = \max\{\alpha, U - \beta\}$ (`Projection.lean`).
  - Class $\mathsf{B}$ of annulus-clipping estimators and exact worst-case bias $\beta^{(d)}(\overline{f})$ (Lemma III.2, including the exact $d = 1$ formula and equality under $a_j^{(\ell)} + b_j^{(\ell)} = U$; `ClippingBias.lean`).
  - User-level sensitivity $\Delta_{\overline{f}}$, Laplace noise error $\eta^{(d)}(\overline{f})$ (Lemma III.3), and worst-case estimation error $E_{\overline{f}}^{(d)}$ (Proposition III.1; `WorstCaseError.lean`).
  - Order statistic threshold $T_\varepsilon$, repaired symmetry and zero-lower-radius reductions (Lemma III.4), and KKT sufficiency and multiplier construction for the clipping linear program (`ThresholdKKT.lean`).
  - Global optimality of $f^\star$ over all clipping strategies and arbitrary $\ell_1$-projection selectors in $\mathsf{B}$ (Theorem III.1), closed-form optimal worst-case errors $E^{\mathrm{OPT},(1)}(\varepsilon)$ and $E^{\mathrm{OPT},(d)}(\varepsilon)$, small-$\varepsilon$ limits $U/2$ and $U$, and coordinatewise clipping on $[0, U]^d$ under both per-coordinate budget $\varepsilon$ and overall user-level $\varepsilon$-DP (`OptimalClipping.lean`).
- **Section IV (`experiments.tex`)**:
  - Experimental setup ($U = 65$, geometric and extreme-valued contribution collections with exact counts), synthetic distributions ($\mathrm{Unif}((0, U])$ and conditioned Gaussian $\mathcal{N}(U/2, U/4)$ on $(0, U]$), average-case error, vanilla Laplace mechanism, adapted AKMV mechanism (exact sensitivity, privacy, bias, and worst-case error), and user-average pre-processing invariance (`Experiments.lean`, `ComparisonMechanisms.lean`). Section IV's Monte-Carlo plots (Figures 2–3) are empirical simulation results rather than formal theorems.

## Module Structure

- `Papers/arxiv_2502_04749.lean`: Root export module importing all formalization components.
- `Papers/arxiv_2502_04749/Defs.lean`: Norms, simplex/annulus geometry, and user-level datasets.
- `Papers/arxiv_2502_04749/PrivacyAndError.lean`: User-level $\varepsilon$-DP, Laplace mechanism (Theorem II.1), and worst-case error metric.
- `Papers/arxiv_2502_04749/Projection.lean`: $\ell_1$-projections onto $\Delta_\alpha$ and $\mathsf{A}_{\alpha,\beta}$ (Lemma III.1, Proposition A.1, Figure 1).
- `Papers/arxiv_2502_04749/ClippingBias.lean`: Clipped mean estimators and worst-case bias $\beta^{(d)}(\overline{f})$ (Lemma III.2).
- `Papers/arxiv_2502_04749/WorstCaseError.lean`: User-level sensitivity $\Delta_{\overline{f}}$, noise error $\eta^{(d)}(\overline{f})$, and worst-case error $E_{\overline{f}}^{(d)}$ (Lemma III.3, Proposition III.1).
- `Papers/arxiv_2502_04749/ThresholdKKT.lean`: Threshold $T_\varepsilon$, reductions (Lemma III.4), and KKT optimality conditions.
- `Papers/arxiv_2502_04749/OptimalClipping.lean`: Global optimality theorem (Theorem III.1), optimal error formulas, small-$\varepsilon$ limits, and $[0, U]^d$ coordinatewise clipping.
- `Papers/arxiv_2502_04749/Experiments.lean`: Experimental collections, synthetic sample distributions, average-case error, and vanilla Laplace mechanism.
- `Papers/arxiv_2502_04749/ComparisonMechanisms.lean`: Adapted AKMV mechanism analysis and user-average pre-processing invariance.
- `## Formalization Notes`: Statement discrepancies and formalization notes relative to `arXiv:2502.04749v5`.
