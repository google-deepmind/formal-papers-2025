# Formalization of `arXiv:2510.10945`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas,
theorems, corollaries, and proofs in Haishan Ye, Xiangyu Chang, and Xi Chen,
*A Unified Zeroth-Order Optimization Framework via Oblivious Randomized Sketching*
(`arXiv:2510.10945`, submitted 2025-10-13).

All declarations live in `namespace Papers.arxiv_2510_10945` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems.

## Formalization Notes

This file records minor local mathematical discrepancies identified in the compiled LaTeX source of
Haishan Ye, Xiangyu Chang, and Xi Chen, *A Unified Zeroth-Order Optimization Framework via
Oblivious Randomized Sketching* (`arXiv:2510.10945`, 2025-10-13). Each item below is accompanied
by a machine-checked counterexample under standard Lean axioms in
`Papers/arxiv_2510_10945/CounterexamplesAndWitnesses.lean` and a repaired proof used across the
downstream theorems.

1. **Spurious factor `1/4` in Eq. `eq:sta`** (`Sec2_Problem_Setting.tex:146-150`, `arXiv:2510.10945`):
   - *Source statement*: From Definition 1 (`eq:mat_pd`) applied to $A^{1/2}$ with parameter
     $0 < \gamma \le 1$, the paper writes
     $\|S_t^\top A S_t\|_2 \le (\gamma + 1)\|A\|_2 + \gamma \frac{\mathrm{tr}(A)}{4k}$.
   - *Discrepancy*: The factor $1/4$ belongs to the special case $\gamma = 1/4$ (where
     $\gamma / k = 1/(4k)$), not alongside a general $\gamma \in (0, 1]$. For $\gamma = 1$,
     $k = 1$, $A = I_2$, and $S = \sqrt{3}\,I_2$, the sketching inequality in `eq:mat_pd` holds
     ($\|S S^\top - I_2\|_2 = 2 \le 1 \cdot (1 + 2/1)$), yet $\|S^\top A S\|_2 = 3 > 5/2$.
   - *Formal counterexample*: `Papers.arxiv_2510_10945.counterexample_eq_sta`.
   - *Repair*: The sharp bound is $\|S_t^\top A S_t\|_2 \le (\gamma + 1)\|A\|_2 + \gamma \frac{\mathrm{tr}(A)}{k}$,
     proved in `Papers.arxiv_2510_10945.opNorm_sketch_posSemidef_le_of_event` and
     `Papers.arxiv_2510_10945.opNorm_sketch_posSemidef_high_prob` (recovering
     $\frac{5}{4}\|A\|_2 + \frac{\mathrm{tr}(A)}{4k}$ at $\gamma = 1/4$).

2. **Omitted union-bound factor in Lemma `lem:ske` and downstream one-step probability bounds**
   (`Sec3_convegence_convex_quad.tex:79-88`, `appendix.tex:67-123`, `arXiv:2510.10945`):
   - *Source statement*: Assuming $S_t$ is a $(1/4, k, \delta/T)$-oblivious sketching matrix,
     Lemma `lem:ske` concludes that both the matrix bound on $\|S_t^\top A S_t\|_2$ and the
     vector norm-preservation bound on $\|S_t^\top \nabla \phi(x_t)\|^2$ hold simultaneously with
     probability at least $1 - \delta/T$.
   - *Discrepancy*: The proof invokes Definition 1 twice on $S_t$ (once for $A^{1/2}$ and once for
     $\nabla\phi(x_t)$), so the union bound yields probability at least $1 - 2\delta/T$ (and
     $1 - 3\delta/T$ in Lemma `lemma:th_part2`, where three sketching events are combined). On the
     uniform 3-point probability space $\Omega = \mathrm{Fin}\,3$ with $d = \ell = 2$, $k = 1$,
     $\delta = 1/3$, $T = 1$, $S(0) = I_2$, $S(1) = \mathrm{diag}(\sqrt{1/3}, 1)$,
     $S(2) = \mathrm{diag}(1, \sqrt{5/3})$, $A = \mathrm{diag}(1/100, 1)$, and
     $\phi(x) = \frac{1}{2} x^\top A x + x_0$, $S$ is a $(1/4, 1, 1/3)$-oblivious sketch, yet the
     conjunction in Lemma `lem:ske` holds with probability $1/3 < 2/3 = 1 - \delta/T$.
   - *Formal counterexample*: `Papers.arxiv_2510_10945.counterexample_lem_ske_union_bound`.
   - *Repair*: Both calibrated forms are formalized: with a $(1/4, k, \delta/T)$-oblivious sketch
     the conjunction holds with probability $\ge 1 - 2\delta/T$ (or $\ge 1 - 3\delta/T$ for
     Lemma `lemma:th_part2`), and calibrating the per-step failure parameter to $\delta/(2T)$ (or
     $\delta/(3T)$) restores the target probability $\ge 1 - \delta/T$ without changing the
     asymptotic sample-size orders.

3. **Extra `1 / ℓ` scaling factor in literal Eq. `eq:tg` and Algorithm 2**
   (`Sec4_Hessian_Aware.tex:16, 34`, `arXiv:2510.10945`):
   - *Source statement*: Eq. `eq:tg` and line 4 of Algorithm 2 (`alg:alg2`) place an explicit
     factor $\frac{1}{\ell}$ in front of the sum defining $\tilde{g}(x_t)$, whereas Lemma
     `lem:tg_prop` (`Sec4_Hessian_Aware.tex:53`) and its proof (`appendix.tex:140`) omit
     $\frac{1}{\ell}$ because the sketching columns $s_t^{(i)}$ are already normalized by
     $1/\sqrt{\ell}$ (as in Eq. `eq:g`).
   - *Discrepancy*: With the extra $1/\ell$ factor retained, for $d = 1$, $\ell = 2$,
     $A = H = 1$, $\sigma = 0$, $\alpha = 1$, $\phi(x) = f(x) = \frac{1}{2} x_0^2$,
     $S = [1/\sqrt{2},\, 1/\sqrt{2}]$, and $x = (1)$, the literal formula evaluates to $1/2$,
     whereas $H^{-1/2} S S^\top H^{-1/2} \nabla \phi(x) = 1$.
   - *Formal counterexample*: `Papers.arxiv_2510_10945.counterexample_eq_tg_literal`.
   - *Repair*: Defining `hessianZoGradEst` without the spurious $1/\ell$ factor matches Eq. `eq:g`,
     `appendix.tex:140`, and all downstream results in Section 4
     (`hessianZoGradEst_eq_of_isConvexQuadratic`, `thm_main1`, `cor_main1_high_prob`).

4. **Missing factor `3` in the Gaussian column-norm bound of Theorem `thm:trace`**
   (`Sec6_Trace_Estimation.tex:42`, `appendix.tex:511`, `arXiv:2510.10945`):
   - *Source statement*: Theorem `thm:trace` claims that with probability at least $1 - \delta$,
     a $d \times \ell$ Gaussian sketching matrix satisfies
     $\sum_{i=1}^\ell \|s_t^{(i)}\|^3 \le \left(2d + \log\frac{\ell}{\delta}\right)^{3/2} \ell^{-1/2}$
     (while `appendix.tex:507` writes $\|s_t^{(i)}\|^2 \le (2d + 3\log(1/\delta))/\ell$ before
     dropping the factor $3$ on line 511).
   - *Discrepancy*: For $d = 1$, $\ell = 1$, and $\delta = e^{-10} \in (0, 1/2)$,
     $2d + \log(\ell/\delta) = 12$, yet for $Z \sim \mathcal{N}(0, 1)$ we have
     $\mathbb{P}(|Z|^3 > 12^{3/2}) = \mathbb{P}(|Z| > \sqrt{12}) > e^{-10} = \delta$.
   - *Formal counterexample*: `Papers.arxiv_2510_10945.counterexample_thm_trace_gaussian_col_norm`.
   - *Repair*: Retaining the factor $3$ from the Laurent–Massart $\chi^2_d$ tail bound
     (`appendix.tex:507`) gives the valid bound
     $\sum_{i=1}^\ell \|s_t^{(i)}\|^3 \le \left(2d + 3\log\frac{\ell}{\delta}\right)^{3/2} \ell^{-1/2}$
     with probability at least $1 - \delta$ (`gaussian_sum_colVec_norm_cube_high_prob`), combined
     with the trace-estimation event via a union bound in `thm_trace_gaussian` and
     `thm_trace_gaussian_two_delta`.

## Source & Attribution

- **Title**: *A Unified Zeroth-Order Optimization Framework via Oblivious Randomized Sketching*
- **Author(s)**: Haishan Ye, Xiangyu Chang, Xi Chen
- **Copyright**: Copyright © 2025 Haishan Ye, Xiangyu Chang, Xi Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10945 (`arXiv:2510.10945v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Complete mathematical coverage**: Every compiled mathematical assumption, definition, algorithm,
  lemma, theorem, and corollary across Sections 2–6 and the Appendix (`appendix.tex`) is formalized
  and proved under standard Lean axioms. Section 7 (`Sec7_Experiment.tex`) contains numerical plots
  and synthetic/logistic-regression benchmarks rather than mathematical theorems and carries no
  theorem obligations.
- **Minor local discrepancies repaired (`## Formalization Notes`)**: Four local discrepancies in the source
  preprint — the spurious factor $1/4$ in Eq. `eq:sta`, the omitted union-bound factor in Lemma
  `lem:ske` (and downstream one-step events), the extra $1/\ell$ factor in Eq. `eq:tg` / Algorithm
  2, and the dropped factor $3$ in the Gaussian column-norm bound of Theorem `thm:trace` — are each
  documented in `## Formalization Notes` with machine-checked counterexamples in
  `CounterexamplesAndWitnesses.lean` and sharp repaired proofs.

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2510_10945/Defs.lean` | Sec. 2–6 definitions & algorithms | `IsConvexQuadratic`, `IsBoundedNoise`, `HasHessianLipschitz`, `zoGradEst`, `zoGradIter`, `hessianZoGradEst`, `hessianZoGradEstLiteral`, `hessianZoIter`, `IsObliviousSketch`, `zoTraceEst`, `walshHadamard`, `isHadamard_walshHadamard` |
| `Papers/arxiv_2510_10945/MatrixAndConvexLemmas.lean` | Appendix "Other Useful Lemmas" (`lem:mu`, `eq:tr_F`, `eq:rho`, `lem:bound_S_F_norm`, `lem:dd`) & cubic Taylor (`eq:mL`) | `strongConvex_upper_grad_diff`, `sub_min_le_norm_grad_sq_div`, `frobNormSq_sqrt_eq_trace`, `opNorm_sqrt_sq_eq`, `norm_inv_sqrt_grad_sq_ge`, `sketch_frobNormSq_high_prob`, `frobNormSq_eq_dim_of_entry_sq`, `linear_contraction_shift`, `cubic_taylor_bound_of_hessianLipschitz`, `hessianMatrix_bounds_of_strongConvex_smooth` |
| `Papers/arxiv_2510_10945/ConvexQuadratic.lean` | Sec. 2–3 (`lem:g_prop`, `eq:sta`, `lemma:bound_phi`, `lem:ske`, `thm:main`, `cor:main`) | `zoGradEst_eq_of_isConvexQuadratic`, `opNorm_sketch_posSemidef_high_prob`, `quadratic_one_step_bound`, `lem_ske_union_bound`, `lem_ske_half_delta`, `thm_main`, `thm_main_two_delta`, `cor_main_high_prob`, `cor_main_complexity_bounds` |
| `Papers/arxiv_2510_10945/HessianAware.lean` | Sec. 4 (`lem:tg_prop`, `thm:main1`, `cor:main1`) | `hessianZoGradEst_eq_of_isConvexQuadratic`, `hessianZo_one_step_bound`, `thm_main1`, `thm_main1_two_delta`, `cor_main1_high_prob`, `cor_main1_complexity_bounds` |
| `Papers/arxiv_2510_10945/SmoothStronglyConvex.lean` | Sec. 5 (`lem:g_prop1`, `lemma:th_part1`, `lemma:th_part2`, `thm:main2`, `cor:main2`) | `zoGradEst_eq_of_hessianLipschitz`, `lemma_th_part1`, `lemma_th_part2`, `thm_main2`, `cor_main2_high_prob`, `cor_main2_complexity_bounds` |
| `Papers/arxiv_2510_10945/TraceEstimation.lean` | Appendix (`lem:trace` Gaussian/Rademacher, `lem:trace1`) & Sec. 6 (`thm:trace` Gaussian/Rademacher) | `lem_trace_gaussian`, `lem_trace_rademacher`, `lem_trace1_subgaussian`, `zoTraceEst_deterministic_bound`, `gaussian_sum_colVec_norm_cube_high_prob`, `thm_trace_gaussian`, `thm_trace_gaussian_two_delta`, `thm_trace_rademacher` |
| `Papers/arxiv_2510_10945/SrhtTraceEstimation.lean` | Appendix (`lem:trace` SRHT) & Sec. 6 (`thm:trace` SRHT) | `srhtVec`, `srhtSketchMat`, `srhtSignMeasure`, `srhtIdxMeasure`, `srhtMeasure`, `norm_srhtVec_sq`, `avg_matrixEnergyNormSq_srhtVec`, `lem_trace_srht`, `thm_trace_srht` |
| `Papers/arxiv_2510_10945/CounterexamplesAndWitnesses.lean` | Formalization notes counterexamples & non-vacuity witnesses | `counterexample_eq_sta`, `counterexample_lem_ske_union_bound`, `counterexample_eq_tg_literal`, `counterexample_thm_trace_gaussian_col_norm`, `witness_quadratic_and_hessian_aware`, `witness_smooth_strongly_convex_hessian_lipschitz` |
| `Papers/arxiv_2510_10945.lean` | Top-level paper export | Re-exports all eight modules |
