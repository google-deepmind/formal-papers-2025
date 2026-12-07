# A Factorisation-Based Regularised Interior Point Method Using the Augmented System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A factorisation-based regularised interior point method using the augmented system*
- **Author(s)**: Filippo Zanetti, Jacek Gondzio
- **Copyright**: Copyright © 2025 Filippo Zanetti, Jacek Gondzio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.04370 (`arXiv:2508.04370v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical formulations, Newton-system block reductions, primal–dual
regularisation and quasi-definiteness theory, pivoting and sparse backward-error guarantees, and
complexity and benchmark evaluation laws of Zanetti and Gondzio (`arXiv:2508.04370v1`) in Lean 4,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
external axiom assumptions and zero `sorry`s.

All mathematical definitions, algebraic identities, propositions, and analytical bounds across
Sections 1–5 of `arXiv:2508.04370v1` are formalized on canonical `Matrix`, `Finset`, `WithBot ℝ`,
`WithTop ℝ`, and `ℝ` carriers under `namespace Papers.arxiv_2508_04370`. Empirical software and
hardware descriptions—such as C++11 multi-threaded task scheduling, Metis nested-dissection
heuristics, cache-line array storage layouts, OpenBLAS kernel invocation, and wall-clock benchmark
tables on external Netlib, PyPSA-Eur, and Mittelmann problem files—are implementation reporting
outside formal theorem scope; their mathematical counterparts (blocked frontal `LDLᵀ` updates,
dense-column clique fill-in versus augmented-system sparsity, modified 5-branch Bunch–Kaufman
pivoting, Arioli–Demmel–Duff componentwise backward-error equivalence, corrector effort balancing,
log-log power-law crossovers, shifted geometric mean properties, and multi-phase Amdahl speedups)
are formalized in full.

## Module Mapping

| Source section (`arXiv:2508.04370v1`) | Lean module | Mathematical contents |
| :--- | :--- | :--- |
| Section 1.1 & Section 2 (LP formulation, Equations (1)–(2)) | `Papers/arxiv_2508_04370/Formulation.lean` | Internal boxed primal–dual LP objectives, residuals, weak duality, complementary slackness, active bound sets $\mathcal{L}, \mathcal{U}$, and no-free-variables cardinality guard |
| Section 2 (User LP formulation, Equation (3)) & Subsection 2.1 (Sign recovery) | `Papers/arxiv_2508_04370/SlackConversion.lean` | User mixed-LP slack augmentation with extended `±∞` structural variable bounds (`WithBot ℝ`, `WithTop ℝ`), active-bound equivalence preserving the primal objective, and `≤`/`≥` slack and multiplier sign recovery |
| Subsection 2.1 (Scaled user LP, Equation (4)) & Subsection 3.1 (Termination) | `Papers/arxiv_2508_04370/Scaling.lean` | Curtis–Reid positive diagonal scaling on user (extended-bound `scaleBoundBot`/`scaleBoundTop`) and internal LPs, commutation with slack conversion, primal–dual unscaling equivalences, objective/gap/complementarity invariance, uniform objective/RHS scaling of $\mu$ vs. relative gap, unscaled residual identities $(R^{-1} r_1, C r_2, C r_3, C^{-1} r_4)$, and scaled vs. unscaled $\ell_\infty$ stopping criteria |
| Section 3 (Interior point method, Equations (5)–(7)) & Subsection 4.2 | `Papers/arxiv_2508_04370/InteriorPoint.lean` | Complementarity $\mu$, infinite-bound residual masking, $(5n+m)\times(5n+m)$ unreduced Newton system, bidirectional reductions to the augmented system and normal equations, unique solvability under full row rank, and full-row-rank `[I_m \| e]` arrow-matrix fill-in vs. augmented-system sparsity (`m ≥ 6`) |
| Section 3 (Predictor–corrector) & Subsection 3.2 (Regularisation, Equation (8)) | `Papers/arxiv_2508_04370/Regularisation.lean` | Predictor–corrector superposition, $(1 - \alpha)$ feasibility residual contraction, primal–dual static/dynamic diagonal regularisation with unconditional quasi-definiteness and Haynsworth inertia $(m, n, 0)$, and strictly infeasible predictor–corrector and end-to-end IPM witnesses |
| Subsection 4.6 (Assumptions 1–2, Propositions 1–3) | `Papers/arxiv_2508_04370/QuasiDefinite.lean` | Symmetric quasi-definite $2\times 2$ block matrices, Haynsworth inertia, preservation of quasi-definiteness under negative and positive pivot elimination, perturbed-pivot quadratic identities, blow-up as $\tilde{p} \to 0^-$, sign-flip indefiniteness spread, and sharp strict (`<`) and non-strict (`≤`) diagonal-sign regularisation bounds with coupled non-diagonal witnesses |
| Subsections 4.1, 4.4, 4.5 (Pivoting and regularisation) & 4.7 (Cost of solves) | `Papers/arxiv_2508_04370/Factorisation.lean` | 3-stage `LDLᵀ` solve, $3\times 3$ blocked frontal Schur reconstruction, modified 5-branch Bunch–Kaufman pivoting with computed off-diagonal maxima and branch-wired multiplier, perturbation, and $2\times 2$ pivot `det < 0` nonsingularity guarantees, iterative refinement recurrences, Arioli–Demmel–Duff / Oettli–Prager sparse backward-error equivalence with `vecInfNorm`-safeguarded denominators, and corrector count bounds |
| Section 5 (Results) | `Papers/arxiv_2508_04370/Benchmarks.lean` | Log-log power-law crossovers and PyPSA scaling exponents, shifted geometric mean $G^\sigma$ (radical = $\exp$–$\log$, shifted AM–GM, virtual-best dominance), and multi-phase Amdahl parallel speedups |

## Formalization Notes

1. **Subsection 4.6, Proposition 3 (`main.tex:551–566`, `arXiv:2508.04370v1`) — Strict vs. non-strict diagonal-sign regularisation threshold**:
   - **Compiled statement vs. proof**: Under Assumption 1 (`p < 0`, `M₁₁ ≺ 0`, `M₂₂ ≻ 0`), Proposition 3 states the non-strict bound $|p| \ge \max_j (\mathbf{q}_1)_j^2 / -(M_{11})_{jj}$ and concludes that all diagonal entries of the Schur complement after eliminating pivot $p$ maintain their strict negative/positive signs. In the proof (`main.tex:563–565`), the required condition is written as the strict inequality $(M_{11})_{jj} + |p|^{-1} (\mathbf{q}_1)_j^2 < 0$ for all $j$, which rearranges to the strict threshold $|p| > \max_j (\mathbf{q}_1)_j^2 / -(M_{11})_{jj}$.
   - **Boundary behavior**: At exact equality $|p| = \max_j (\mathbf{q}_1)_j^2 / -(M_{11})_{jj}$, any index $j$ attaining the maximum gives updated $(1,1)$ Schur diagonal entry $(M_{11})_{jj} - p^{-1} (\mathbf{q}_1)_j^2 = 0$ rather than $< 0$.
   - **Formalization (`Papers/arxiv_2508_04370/QuasiDefinite.lean`)**:
     - `Papers.arxiv_2508_04370.prop_regularise_boundary_counterexample`: explicit $5 \times 5$ stage matrix on `Unit ⊕ (Fin 2 ⊕ Fin 2)` with coupled non-diagonal symmetric definite blocks $M_{11} \prec 0$, $M_{22} \succ 0$, invertible coupling $M_{21}$, nonzero $\mathbf{q}_1, \mathbf{q}_2$, and an unperturbed $\bar{p} < p < 0$ satisfying Assumption 2 (`IsNegDefLeadBlock pBar q₁ M₁₁`), where $|p| = \text{pivotRegMax}\,\mathbf{q}_1\,M_{11} = 1/2$ yields `schurBlock11 p q₁ M₁₁ 0 0 = 0`.
     - `Papers.arxiv_2508_04370.schur_diag_strict_signs_iff` and `Papers.arxiv_2508_04370.pivotSchurComplement_diag_strict_signs_iff`: sharp characterizations proving that all $(1,1)$ Schur diagonal entries are $< 0$ and all $(2,2)$ Schur diagonal entries are $> 0$ if and only if the strict bound `pivotRegMax q₁ M₁₁ < |p|` holds (over arbitrary finite `n₁`, including empty types where `pivotRegMax` evaluates to `0`).
     - `Papers.arxiv_2508_04370.schur_diag_nonpos_iff_le_pivotRegMax` and `Papers.arxiv_2508_04370.pivotSchurComplement_diag_nonpos_pos_iff`: prove that the stated non-strict bound `pivotRegMax q₁ M₁₁ ≤ |p|` holds if and only if all $(1,1)$ Schur diagonal entries are $\le 0$ (and all $(2,2)$ Schur diagonal entries are $> 0$).

2. **Subsection 4.6, Assumption 2 & Proposition 2 (`main.tex:506, 517, 522–543`, `arXiv:2508.04370v1`) — Nonzero vector condition (`(α, x) ≠ (0, 0)` / `x ≠ 0`)**:
   - **Compiled statement**: Assumption 2 and Proposition 2 write strict `< 0` inequalities for the homogeneous quadratic forms of `negPivotLeadBlock p q₁ M₁₁` and the perturbed Schur lead block for all $(\alpha, \mathbf{x})$ or $\mathbf{x}$, following the standard definiteness convention where the zero vector evaluates to $0$.
   - **Formalization (`Papers/arxiv_2508_04370/QuasiDefinite.lean`)**:
     - `Papers.arxiv_2508_04370.isNegDefLeadBlock_iff_quadForm` establishes strict negative definiteness on `(α ≠ 0 ∨ x ≠ 0)` matching `Matrix.PosDef` of `-negPivotLeadBlock p q₁ M₁₁`.
     - `Papers.arxiv_2508_04370.perturbed_pivot_quadForm_lt_zero_iff` and `Papers.arxiv_2508_04370.perturbed_pivot_bound_and_coeff_neg` establish the strict `< 0` inequality on the intended domain `x ≠ 0`.
     - `Papers.arxiv_2508_04370.perturbed_pivot_quadForm_nonpos` proves the unconditional non-strict `≤ 0` bound for all `x`, and `Papers.arxiv_2508_04370.perturbed_pivot_zero_vec_counterexample` witnesses vanishing at `x = 0`.
