# Existence Result for Difference Equations on Non-Uniform Grids via Upper and Lower Solution Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms) of the paper *Existence Result for Difference Equations on Non-Uniform Grids via Upper and Lower Solution Method* (`arXiv:2508.04706v1`).

## Source & Attribution

- **Title**: *Existence Result for Difference Equations on Non-Uniform Grids via Upper and Lower Solution Method*
- **Author(s)**: Shalmali Bandyopadhyay, Kimser Lor (spelled Kimsear Lor in the LaTeX source)
- **Copyright**: Copyright © 2025 Shalmali Bandyopadhyay, Kimser Lor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.04706 (`arXiv:2508.04706v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled mathematical definitions, lemmas, propositions, corollaries, and theorems in `FirstDraft.tex` (`arXiv:2508.04706v1`, lines 1–826 up to `\end{document}`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using Brouwer's fixed point theorem from `TauCeti`.

The paper establishes existence of solutions to the discrete second-order mixed boundary value problem on a non-uniform grid $t_0 < t_1 < \cdots < t_{n+2}$:

$$
\begin{cases}
u^{\Delta\Delta}(t_{i-1}) + f(t_i, u(t_i), u^\Delta(t_{i-1})) = 0, & i \in \{1, \ldots, n+1\}, \\
u^\Delta(t_0) = 0, \\
u(t_{n+2}) = g(t_{n+2}),
\end{cases}
$$

between ordered lower and upper solutions $\alpha \le \beta$, under continuity of $f(t_i, \cdot, \cdot)$ on $\mathbb{R}^2$ (condition `(A1)`), non-increasing monotonicity of $f(t_i, x, \cdot)$ (condition `(A2)`), and nonnegativity of $g$ (condition `(A3)`).

Three intermediate auxiliary statements in `arXiv:2508.04706v1` require mild additional or adjusted hypotheses to hold in full generality (Section 2, Corollary 2.7; Section 2, Corollary 2.11; and Section 3.2, Lemmas 3.2–3.3). Each is accompanied by explicit Lean counterexamples on genuine non-uniform grid carriers and proved in sharp repaired form (see [Formalization Notes](#formalization-notes)). The main existence theorem (`Papers.arxiv_2508_04706.exists_solution_between`) holds as stated and is verified on a concrete non-degenerate non-uniform grid witness (`Papers.arxiv_2508_04706.intended_domain_joint_witness`).

## Formalization Notes

All references below refer to the compiled LaTeX source `FirstDraft.tex` (strictly before `\end{document}` at line 826) of `arXiv:2508.04706v1`. Downstream results in the paper do not rely on the unadjusted intermediate statements and are proved in full using the sharp repaired forms below.

1. **Unshifted Solution Transfer in Solution Decomposition (`FirstDraft.tex:245-250`, Section 2, Corollary 2.7, `arXiv:2508.04706v1`)**:
   - *Observation*: Corollary 2.7 states that if $v \in E_0$ satisfies the difference equation of Eq. (1.1), then $u = v + w_p \in E$ is a solution of Eq. (1.1), noting that $v^{\Delta\Delta} = u^{\Delta\Delta}$. While $v^{\Delta\Delta} = u^{\Delta\Delta}$ and $v^\Delta = u^\Delta$ hold because $w_p(t_k) = g(t_{n+2})$ is constant, the point evaluation in the nonlinearity shifts to $u(t_i) = v(t_i) + g(t_{n+2})$. When $f$ depends nontrivially on its second argument and $g(t_{n+2}) \ne 0$, $u = v + w_p$ need not satisfy Eq. (1.1).
   - *Counterexamples*: `Papers.arxiv_2508_04706.not_corollary_2_7_unshifted` (on `quadraticTimeGrid 0` with $t = (0, 1, 4)$, $h_0 = 1 \ne 3 = h_1$, $f(t, x, y) = x^2 + x$, $g \equiv 1$, and $v \equiv 0 \in E_0$, where no $u \in E$ solves Eq. (1.1)) and `Papers.arxiv_2508_04706.not_corollary_2_7_unshifted_with_bounds` (on the 4-node non-uniform grid `quadraticTimeGrid 1` with $n = 1$, $t = (0, 1, 4, 9)$, $h_0 = 1 \ne 3 = h_1$, $f(t, x, y) = -x - y$ strictly antitone in $y$, $g \equiv 1 > 0$, and ordered lower and upper solutions $\alpha \equiv 0 \le 1 \equiv \beta$).
   - *Sharp repaired statements*: `Papers.arxiv_2508_04706.mem_affineSpace_isSolution_iff_shifted` (exact equivalence with the $g(t_{n+2})$-shifted difference equation) and `Papers.arxiv_2508_04706.isSolution_add_particularSol_of_shift_invariant` (unshifted transfer when $f$ is invariant under translation by $g(t_{n+2})$ in its second variable).

2. **Nonemptiness Radius Condition for Closed Balls in $E$ (`FirstDraft.tex:279-282`, Section 2, Corollary 2.11, `arXiv:2508.04706v1`)**:
   - *Observation*: Corollary 2.11 considers $\overline{B_r} = \{u \in E : \|u\|_\infty \le r\}$ for an arbitrary $r > 0$ and concludes that any continuous map $T : E \to E$ satisfying $T(\overline{B_r}) \subseteq \overline{B_r}$ has a fixed point in $\overline{B_r}$. However, every $u \in E$ satisfies $u(t_{n+2}) = g(t_{n+2})$ and hence $\|u\|_\infty \ge |g(t_{n+2})|$. Whenever $0 < r < |g(t_{n+2})|$, the set $\overline{B_r}$ is empty, so $T(\overline{B_r}) \subseteq \overline{B_r}$ holds vacuously while $T$ has no fixed point in $\overline{B_r}$.
   - *Counterexamples*: `Papers.arxiv_2508_04706.not_cor_Brouwer_without_nonempty` and `Papers.arxiv_2508_04706.not_cor_Brouwer_without_nonempty_of_pos_dim` (on `quadraticTimeGrid 1` with $n = 1$, $\dim E_0 = 2$, $h_0 = 1 \ne 3 = h_1$, $g \equiv 2 > 0$, $r = 1 > 0$, and $T = \mathrm{id}$).
   - *Sharp repaired statements*: `Papers.arxiv_2508_04706.exists_isFixedPt_closedBall_affineSpace` and `Papers.arxiv_2508_04706.exists_isFixedPt_closedBall_subtype_affineSpace` (adding $|g(t_{n+2})| \le r$, ensuring $w_p \in \overline{B_r} \cap E$ so $\overline{B_r} \cap E$ is nonempty, compact, and convex; in the subsequent ball-invariance proposition, $r \ge g(t_{n+2}) + M(t_{n+2} - t_0)^2$ with $g \ge 0$ satisfies this condition).

3. **Auxiliary vs. Original Problem Hypothesis in Summation Formulas (`FirstDraft.tex:470-477` and `521-527`, Section 3.2, Lemmas 3.2–3.3, `arXiv:2508.04706v1`)**:
   - *Observation*: Both lemmas state summation formulas involving the modified nonlinearity $\widetilde{f}$ under the hypothesis that $u$ satisfies the original problem Eq. (1.1) rather than the auxiliary problem Eq. (3.3) (even though the proof of Lemma 3.2 substitutes $u^{\Delta\Delta}(t_{i-1}) = -\widetilde{f}(t_i, u(t_i), u^\Delta(t_{i-1}))$ from Eq. (3.3) and line 591 applies Lemma 3.3 to solutions of Eq. (3.3)). When $u$ solves Eq. (1.1) and leaves the interval $[\alpha, \beta]$, $\widetilde{f}$ differs from $f$ and both identities fail.
   - *Counterexamples*: `Papers.arxiv_2508_04706.not_lem_delta_formula_mainProblem`, `Papers.arxiv_2508_04706.not_lem_delta_formula_mainProblem_nonuniform`, `Papers.arxiv_2508_04706.not_lem_solution_formula_mainProblem`, and `Papers.arxiv_2508_04706.not_lem_solution_formula_mainProblem_nonuniform` (on `quadraticTimeGrid 0` with $h_0 = 1 \ne 3 = h_1$, $f(t, x, y) = \frac{1}{3}(x - 1)(x - 2) - y$ strictly antitone in $y$, $g \equiv 1 > 0$, $\alpha \equiv 1$, $\beta \equiv 2$, and $u = (3, 3, 1)$), as well as positive-dimension 4-node non-uniform grid counterexamples `Papers.arxiv_2508_04706.not_lem_delta_formula_mainProblem_of_pos_dim` and `Papers.arxiv_2508_04706.not_lem_solution_formula_mainProblem_of_pos_dim` (on `quadraticTimeGrid 1` with $n = 1$, $h_0 = 1, h_1 = 3, h_2 = 5$, and $u = (3, 3, 2, 1)$).
   - *Sharp repaired statements*: `Papers.arxiv_2508_04706.deltaDeriv_eq_of_isAuxSolution` and `Papers.arxiv_2508_04706.eq_solutionOp_of_isAuxSolution` (assuming `IsAuxSolution grid f g α β u`).

4. **Argument-Slot Transposition in Condition `(A1)` (`FirstDraft.tex:104`, Section 1, `arXiv:2508.04706v1`)**:
   - In `FirstDraft.tex:104`, the prose statement of `(A1)` transposes the variable slots ("$f(t_i, \cdot, \cdot)$ is continuous on $\{t_1, \ldots, t_{n+1}\}$ ...; $f(\cdot, x, y)$ is continuous on $\mathbb{R}^2$"), meaning continuity of $f(t_i, \cdot, \cdot)$ on $\mathbb{R}^2$ at each grid node $t_i \in \mathbb{T}$ alongside discrete continuity on $\mathbb{T}$ (which holds automatically on any finite grid and is proved equivalent to joint continuity on $\mathbb{T} \times \mathbb{R}^2$ in `Papers.arxiv_2508_04706.TimeGrid.continuousOnGrid_iff_continuous_prod`).

5. **Post-`\end{document}` Draft Material (`FirstDraft.tex:828-860`, `arXiv:2508.04706v1`)**:
   - Lines 828–860 of `FirstDraft.tex` appear after `\end{document}` (line 826) and are not part of the compiled document; in particular, the uncompiled draft text on lines 844–846 notes that $\beta(t_i) = 1.2 - 0.1 t_i$ does not satisfy the classical upper-solution inequality of Definition 1.7.

## Module Structure & Source Mapping

| Source Section / Item (`arXiv:2508.04706v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Umbrella export | [arxiv_2508_04706.lean](Papers/arxiv_2508_04706/) | Re-exports all six modules |
| Sec. 1: Non-uniform grid & step sizes (Definitions 1.1–1.2) | [GridCalculus.lean](Papers/arxiv_2508_04706/GridCalculus.lean) | `TimeGrid`, `TimeGrid.stepSize`, `TimeGrid.exists_stepSize_bounds`, `TimeGrid.sum_stepSize` |
| Sec. 1: First & second delta derivatives (Definitions 1.3–1.4) | [GridCalculus.lean](Papers/arxiv_2508_04706/GridCalculus.lean) | `deltaDeriv`, `secondDeltaDeriv`, `continuous_deltaDeriv` |
| Sec. 1 & 4: Discrete maximum principle & BVP predicates (Eq. (1.1), Definitions 1.5–1.7, Eq. (4.2)) | [GridCalculus.lean](Papers/arxiv_2508_04706/GridCalculus.lean) | `secondDeltaDeriv_nonpos_of_isMax`, `exists_interior_max_of_boundary_le`, `IsSolution`, `IsLowerSolution`, `IsUpperSolution`, `const_isLowerSolution`, `const_isUpperSolution` |
| Sec. 2: Function spaces $E_0, E$, particular solution $w_p$, decomposition (Definitions 2.1–2.2, 2.4; Proposition 2.3; Lemma 2.5; Theorem 2.6) | [FunctionSpaces.lean](Papers/arxiv_2508_04706/FunctionSpaces.lean) | `particularSol`, `homogeneousSpace`, `norm_homogeneousSpace_eq_sup`, `homogeneousSpaceEquiv`, `finrank_homogeneousSpace`, `affineSpace`, `affineSpaceEquiv`, `existsUnique_decomp_affineSpace` |
| Sec. 2: Corollary 2.7 counterexamples & shifted equivalence | [FunctionSpaces.lean](Papers/arxiv_2508_04706/FunctionSpaces.lean) | `not_corollary_2_7_unshifted`, `not_corollary_2_7_unshifted_with_bounds`, `mem_affineSpace_isSolution_iff_shifted`, `isSolution_add_particularSol_of_shift_invariant` |
| Sec. 2: Brouwer's theorem (Theorem 2.9), 1D claim, Corollary 2.11 counterexamples & repair | [FunctionSpaces.lean](Papers/arxiv_2508_04706/FunctionSpaces.lean) | `brouwer_fixed_point`, `exists_isFixedPt_unitInterval`, `not_cor_Brouwer_without_nonempty`, `not_cor_Brouwer_without_nonempty_of_pos_dim`, `exists_isFixedPt_closedBall_affineSpace`, `exists_isFixedPt_closedBall_subtype_affineSpace` |
| Sec. 3.1: Modified nonlinearity $\widetilde{f}$, $\sigma$, continuity & bound, auxiliary BVP (Eqs. (3.1)–(3.3), Proposition 3.1) | [AuxiliaryNonlinearity.lean](Papers/arxiv_2508_04706/AuxiliaryNonlinearity.lean) | `sigma`, `tildeF`, `tildeF_eq_clamp`, `continuous_tildeF`, `continuous_tildeF_prod`, `exists_bound_tildeF`, `IsAuxSolution`, `isAuxSolution_iff_isSolution_of_between` |
| Sec. 3.2–3.3: Solution operator $T$ (Eq. (3.12)), Lemmas 3.2–3.3 counterexamples & repairs, continuity & bound (Lemma 3.4) | [SolutionOperator.lean](Papers/arxiv_2508_04706/SolutionOperator.lean) | `innerAuxSum`, `solutionOp`, `not_lem_delta_formula_mainProblem`, `not_lem_delta_formula_mainProblem_nonuniform`, `not_lem_delta_formula_mainProblem_of_pos_dim`, `not_lem_solution_formula_mainProblem`, `not_lem_solution_formula_mainProblem_nonuniform`, `not_lem_solution_formula_mainProblem_of_pos_dim`, `deltaDeriv_eq_of_isAuxSolution`, `eq_solutionOp_of_isAuxSolution`, `isAuxSolution_iff_isFixedPt_solutionOp`, `continuous_solutionOp`, `abs_solutionOp_le` |
| Sec. 3.1–3.3: Re-export umbrella for auxiliary nonlinearity & operator | [AuxiliaryOperator.lean](Papers/arxiv_2508_04706/AuxiliaryOperator.lean) | Re-exports [AuxiliaryNonlinearity.lean](Papers/arxiv_2508_04706/AuxiliaryNonlinearity.lean) and [SolutionOperator.lean](Papers/arxiv_2508_04706/SolutionOperator.lean) |
| Sec. 3.3 & 4: Ball invariance (Proposition 3.5), auxiliary existence, and bound verification (Section 4) | [Existence.lean](Papers/arxiv_2508_04706/Existence.lean) | `solutionOp_mem_affineSpace`, `continuous_solutionOp_affineSpace`, `mapsTo_solutionOp_closedBall`, `exists_isAuxSolution`, `le_upperSolution_of_isAuxSolution`, `lowerSolution_le_of_isAuxSolution`, `between_of_isAuxSolution` |
| Sec. 1 & 4: Main existence theorem (Theorem 1.8) & non-vacuity witnesses | [Existence.lean](Papers/arxiv_2508_04706/Existence.lean) | `exists_solution_between`, `sampleNonUniformGrid`, `sampleNonlinearity`, `sampleBoundary`, `sampleLower_isLowerSolution`, `sampleUpper_isUpperSolution`, `intended_domain_joint_witness` |
