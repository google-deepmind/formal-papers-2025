# Formalization of *Momentum-based Accelerated Algorithm for Distributed Optimization under Sector-Bound Nonlinearity* (`arXiv:2506.22855v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammadreza Doostmohammadian and Hamid R. Rabiee, *Momentum-based Accelerated Algorithm for Distributed Optimization under Sector-Bound Nonlinearity* (`arXiv:2506.22855v1`, `elsarticle_MomentOpt_rev1.tex`).

## Scope

All modules are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Because Theorem 1 of `arXiv:2506.22855v1` does not hold as stated under Assumptions 1–3, this formalization proves all sound definitions, standing assumptions, Lemma 1, Figure 1, amended versions of Lemmas 2–4, and Section 4.1/4.3 analytical results, while formally disproving the literal statements of Theorem 1 and Lemmas 2–4 (and the upper linear bound in Eq. (42)) via explicit counterexample theorems proved under standard Lean axioms. Remarks strictly dependent on the refuted Theorem 1 parameter bounds (Remarks 2–3) are omitted rather than wrapped conditionally; Section 4 numerical simulation plots (SVM, linear regression, MNIST logistic regression) and Section 5 prose conclusions carry no additional formal theorem claims.

## Formalization Notes

Notes on statement discrepancies encountered when formalizing `elsarticle_MomentOpt_rev1.tex` (`arXiv:2506.22855v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 1 (`elsarticle_MomentOpt_rev1.tex:397-399`, `arXiv:2506.22855v1`)

- **Compiled claim**: Under Assumptions 1–3 and parameter conditions $\beta \le 1 - \sqrt{\alpha\zeta / \lvert\operatorname{Re}\{\lambda_2\}\rvert}$ and $\alpha \le \lvert\operatorname{Re}\{\lambda_2\}\rvert(1-\beta)^2 / \zeta$ (Eqs. (34)–(35), with $\lambda_2$ the largest nonzero eigenvalue of $A_g$), the linearized system matrix $A_g$ in Eq. (19) has $m$ zero eigenvalues for all $t > 0$ with all remaining eigenvalues in the open left half-plane, and the HBNP-GT dynamics in Eqs. (7)–(8) (compact form Eq. (18)) converges to the global optimum $[\mathbf{x}^*; \mathbf{0}_{nm}]$.
- **Note**: The theorem does not hold under Assumptions 1–3, in three independent respects:
  1. *Sector-bound instability* (`Papers.arxiv_2506_22855.theorem1_refuted_sectorBound`): On the 3-node undirected cycle `undirectedCycle3` (`AssumpNet`) with non-convex quadratic costs $f_0(x) = -5x^2$, $f_1(x) = f_2(x) = 3x^2$ (`AssumpNonconv 6`, unique global minimum at $x^* = 0$), odd monotone $[1/100, 2]$-sector-bound channel mapping `gK3`, and $\alpha = 1/100$, $\beta = 0$, the linearization at `xEvalK3 = (1, 199/100, 199/100)` yields channel gains `ξK3 = (1/100, 1, 1)`. The parameter inequalities hold simultaneously with respect to $\lvert\operatorname{Re}\{\lambda_2(A_g)\}\rvert$, $\lvert\operatorname{Re}\{\lambda_2(\overline{W})\}\rvert = 3$, and $\lvert\operatorname{Re}\{\lambda_2(\overline{W}_g)\}\rvert = 51/50$, yet `AgK3` has a positive real eigenvalue $\lambda_2 > 3/50 > 0$.
  2. *Linear-channel instability* (`Papers.arxiv_2506_22855.theorem1_refuted_linearChannel`): Even with purely linear channels $g = \mathrm{id}$ on the 3-node undirected path `WPath3` (`AssumpNet`) and quadratic costs $f_0(x) = -50x^2$, $f_1(x) = f_2(x) = (51/2)x^2$ (`AssumpNonconv 51`, unique global minimum at $x^* = 0$), `AgPath3 (19/1000)` already has a right-half-plane eigenvalue while satisfying $\alpha = 19/1000 \le 1/51$ (for $\lvert\lambda_2(\overline{W})\rvert = 1$), and `AgPath3 (19/500)` has a real eigenvalue $\lambda_2 > 97/50 > 0$ while satisfying the Theorem 1 bounds relative to $\lambda_2$ itself.
  3. *Non-convergence under Algorithm 1 initialization $\mathbf{z}(0) = \mathbf{0}$* (`Papers.arxiv_2506_22855.theorem1_refuted_convergence_zeroInit`): On the 2-node complete graph `WTwo` with strongly convex identical costs $f_i(x) = \frac{1}{2}(x - 1)^2$ (`AssumpNonconv 1`, unique global minimum at $x^* = 1$), linear channel $g = \mathrm{id}$, $\alpha = 1/2$, and $\beta = 0$, the matrix `AgTwo` has one zero eigenvalue and all remaining eigenvalues in the open left half-plane with $\lambda_2 = -1/2$ satisfying the Theorem 1 step-size bounds. Nevertheless, initialized at $\mathbf{x}(0) = \mathbf{0}$ and Algorithm 1's prescribed $\mathbf{z}(0) = \mathbf{0}$, the constant trajectory $\mathbf{x}(t) \equiv \mathbf{0}, \mathbf{z}(t) \equiv \mathbf{0}$ solves the HBNP-GT ODE and never converges to $x^* = 1$.
- **Additional proof-step notes**: In Step I–II (`elsarticle_MomentOpt_rev1.tex:358-360, 368-369`), $A_g^0$ is written as $\Xi(t) A^0$ with a matrix order $\underline{\kappa} A^0 \preceq A_g^0 \preceq \overline{\kappa} A^0$ (Eqs. (21)–(22)), and it is stated that $\lambda_i \in \sigma(\overline{W}_\gamma)$ gives $\lambda_i \xi_i \in \sigma(\overline{W}_{\gamma, g})$. On `K₃` with `ξK3 = (1/100, 1, 1)`, `paperLaplacian_undirectedCycle3_charpoly` gives $\sigma(\overline{W}) = \{0, -3, -3\}$ whereas `scaledLaplacian_K3_charpoly` gives $\sigma(\overline{W}\operatorname{diag}(\xi)) = \{0, -51/50, -3\}$, so $-3/100$ is not an eigenvalue of $\overline{W}_g$.
- **Downstream results omitted**: The trade-off and non-convexity remarks (Remarks 2–3) interpreting Eqs. (34)–(35) at `elsarticle_MomentOpt_rev1.tex:486-494` depend strictly on Theorem 1 and are not formalized.

### 2. Lemma 2 and Eq. (10) (`elsarticle_MomentOpt_rev1.tex:304-309`, `arXiv:2506.22855v1`)

- **Compiled claim**: Under Assumption 2 and Algorithm 1's initialization $\mathbf{z}(0) = \mathbf{0}_{nm}$, any trajectory of Eqs. (7)–(8) satisfies Eq. (10): $\sum_i \mathbf{z}_i = \sum_i \nabla f_i(\mathbf{x}_i)$ and $\sum_i \dot{\mathbf{x}}_i = -\frac{\alpha}{1-\beta} \sum_i \nabla f_i(\mathbf{x}_i)$.
- **Note**: Integrating $\sum_i \dot{\mathbf{z}}_i = \sum_i \partial_t \nabla f_i(\mathbf{x}_i)$ yields the conservation law $\sum_i \mathbf{z}_i(t) - \sum_i \mathbf{z}_i(0) = \sum_i \nabla f_i(\mathbf{x}_i(t)) - \sum_i \nabla f_i(\mathbf{x}_i(0))$ (`Papers.arxiv_2506_22855.hbnpGt_gradient_sum_conservation`). Thus $\mathbf{z}(0) = \mathbf{0}$ omits $-\sum_i \nabla f_i(\mathbf{x}_i(0))$ whenever the initial gradient sum is nonzero.
- **Counterexample and formalization**: Literally refuted by `Papers.arxiv_2506_22855.lemma2_literal_counterexample` on a 2-node strongly convex quadratic instance; repaired under matched initialization $\sum_i \mathbf{z}_i(0) = \sum_i \nabla f_i(\mathbf{x}_i(0))$ and $\beta \neq 1$ in `Papers.arxiv_2506_22855.lemma2_repaired` (with converse stationarity in `Papers.arxiv_2506_22855.stationary_of_equilibrium_repaired`).

### 3. Lemma 3 and Eq. (23) (`elsarticle_MomentOpt_rev1.tex:372-381`, `arXiv:2506.22855v1`)

- **Compiled claim**: States that the first-order eigenvalue derivatives of $P(\alpha)$ at $\alpha = 0$ are the eigenvalues of $(u_a^\top P'(0) v_b)$ in Eq. (23), where $u_a$ and $v_b$ are linearly independent left and right *unit* eigenvectors.
- **Note**: Euclidean unit normalization ($\lVert u_a \rVert_2 = \lVert v_b \rVert_2 = 1$) does not yield $u_a^\top v_b = \delta_{ab}$ for non-normal matrices; biorthogonal normalization $U^\top V = I_l$ is required (and repeated defective eigenvalues can have fractional Puiseux exponents rather than finite derivatives at $\alpha = 0$).
- **Counterexample and formalization**: Refuted even for $l = 1 < n = 2$ by `Papers.arxiv_2506_22855.lemma3_literal_counterexample` using $P(\alpha) = \begin{pmatrix} 1+\alpha & 1 \\ 0 & 2 \end{pmatrix}$; repaired for simple eigenvalues via the general quotient formula `Papers.arxiv_2506_22855.lemma3_repaired_nonunit_quotient` and biorthogonal normalization `Papers.arxiv_2506_22855.lemma3_repaired_biorthogonal_simple`.

### 4. Lemma 4 and Eqs. (24)–(25) (`elsarticle_MomentOpt_rev1.tex:382-395`, `arXiv:2506.22855v1`)

- **Compiled claim**: For a $2 \times 2$ block matrix $M = \begin{pmatrix} D & E \\ F & G \end{pmatrix}$ (Eq. (24)) with $n \times n$ blocks and $\det(E) \neq 0$, Eq. (25) states $\det(M) = \det(E) \det(F - D E^{-1} G)$.
- **Note**: Swapping the two $n$-column blocks introduces the sign factor $(-1)^n$, and the Schur complement of $E$ is $F - G E^{-1} D$ rather than $F - D E^{-1} G$.
- **Counterexample and formalization**: Refuted in $1 \times 1$ blocks (sign discrepancy) by `Papers.arxiv_2506_22855.lemma4_literal_counterexample_fin_one` and in $2 \times 2$ blocks (where $(-1)^2 = 1$ isolates the noncommuting product order) by `Papers.arxiv_2506_22855.lemma4_literal_counterexample_fin_two`; repaired in `Papers.arxiv_2506_22855.lemma4_repaired_det_fromBlocks_offDiag` and `Papers.arxiv_2506_22855.lemma4_repaired_det_fromBlocks_offDiag_inv`.

### 5. Sector-Bound Inequality, Eq. (6) (`elsarticle_MomentOpt_rev1.tex:256-258`, `arXiv:2506.22855v1`)

- **Compiled claim**: Assumption 3 (Eq. (6)) writes $\underline{\kappa} \mathbf{x} \le g(\mathbf{x}) \le \overline{\kappa} \mathbf{x}$ without restricting to $\mathbf{x} \ge 0$.
- **Discrepancy & formalization**: For an odd sign-preserving map with $0 < \underline{\kappa} \le \overline{\kappa}$, the inequality reverses to $\overline{\kappa} x \le g(x) \le \underline{\kappa} x$ for $x < 0$, matching Figure 2. Formalized faithfully in `Papers.arxiv_2506_22855.IsOddSignPreservingSectorBound` with nonpositive reversal (`IsOddSignPreservingSectorBound.sector_nonpos`) and quadratic form $\underline{\kappa} x^2 \le x g(x) \le \overline{\kappa} x^2$ (`IsOddSignPreservingSectorBound.mul_sector_bounds`).

### 6. Section 4.1 Cost Convexity, Eqs. (39)–(40) (`elsarticle_MomentOpt_rev1.tex:510-517`, `arXiv:2506.22855v1`)

- **Compiled claim**: Describes $f_{i,j}(x) = 2x^2 + \cos^2(x) + a_{i,j} \sin(x) + b_{i,j} x$ (Eq. (39)) with $a_{i,j}, b_{i,j} \in [-5, 5]$ as a locally non-convex cost function.
- **Discrepancy & verification**: Completing the square on $\nabla^2 f_{i,j}(x) = 4 - 2\cos(2x) - a_{i,j}\sin(x) = (2\sin x - a_{i,j}/4)^2 + (2 - a_{i,j}^2/16)$ (Eq. (40)) yields $7/16 \le \nabla^2 f_{i,j}(x) \le 11$ for all $x \in \mathbb{R}$ whenever $\lvert a_{i,j}\rvert \le 5$ (`Papers.arxiv_2506_22855.simNonconvCost_secondDeriv_ge_seven_sixteenths`, `simNonconvCost_secondDeriv_le_eleven`, `simNonconvCost_secondDeriv_pos`), so every $f_{i,j}$ is globally strictly convex (and satisfies Assumption 1 in `simNonconvCost_assumpNonconv`).

### 7. Section 4.1 Logarithmic Quantization Bounds, Eqs. (41)–(42) (`elsarticle_MomentOpt_rev1.tex:528-534`, `arXiv:2506.22855v1`)

- **Compiled claim**: Claims $(1 - \rho/2) z \le h_l(z) \le (1 + \rho/2) z$ (Eq. (42)) for $h_l(z) = \operatorname{sgn}(z)\exp(\rho \operatorname{round}(\log(\lvert z\rvert)/\rho))$ (Eq. (41)).
- **Discrepancy, counterexample & repair**: The lower linear bound $(1 - \rho/2) z \le h_l(z)$ holds for $z \ge 0$ (`Papers.arxiv_2506_22855.logQuant_lower_linear`), whereas the upper linear bound $h_l(z) \le (1 + \rho/2) z$ fails for every $\rho > 0$ (`Papers.arxiv_2506_22855.logQuant_linear_upper_counterexample`, including $\rho = 1/64, 1/128$ on the round-to-zero window $z \in ((1+\rho/2)^{-1}, 1)$ where $h_l(z) = 1$). The sharp exponential sector bounds $\exp(-\rho/2) z \le h_l(z) \le \exp(\rho/2) z$ are proved in `Papers.arxiv_2506_22855.logQuant_sectorBound` and `Papers.arxiv_2506_22855.logQuant_isSectorBound`.

### 8. Section 4.3 Saturation Map, Eq. (47) (`elsarticle_MomentOpt_rev1.tex:584-589`, `arXiv:2506.22855v1`)

- **Compiled claim**: Eq. (47) writes $h_l(z) = z$ for $-\rho \le z \le \rho$ and $h_l(z) = \rho$ otherwise.
- **Discrepancy & formalization**: Printing $\rho$ instead of $-\rho$ when $z < -\rho$ breaks odd symmetry and monotonicity. Formalized with the standard odd clamp `max (-ρ) (min ρ z)` in `Papers.arxiv_2506_22855.clippedMap` (`clippedMap_odd`, `clippedMap_monotone`, `clippedMap_sector_on_Icc`) and its global odd monotone extension `clippedSectorExtension` (`clippedSectorExtension_isSectorBound`).

### 9. Laplacian Diagonal Index Notation, Eq. (5) (`elsarticle_MomentOpt_rev1.tex:228-233`, `arXiv:2506.22855v1`)

- **Notation clarification**: The diagonal entry $\overline{W}_\gamma(i, i)$ in Eq. (5) is written as $-\sum_{i=1}^n w_{ij}^\gamma$ (reusing index $i$ inside the sum). Under zero self-loops ($w_{ii}^\gamma = 0$) and weight balance, this matches `Papers.arxiv_2506_22855.paperLaplacian W i i = W i i - W.outWeight i`, which is used so that $\overline{W}_\gamma \mathbf{1} = \mathbf{0}$, $\mathbf{1}^\top \overline{W}_\gamma = \mathbf{0}$, and $-\sum_j w_{ij}(g(x_i) - g(x_j)) = (\overline{W}_{\gamma, g} \otimes I_m) \mathbf{x}$ hold regardless of diagonal weights.

## Source & Attribution

- **Title**: *Momentum-based Accelerated Algorithm for Distributed Optimization under Sector-Bound Nonlinearity*
- **Author(s)**: Mohammadreza Doostmohammadian, Hamid R. Rabiee
- **Copyright**: Copyright © 2025 Mohammadreza Doostmohammadian, Hamid R. Rabiee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22855 (`arXiv:2506.22855v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents & Source References |
|:--- |:--- |
| [Papers/arxiv_2506_22855.lean](Papers/arxiv_2506_22855/) | Public re-export umbrella for the paper |
| [Papers/arxiv_2506_22855/ProblemDefs.lean](Papers/arxiv_2506_22855/ProblemDefs.lean) | Cost functions (Eqs. (1)–(2)), Assumptions 1–3 (Eqs. (3)–(4), (6)), Laplacian (Eq. (5)), Figure 1, HBNP-GT ODE & linearization (Algorithm 1, Eqs. (7)–(9), (18)–(22)), odd clipping (Eq. (47)), and `standingHypotheses_nonvacuous` |
| [Papers/arxiv_2506_22855/LaplacianAndSchur.lean](Papers/arxiv_2506_22855/LaplacianAndSchur.lean) | Proof of Lemma 1, plus counterexamples and repairs for Lemma 3 (Eq. (23)) and Lemma 4 (Eqs. (24)–(25)) |
| [Papers/arxiv_2506_22855/GradientTracking.lean](Papers/arxiv_2506_22855/GradientTracking.lean) | Conservation law, counterexample, and repair for Lemma 2 (Eq. (10)), equilibrium invariance, Section 4.1 Hessian bounds (Eqs. (39)–(40)), and logarithmic quantization bounds (Eqs. (41)–(42)) |
| [Papers/arxiv_2506_22855/TheoremRefutation.lean](Papers/arxiv_2506_22855/TheoremRefutation.lean) | Three counterexample proofs refuting Theorem 1 |
