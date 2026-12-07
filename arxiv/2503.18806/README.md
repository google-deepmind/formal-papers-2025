# Formalization of Algorithms for Optimization with Block Structures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers and labels below refer to `algorithm-formalization.tex` (`arXiv:2503.18806v1`, submitted 2025-03-24, updated 2025-03-25).

### 1. Proximal Subdifferential Converse Requires Convexity (`eq: proximal connection`)

- **Source location (`arXiv:2503.18806v1`)**: Section 2.2, lines 284–290 (`eq: proximal connection`, Theorem 2.11).
- **Statement in source**: For any function $f : E \to \mathbb{R}$,
  $$u \in \operatorname{prox}_f(x) \iff x - u \in \partial f(u).$$
- **Explanation of discrepancy**: Only the forward implication $u \in \operatorname{prox}_f(x) \implies x - u \in \hat{\partial} f(u) \subseteq \partial f(u)$ holds for general nonconvex functions (and is what the paper's accompanying Lean code `f_subdiff_prox` actually states). Without convexity, a local extremum or saddle can satisfy $x - u \in \partial f(u)$ without minimizing $y \mapsto f(y) + \frac{1}{2}\|y - x\|^2$.
- **Lean counterexample**: `Papers.arxiv_2503_18806.prox_connection_converse_counterexample` (`Papers/arxiv_2503_18806/Errata.lean`) exhibits the $C^\infty$, bounded-below function $f(t) = (t^2 - 1)^2$ on $\mathbb{R}$ at $x = u = 0$, where $0 - 0 = 0 \in \hat{\partial} f(0) \subseteq \partial f(0)$ yet $0 \notin \operatorname{prox}_f(0)$ because $f(1) + \frac{1}{2} = \frac{1}{2} < 1 = f(0)$.
- **Formalized statement**: General functions satisfy `sub_mem_frechetSubdiff_of_mem_proxSet` and `sub_mem_limitingSubdiff_of_mem_proxSet`, while the full equivalence holds under convexity (`mem_proxSet_iff_sub_mem_frechetSubdiff_of_convex` and `mem_proxSet_iff_sub_mem_limitingSubdiff_of_convex` in `Subdifferential.lean`).

### 2. Quadratic Penalty Coefficient in PALM Update (`eq : BCD update ori` vs `eq : BCD update`)

- **Source location (`arXiv:2503.18806v1`)**: Section 4, lines 379–393 (`eq : BCD update ori` and `eq : BCD update`).
- **Statement in source**: The first-order linearized subproblem (`eq : BCD update ori`) is written with penalty $\frac{c_k}{2} \|x - x^k\|^2$ (and $\frac{d_k}{2}\|y - y^k\|^2$) and then rewritten as `eq : BCD update` via `eq: prox_def`:
  $$x^{k+1} \in \operatorname{prox}_{c_k f}\bigl(x^k - c_k \nabla_x H(x^k, y^k)\bigr).$$
- **Explanation of discrepancy**: Completing the square in `eq: prox_def` shows that $u \in \operatorname{prox}_{c f}(x - c g)$ minimizes $w \mapsto c f(w) + \frac{1}{2}\|w - (x - c g)\|^2$, which for $c > 0$ is equivalent to minimizing
  $$w \mapsto f(w) + \langle g, w - x \rangle + \frac{1}{2 c} \|w - x\|^2,$$
  with quadratic weight $\frac{1}{2 c_k}$ rather than $\frac{c_k}{2}$ (consistent with the step-size choice $c_k = d_k = \frac{1}{\gamma l}$ in Section 4.2, where $\frac{1}{c_k} = \gamma l$).
- **Lean counterexample**: `Papers.arxiv_2503_18806.bcd_ori_vs_prox_scaling_discrepancy` (`Errata.lean`) verifies at $f(w) = w^2$, $c = 1/2$, $x = 1$, $g = 0$ that $\frac{1}{2} \in \operatorname{prox}_{(1/2) f}(1)$ minimizes $w^2 + \|w - 1\|^2$ (`mem_proxSet_smul_iff_isMinOn_inv`) but does not minimize $w^2 + \frac{1}{4}\|w - 1\|^2$.

### 3. Sufficient Descent Objective and Constant (`thm: sufficient descent bcd` Part 1)

- **Source location (`arXiv:2503.18806v1`)**: Section 4.2, lines 434–441 (`thm: sufficient descent bcd`, Theorem 4.1, item 1).
- **Statement in source**: Under Assumption 1 and $c_k = d_k = \frac{1}{\gamma l}$ ($\gamma > 1$),
  $$(\gamma - 1) l \|z^{k+1} - z^k\|^2 \le H(z^k) - H(z^{k+1}), \quad \forall k \ge 0.$$
- **Explanation of discrepancy**: Two adjustments are required: (a) the descent holds for the composite objective $\Psi(x, y) = f(x) + g(y) + H(x, y)$ rather than the smooth coupling term $H$ alone, which may increase along an iterate step; and (b) the coefficient on $\|z^{k+1} - z^k\|^2$ is $\frac{(\gamma - 1) l}{2}$ rather than $(\gamma - 1) l$ (as reflected in the paper's own Lean snippet `Sufficient_Descent1`).
- **Lean counterexamples**:
  - `Papers.arxiv_2503_18806.bcd_sufficient_descent_h_counterexample` (`Errata.lean`) constructs a bounded `BCD` instance with $f(x) = (x - 2)^2$, $g = 0$, $H(x, y) = x^2 / 2$, $l = 1$, $\gamma = 2$, $(x_0, y_0) = (0, 0)$ where $H(z^0) - H(z^1) = -1/2 < 1 = (\gamma - 1) l \|z^1 - z^0\|^2$.
  - `Papers.arxiv_2503_18806.bcd_sufficient_descent_factor_counterexample` (`Errata.lean`) constructs a bounded nonconvex `BCD` instance with $f(x) = \max(0, x - x^2)$, $g = 0$, $H(x, y) = x^2 / 2$, $l = 1$, $\gamma = 2$, $(x_0, y_0) = (1, 0)$ where $\Psi(z^0) - \Psi(z^1) = 1/2 < 1 = (\gamma - 1) l \|z^1 - z^0\|^2$.
- **Formalized statement**: `Papers.arxiv_2503_18806.sufficient_descent1` (`BCD.lean`) establishes $\frac{(\gamma - 1) l}{2} \|z^{k+1} - z^k\|^2 \le \Psi(z^k) - \Psi(z^{k+1})$.

### 4. Explicit Subgradient Formula in PALM (`lemma: BCD subdifferential`)

- **Source location (`arXiv:2503.18806v1`)**: Section 4.2, lines 461–471 (`lemma: BCD subdifferential`, Lemma 4.2).
- **Statement in source**: Defines
  $$A_x^k := c_{k-1} (x^{k-1} - x^k) + \nabla_x H(x^k, y^k) - \nabla_x H(x^{k-1}, y^k),$$
  $$A_y^k := d_{k-1} (y^{k-1} - y^k) + \nabla_y H(x^k, y^k) - \nabla_y H(x^k, y^{k-1}),$$
  and claims $(A_x^k, A_y^k) \in \hat{\partial}\Psi(x^k, y^k)$ with $\|(A_x^k, A_y^k)\| \le (2\gamma + 2)l\|z^k - z^{k-1}\|$.
- **Explanation of discrepancy**: Because $x^k \in \operatorname{prox}_{c_{k-1} f}(x^{k-1} - c_{k-1} \nabla_x H(x^{k-1}, y^{k-1}))$, the optimality condition gives $c_{k-1}^{-1}(x^{k-1} - x^k) - \nabla_x H(x^{k-1}, y^{k-1}) \in \hat{\partial} f(x^k)$. Adding $\nabla_x H(x^k, y^k)$ yields the corrected component
  $$A_x^k = c_{k-1}^{-1}(x^{k-1} - x^k) + \nabla_x H(x^k, y^k) - \nabla_x H(x^{k-1}, y^{k-1}),$$
  together with $A_y^k = d_{k-1}^{-1}(y^{k-1} - y^k) + \nabla_y H(x^k, y^k) - \nabla_y H(x^k, y^{k-1})$. Both the uninverted $c_{k-1}, d_{k-1}$ factors and the second argument $y^k$ in $\nabla_x H(x^{k-1}, y^k)$ differ from the true subgradient.
- **Lean counterexample**: `Papers.arxiv_2503_18806.bcd_subdiff_literal_counterexample` (`Errata.lean`) proves on the coupled quadratic `BCD` scheme from `exists_nontrivial_bcd_example` that neither the literal pair `(1/4, 1/16)` nor the half-corrected pair `(1, 1/4)` lies in $\hat{\partial}\Psi(z^1) = \{(7/8, 1/4)\}$.
- **Formalized statement**: `Papers.arxiv_2503_18806.bcd_subdiff_formula_and_bound` (`BCD.lean`) formalizes the exact pair `(axStep alg k, ayStep alg k) ∈ frechetSubdiff alg.psi (alg.z (k + 1))` and proves the bound `((2 * γ + 2) * l) * ‖z (k + 1) - z k‖`.

### 5. Omitted Boundedness and Stepsize Hypotheses (`thm: bounded length bcd`)

- **Source location (`arXiv:2503.18806v1`)**: Section 4.2, lines 489–499 (`thm: bounded length bcd`, Theorem 4.4).
- **Statement in source**: States finite total length $\sum_{k=1}^\infty \|z^{k+1} - z^k\| < +\infty$ and convergence to a critical point assuming only Assumption 1 (`assumption: BCD`) and the KL property of $\Psi$, without explicitly stating boundedness of $\{z^k\}$ or the constant stepsizes $c_k = d_k = \frac{1}{\gamma l}$ ($\gamma > 1$) (both of which are present in the paper's Lean code `Limited_length` and `Convergence_to_critpt`).
- **Explanation of discrepancy**: Without boundedness of the sequence $\{z^k\}$, the iterates can march to infinity on a smooth, bounded-below KL objective that has no critical points.
- **Lean counterexample**: `Papers.arxiv_2503_18806.bcd_unbounded_kl_counterexample` (`Errata.lean`) constructs a `BCD` scheme with $f = g = 0$, $H(x, y) = \sqrt{1 + x^2} - x$, $l = 1$, $\gamma = 2$, $(x_0, y_0) = (0, 0)$ satisfying `ProblemData`, `BddBelow (alg.psi '' univ)`, and `KLFunction alg.psi` (because `criticalPoint alg.psi = ∅`), yet `∑' k, ‖z (k + 1) - z k‖` diverges and no critical point exists.
- **Formalized statement**: `Papers.arxiv_2503_18806.limited_length` and `Papers.arxiv_2503_18806.convergence_to_critpt` (`BCD.lean`) retain the explicit `IsBounded (alg.z '' univ)` and constant-stepsize hypotheses.

### 6. Constrained vs Unconstrained Minimizer in `Opt_problem` Snippet

- **Source location (`arXiv:2503.18806v1`)**: Section 5.1, line 559 (`Opt_problem.nonempty` code snippet).
- **Statement in source**: Formalizes the nonemptiness of the solution set of `eq: admm form` via `∃ x₁ x₂, A₁ x₁ + A₂ x₂ - b = 0 ∧ IsMinOn (fun (x₁, x₂) ↦ f₁ x₁ + f₂ x₂) univ (x₁, x₂)`.
- **Explanation of discrepancy**: The minimum in `eq: admm form` is taken over the affine feasible set $\{p \in E_1 \times E_2 \mid A_1 p_1 + A_2 p_2 = b\}$, not unconditionally over all of $E_1 \times E_2$ (`Set.univ`).
- **Lean counterexample**: `Papers.arxiv_2503_18806.admm_optProblem_univ_counterexample` (`Errata.lean`) shows that for the strictly convex coupled ADMM instance $f_1(x) = x^2 + |x|$, $f_2(y) = y^2$, $A_1 = \mathrm{id}$, $A_2 = -\mathrm{id}$, $b = 1$, a constrained minimizer $(1/4, -3/4)$ exists on $\{p \mid A_1 p_1 + A_2 p_2 = 1\}$, whereas no feasible point minimizes $f_1(x_1) + f_2(x_2)$ on `Set.univ`.
- **Formalized statement**: `Papers.arxiv_2503_18806.OptProblem.nonempty` (`ADMM.lean`) minimizes over `{p : E₁ × E₂ | A₁ p.1 + A₂ p.2 = b}`.

## Source & Attribution

- **Title**: *Formalization of Algorithms for Optimization with Block Structures*
- **Author(s)**: Chenyi Li, Zichen Wang, Yifan Bai, Yunxi Duan, Yuqing Gao, Pengfei Hao, Zaiwen Wen
- **Copyright**: © 2025 Chenyi Li, Zichen Wang, Yifan Bai, Yunxi Duan, Pengfei Hao, Yuqing Gao, and Zaiwen Wen
- **Source**: https://arxiv.org/abs/2503.18806v1 (`arXiv:2503.18806v1`, submitted 2025-03-24, updated 2025-03-25); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes every definition, construction, lemma, and theorem of `arXiv:2503.18806v1` (submitted 2025-03-24, updated 2025-03-25; `algorithm-formalization.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Subdifferential.lean`)**: Fréchet subdifferential (`frechetSubdiff`), limiting (Mordukhovich) subdifferential (`limitingSubdiff`), active domain (`activeDomain`), critical points (`criticalPoint`), subdifferential graphs (`frechetSubdiffValueGraph`, `limitingSubdiffGraph`), and proximal operator set (`proxSet`) on real inner product spaces and complete real Hilbert spaces. Proves the $\varepsilon$-$\delta$ neighborhood characterization (`mem_frechetSubdiff_iff`), $f$-attentive closedness (`graph_limitingSubdiff_is_f_closed`), graph-closure slice equivalence (`mem_limitingSubdiff_iff_mem_closure_graph`), Fermat optimality (`zero_mem_frechetSubdiff_of_isLocalMin`, `isLocalMin_mem_criticalPoint`), gradient equivalences and singleton rules (`hasGradientAt_iff_mem_frechetSubdiff`, `frechetSubdiff_eq_singleton_of_hasGradientAt`, `limitingSubdiff_eq_singleton_of_contDiffAt`), smooth-perturbation sum rules (`mem_frechetSubdiff_add_iff`, `mem_limitingSubdiff_add_iff`), and proximal subdifferential connections (`sub_mem_frechetSubdiff_of_mem_proxSet`, plus the exact convex equivalences `mem_proxSet_iff_sub_mem_frechetSubdiff_of_convex` and `mem_proxSet_iff_sub_mem_limitingSubdiff_of_convex`).
- **Section 3 (`KurdykaLojasiewicz.lean`)**: Concave desingularizing functions (`desingularizingSet`, bridged to `TauCeti.IsDesingularizingOn`), pointwise Kurdyka–Łojasiewicz property (`KLPoint`), KL functions (`KLFunction`), Hilbert-space bridges to `VariationalAnalysis` (`klPoint_iff_hasLocalSubdiffKLAt`, `klFunction_iff_isSubdiffKLFun`), automatic KL property at noncritical points (`klPoint_of_zero_notMem_limitingSubdiff`), and the uniformized KL property on compact constant-level sets (`uniformized_kl_property`).
- **Section 4 (`BCD.lean`)**: Two-block proximal alternating linearized minimization (PALM) for $\Psi(x, y) = f(x) + g(y) + H(x, y)$ (`ProblemData`, `BCD`, `limitSet`). Proves sufficient objective descent and square-summability of consecutive step differences (`sufficient_descent1`, `sufficient_descent2`) in complete Hilbert spaces, the repaired explicit Fréchet subgradient formula and relative-error norm bound `((2 * γ + 2) * l) * ‖z (k + 1) - z k‖` (`bcd_subdiff_formula_and_bound`, `psi_subdiff_bound`), ω-limit set nonemptiness/criticality/constancy (`limitset_property`), finite-length summability (`limited_length`), and global convergence to a critical point under the KL property (`convergence_to_critpt`) for finite-dimensional real inner product spaces (covering the source setting $\mathbb{R}^n \times \mathbb{R}^m$), together with a coupled quadratic joint non-vacuity witness (`exists_nontrivial_bcd_example`).
- **Section 5 (`ADMM.lean`)**: Two-block composite constrained convex optimization (`OptProblem`), augmented Lagrangian (`OptProblem.augmentedLagrangian`), ADMM iteration scheme with dual step size $0 < \tau < (1 + \sqrt{5}) / 2$ (`ADMM`), and KKT conditions (`ConvexKKT`). Proves KKT pair existence from constrained optimality via Hahn–Banach separation (`OptProblem.exists_convexKKT`), primal subgradient inclusions (`ADMM.u_mem_hilbertSubdiff`, `ADMM.v_mem_hilbertSubdiff`, `ADMM.u_mem_limitingSubdiff`, `ADMM.v_mem_limitingSubdiff`), Lyapunov potential descent (`ADMM.phi_isDescending`), and global convergence of `(x₁, x₂, y)` to a KKT pair when `A₁` and `A₂` have full column rank (`Function.Injective`, matching Fazel et al. 2013) (`admm_convergence`), together with a nonsmooth coupled joint non-vacuity witness (`exists_nontrivial_admm_example`).
- **Statement Discrepancies and Adjusted formulations (`Errata.lean`)**: Compiling genuine-carrier counterexamples and exact repaired equivalences for six discrepancies in the preprint (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section | File | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Definitions & properties of subdifferentials, proximal connection) | `Papers/arxiv_2503_18806/Subdifferential.lean` | `proxSet`, `differentialFun`, `frechetSubdiff`, `limitingSubdiff`, `activeDomain`, `criticalPoint`, `mem_frechetSubdiff_iff`, `graph_limitingSubdiff_is_f_closed`, `zero_mem_frechetSubdiff_of_isLocalMin`, `hasGradientAt_iff_mem_frechetSubdiff`, `frechetSubdiff_eq_singleton_of_hasGradientAt`, `mem_frechetSubdiff_add_iff`, `mem_limitingSubdiff_add_iff`, `sub_mem_frechetSubdiff_of_mem_proxSet`, `mem_proxSet_iff_sub_mem_frechetSubdiff_of_convex` |
| Section 3 (Desingularizing functions, KL property, uniformized KL) | `Papers/arxiv_2503_18806/KurdykaLojasiewicz.lean` | `desingularizingSet`, `isDesingularizingOn_iff_contDiffOn`, `KLPoint`, `KLFunction`, `klPoint_iff_hasLocalSubdiffKLAt`, `klFunction_iff_isSubdiffKLFun`, `klPoint_of_zero_notMem_limitingSubdiff`, `uniformized_kl_property` |
| Section 4 (Block coordinate descent / PALM convergence) | `Papers/arxiv_2503_18806/BCD.lean` | `gradFst`, `gradSnd`, `ProblemData`, `BCD`, `BCD.z`, `BCD.psi`, `limitSet`, `sufficient_descent1`, `sufficient_descent2`, `axStep`, `ayStep`, `bcd_subdiff_formula_and_bound`, `psi_subdiff_bound`, `limitset_property`, `limited_length`, `convergence_to_critpt`, `exists_nontrivial_bcd_example` |
| Section 5 (ADMM convergence) | `Papers/arxiv_2503_18806/ADMM.lean` | `OptProblem`, `OptProblem.augmentedLagrangian`, `ADMM`, `ConvexKKT`, `OptProblem.exists_convexKKT`, `ADMM.u`, `ADMM.v`, `ADMM.psi`, `ADMM.phi`, `ADMM.u_mem_hilbertSubdiff`, `ADMM.v_mem_hilbertSubdiff`, `ADMM.phi_isDescending`, `admm_convergence`, `exists_nontrivial_admm_example` |
| Formalization notes counterexamples | `Papers/arxiv_2503_18806/Errata.lean` | `prox_connection_converse_counterexample`, `mem_proxSet_smul_iff_isMinOn_inv`, `bcd_ori_vs_prox_scaling_discrepancy`, `bcd_sufficient_descent_h_counterexample`, `bcd_sufficient_descent_factor_counterexample`, `bcd_subdiff_literal_counterexample`, `bcd_unbounded_kl_counterexample`, `admm_optProblem_univ_counterexample` |
