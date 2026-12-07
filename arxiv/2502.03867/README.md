# A Necessary Condition for the Guarantee of the Superiorization Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *A necessary condition for the guarantee of the superiorization method*
- **Author(s)**: Kay Barshad, Yair Censor, Walaa Moursi, Tyler Weames, Henry Wolkowicz
- **Source**: `arXiv:2502.03867v1` (`main.tex`; arXiv math.OC, 2025)
- **Top-level Lean module**: `Papers.arxiv_2502_03867` (`Papers/arxiv_2502_03867.lean`)

## Formalization Notes

The notes below record two minor statement discrepancies observed while formalizing the compiled LaTeX source `main.tex` (`arXiv:2502.03867v1`) of Kay Barshad, Yair Censor, Walaa Moursi, Tyler Weames, and Henry Wolkowicz, *A necessary condition for the guarantee of the superiorization method*. Each item below has a machine-checked counterexample witness on genuine Hilbert-space DSAP carriers satisfying the paper's standing assumptions, together with the amended formulation proved in the main development.

---

### 1. Lower Summation Index $n = 1$ vs. $n = 0$ in Theorem 3.6 (Subsection 3.2)

- **Compiled source location (`arXiv:2502.03867v1`)**: `main.tex`, Subsection 3.2, Theorem 3.6 (alternative (ii), line 631) and the immediately following remark (line 637).
- **Note**:
  In Algorithm 3.2 (Subsection 3.1, lines 469 and 481), the inner loop count $N_k$ is chosen from $\{1, 2, \dots, N\}$ and the inner step sizes are indexed over $n \in \{0, 1, \dots, N_k - 1\}$ with sum $\sum_{n=0}^{N_k - 1} \beta_{k,n}$. By contrast, in Theorem 3.6 (Subsection 3.2, line 631), alternative (ii) writes the quantitative Fejér contraction with lower index $n = 1$:
  $$\|y^{k+1} - x\|^2 \le \|y^k - x\|^2 - c_0 \sum_{n=1}^{N_k - 1} \beta_{k,n},$$
  and line 637 deduces strict Fejér monotonicity $\|y^{k+1} - x\|^2 < \|y^k - x\|^2$ from the inequality $c_0 \sum_{n=1}^{N_k - 1} \beta_{k,n} > 0$. When $N_k = 1$ (permitted by Algorithm 3.2 and used in Example 4.5, line 837), the sum $\sum_{n=1}^{0} \beta_{k,n}$ is empty, so $c_0 \sum_{n=1}^{N_k - 1} \beta_{k,n} = 0$, falsifying strict positivity of that tail sum (whereas the actual contraction uses $\sum_{n=0}^{N_k - 1} \beta_{k,n} \ge \beta_{k,0} > 0$).
- **Lean counterexample**: `Papers.arxiv_2502_03867.exists_finTwo_superiorizedDSAP_dichotomy_witnesses` (`Papers/arxiv_2502_03867/FejerMonotonicity.lean`), constructed on two distinct closed intervals $C_0 = [0, 10]$ and $C_1 = [0, 20]$ in $\mathbb{R}$ with $\phi(t) = t^2$, $N = N_k = 1$, $\beta_{k,0} = 2^{-(k+1)}$, and initial point $y^0 = 10$, where $y^* \notin C_{\min} = \{0\}$ and $c_0 \sum_{n=1}^{N_k - 1} \beta_{k,n} = 0$ for all $k \ge 0$ and all $c_0 \in \mathbb{R}$.
- **Formalized statement**: Replacing the lower index $n = 1$ by $n = 0$ ($\sum_{n=0}^{N_k - 1} \beta_{k,n}$) restores strict positivity $c_0 \sum_{n=0}^{N_k - 1} \beta_{k,n} > 0$ and proves both the quantitative contraction (`Papers.arxiv_2502_03867.superiorizedDSAP_dichotomy`) and unconditional strict Fejér monotonicity (`Papers.arxiv_2502_03867.superiorizedDSAP_strictFejerMonotone`) for all $N_k \ge 1$, while retaining the $n = 1$ tail-sum inequality as a weaker corollary (`Papers.arxiv_2502_03867.superiorizedDSAP_dichotomy_tailSum`).

---

### 2. Same-Initialization Comparison at $k = 0$ (Section 5, Conclusion)

- **Compiled source location (`arXiv:2502.03867v1`)**: `main.tex`, Section 5 (Conclusion, lines 894–899), referring back to the shared-parameter comparison in Section 4 (lines 675–681).
- **Note**:
  Corollary 4.6 (Section 4, lines 871–887) is valid as stated for arbitrary $x^* \in C$ and $y^0 \in X$ (`Papers.arxiv_2502_03867.superiorizedDSAP_exists_limit_gt_of_levelSet_bound`). In Section 5 (lines 894–899), the concluding summary specializes $x^*$ to the limit point of the unperturbed feasibility-seeking DSAP algorithm started from the same initialization $x^0 = y^0$ (the "everything else equal" comparison described on lines 675–681). Under $x^0 = y^0$ with admissible string weights, nonexpansiveness of $P_{\Omega_k, w_k}$ toward any $\hat{c} \in C$ forces $\|x^* - \hat{c}\| \le \|x^0 - \hat{c}\| = \|y^0 - \hat{c}\|$. Since $x^* \in D := \{c \in C \mid \phi(c) \le \phi(x^*)\}$, it follows that
  $$d(\hat{c}, D) \le \|x^* - \hat{c}\| \le \|y^0 - \hat{c}\|,$$
  whereas for $0 < B_0 < B$ (where $B_0 = \sum_{n=0}^{N_0 - 1} \beta_{0,n}$ and $B = \sum_{k=0}^\infty \sum_{n=0}^{N_k - 1} \beta_{k,n}$),
  $$\left(d(\hat{c}, D) B^{-1} - 1\right) B_0 = d(\hat{c}, D) \frac{B_0}{B} - B_0 < d(\hat{c}, D) \le \|y^0 - \hat{c}\|,$$
  so the initialization inequality (4.12) in Corollary 4.6 cannot hold at $k = 0$ when $x^0 = y^0$.
- **Lean proof**: `Papers.arxiv_2502_03867.not_levelSet_init_bound_of_unperturbedDSAP_same_init` and `Papers.arxiv_2502_03867.not_levelSet_cond_of_unperturbedDSAP_same_init` (`Papers/arxiv_2502_03867/NegativeCondition.lean`).
- **Formalized statement**: Anchoring the trajectory estimate after the first outer iteration ($k = 1$, using shift invariance `Papers.arxiv_2502_03867.IsSuperiorizedDSAP.shift`) yields a valid sufficient condition for $\phi(x^*) < \phi(y^*)$ when $x^0 = y^0$ (`Papers.arxiv_2502_03867.superiorizedDSAP_gt_unperturbed_same_init_of_stepOne` in `Papers/arxiv_2502_03867/NegativeCondition.lean`).

## Source & Attribution

- **Title**: *A necessary condition for the guarantee of the superiorization method*
- **Author(s)**: Kay Barshad, Yair Censor, Walaa Moursi, Tyler Weames, Henry Wolkowicz
- **Copyright**: Copyright © 2025 Kay Barshad, Yair Censor, Walaa Moursi, Tyler Weames, Henry Wolkowicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.03867 (`arXiv:2502.03867v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of `arXiv:2502.03867v1` (Sections 1–5). No `megatheorem` axioms or open-conjecture hypotheses are used; every cited prerequisite from convex analysis, Hilbert-space metric projections, Bauschke–Borwein bounded regularity, bounded perturbation resilience, and Dynamic String-Averaging Projections (DSAP) is proved unconditionally from first principles.

## Main Results

1. **Superiorized Process Trajectories and DSAP Preliminaries (Section 3)**:
   - Subdifferential nonemptiness for continuous convex functions $\phi : X \to \mathbb{R}$ on real Hilbert spaces (`Optimization.nonempty_hilbertSubdiff_of_convexOn_continuous` in `PaperLib/Optimization/FirstOrder/PerturbationResilience.lean`), normalized negative subgradient directions (`Papers.arxiv_2502_03867.subgradDirection`), superiorized algorithmic processes (`Papers.arxiv_2502_03867.IsSuperiorizedProcess`), outer bounded-perturbation reduction (`Papers.arxiv_2502_03867.IsSuperiorizedProcess.isBoundedPerturbation_outer`), and constructive trajectory existence (`Papers.arxiv_2502_03867.exists_isSuperiorizedProcess`, `Papers.arxiv_2502_03867.exists_isSuperiorizedDSAP` in `Papers/arxiv_2502_03867/Defs.lean`).
   - Strong norm convergence and bounded perturbation resilience of Dynamic String-Averaging Projections (DSAP) under Bauschke–Borwein bounded regularity (`Optimization.dsap_perturbed_tendsto`, `Optimization.isBoundedPerturbationResilient_stringAvgProj` in `PaperLib/Optimization/FirstOrder/StringAveraging.lean`; `Papers.arxiv_2502_03867.dsap_fin_perturbed_tendsto`, `Papers.arxiv_2502_03867.dsap_fin_tendsto_and_bpr` in `Papers/arxiv_2502_03867/FejerMonotonicity.lean`).
   - Censor–Zaslavski convergence-versus-Fejér-monotonicity dichotomy for superiorized DSAP (`Papers.arxiv_2502_03867.superiorizedDSAP_dichotomy`, `Papers.arxiv_2502_03867.superiorizedDSAP_strictFejerMonotone`, `Papers.arxiv_2502_03867.superiorizedDSAP_dichotomy_finiteDimensional` in `Papers/arxiv_2502_03867/FejerMonotonicity.lean`), together with concrete `Fin 2` trajectory witnesses realizing both dichotomy alternatives (`Papers.arxiv_2502_03867.exists_finTwo_superiorizedDSAP_dichotomy_witnesses`).

2. **The Negative Condition and Necessary Initialization Lower Bound (Section 4)**:
   - **Lemma 4.1**: Cumulative step-size norm bounds $\|y^k - \hat{c}\| \le r \sum_{\ell=0}^{k-1} \sum_{n=0}^{N_\ell - 1} \beta_{\ell, n}$ (`Papers.arxiv_2502_03867.superiorizedDSAP_norm_sub_le`) and asymptotic target-set exclusion $y^* \notin D$ whenever $r \sum_{\ell=0}^\infty \sum_{n=0}^{N_\ell - 1} \beta_{\ell, n} < d(\hat{c}, D)$ (`Papers.arxiv_2502_03867.superiorizedDSAP_notMem_of_tendsto`, `Papers.arxiv_2502_03867.superiorizedDSAP_exists_limit_and_notMem` in `Papers/arxiv_2502_03867/NegativeCondition.lean`), including specialization to $D = C_{\min}$ and the $r = 1$ boundary (`Papers.arxiv_2502_03867.superiorizedDSAP_not_mem_constrainedMinSet`, `Papers.arxiv_2502_03867.superiorizedDSAP_init_mem_of_r_eq_one`).
   - **Corollary 4.3 & Remark 4.4**: Necessary initialization distance lower bound $(d(\hat{c}, D) B^{-1} - 1) B_0 \le \|y^0 - \hat{c}\|$ for convergence to $D$ and to $C_{\min}$ (`Papers.arxiv_2502_03867.superiorizedDSAP_necessary_init_bound`, `Papers.arxiv_2502_03867.superiorizedDSAP_necessary_init_bound_constrainedMinSet` in `Papers/arxiv_2502_03867/NegativeCondition.lean`).
   - **Example 4.5**: One-dimensional counterexample on $\mathbb{R}$ with $\phi(x) = x^2$, $N_k = 1$, $\beta_{k,0} = 2^{-k}$, and $y^0 \ge 13$, showing both that the initialization condition is not sufficient on $C = [0, 10]$ with $\hat{c} = 8$ ($y^k \to 9 \notin \{0\}$) and that failure of the step-size distance gap on $C = [0, 3 \cdot 2^{-1}]$ with $\hat{c} = 1$ still leaves $y^k \to 2^{-1} \notin \{0\}$ (`Papers.arxiv_2502_03867.example45_part1`, `Papers.arxiv_2502_03867.example45_part2` in `Papers/arxiv_2502_03867/Example45.lean`).
   - **Corollary 4.6**: Sublevel-set failure criterion forcing $\phi(y^*) > \phi(x^*)$ when $\|y^0 - \hat{c}\|$ lies strictly below the initialization threshold (4.12) for $D = \{c \in C \mid \phi(c) \le \phi(x^*)\}$ (`Papers.arxiv_2502_03867.superiorizedDSAP_exists_limit_gt_of_levelSet_bound`, `Papers.arxiv_2502_03867.superiorizedDSAP_gt_of_tendsto_of_levelSet_bound` in `Papers/arxiv_2502_03867/NegativeCondition.lean`).

3. **Same-Initialization Analysis (Section 5)**:
   - Proof that when the unperturbed DSAP orbit and the superiorized DSAP trajectory share the same initial point $x^0 = y^0$, nonexpansiveness toward $\hat{c} \in C$ prevents the $k = 0$ sublevel-set inequality (4.12) from holding (`Papers.arxiv_2502_03867.not_levelSet_cond_of_unperturbedDSAP_same_init` in `Papers/arxiv_2502_03867/NegativeCondition.lean`), and formulation of the step-$1$ anchored same-initialization condition (`Papers.arxiv_2502_03867.superiorizedDSAP_gt_unperturbed_same_init_of_stepOne`).

## Section-to-Module Mapping

| Paper Section | Informal Content | Lean Module(s) |
|:--- |:--- |:--- |
| Sections 1–2 | Motivation, satisficing, and literature survey of applications | Narrative overview (`README.md`) |
| Subsection 3.1 (Definition 3.1, Algorithm 3.2) | Subdifferential nonemptiness, bounded perturbation resilience, superiorized process | `PaperLib/Optimization/FirstOrder/PerturbationResilience.lean`, `Papers/arxiv_2502_03867/Defs.lean` |
| Subsection 3.2 (Algorithm 3.3, Condition 3.4, Theorems 3.5–3.6) | Bounded regularity, string-averaging projections, DSAP convergence, Censor–Zaslavski dichotomy | `PaperLib/Optimization/FirstOrder/{BoundedRegularity,StringProjection,StringAveraging}.lean`, `Papers/arxiv_2502_03867/{Defs,FejerMonotonicity}.lean` |
| Section 4 (Lemma 4.1, Corollaries 4.3 and 4.6) | Negative condition, cumulative step bounds, necessary initialization bound, sublevel-set criterion | `Papers/arxiv_2502_03867/NegativeCondition.lean` |
| Section 4, Example 4.5 | Non-sufficiency counterexample regimes on $[0, 10]$ and $[0, 3 \cdot 2^{-1}]$ | `Papers/arxiv_2502_03867/Example45.lean` |
| Section 5 (Conclusion) | Same-initialization comparison ($x^0 = y^0$) and step-$1$ anchored condition | `Papers/arxiv_2502_03867/NegativeCondition.lean` |
| Formalization Notes | Statement discrepancies, counterexample witnesses, and amended statements | `## Formalization Notes` |
