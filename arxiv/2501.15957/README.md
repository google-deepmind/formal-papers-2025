# Inverse Reinforcement Learning via Convex Optimization (`arXiv:2501.15957v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hao Zhu, Yuan Zhang, and Joschka Boedecker, *Inverse Reinforcement Learning via Convex Optimization* (`arXiv:2501.15957v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes regarding compiled statements in Hao Zhu, Yuan Zhang, and Joschka Boedecker, *Inverse Reinforcement Learning via Convex Optimization* (`arXiv:2501.15957v2`, `main.tex`).

### 1. Invertibility of $I - \gamma \tilde{P}_{a^\star}$ for Subgoal Submatrices (Section 2.5, `main.tex` line 205)

- **Source statement**: In Section 2.5 (`main.tex`, lines 204–205), after noting that rows of a principal submatrix $\tilde{P}_a$ restricted to visited states $\mathcal{S}_j$ may fail to sum to $1$, the text states that *"it can also cause severe issues when the matrix $I - \gamma \tilde{P}_{a^\star}$ is not invertible."*
- **Note**: Under the standing assumptions of Section 2.1 (`main.tex`, lines 54–61) that $P_{a^\star}$ has nonnegative entries with row sums equal to $1$ (`P aStar ∈ Matrix.rowStochastic ℝ S`) and $\gamma \in [0, 1)$, every principal submatrix $\tilde{P}_{a^\star}$ is entrywise nonnegative with row sums at most $1$. Consequently, its $\ell_\infty$-operator norm satisfies $\lVert \gamma \tilde{P}_{a^\star} \rVert_\infty \le |\gamma| < 1$, so the Neumann series $\sum_{k=0}^\infty \gamma^k \tilde{P}_{a^\star}^k$ converges and $I - \gamma \tilde{P}_{a^\star}$ is **always** invertible—even when $\tilde{P}_{a^\star}$ contains zero rows. Barrier row-renormalization (lines 206–210) is therefore needed to restore unit row sums ($\tilde{P}_a \mathbf{1} = \mathbf{1}$) and exact MDP constant-reward invariance rather than to repair singularity of $I - \gamma \tilde{P}_{a^\star}$.
- **Formalization**:
  - `Papers.arxiv_2501_15957.isUnit_one_sub_smul_subgoalSubmatrix` and `Papers.arxiv_2501_15957.not_exists_singular_subgoalSubmatrix` (`Papers/arxiv_2501_15957/Subgoal.lean`) prove that no row-stochastic MDP and discount factor $\gamma \in [0, 1)$ can ever yield a non-invertible submatrix resolvent $I - \gamma \tilde{P}_{a^\star}$.
  - `Papers.arxiv_2501_15957.witnessMdp3` (`Papers/arxiv_2501_15957/Examples.lean`) gives an explicit three-state deterministic MDP where restricting to $\mathcal{S}_j = \{0, 1\}$ produces $\tilde{P}_{a^\star} = 0$ (`witnessMdp3_subgoalSubmatrix_true_not_mem_rowStochastic`), yet $I - \tfrac{1}{2}\tilde{P}_{a^\star} = I$ is invertible (`witnessMdp3_isUnit_one_sub_smul_subgoalSubmatrix`) before barrier renormalization (`witnessMdp3_subgoalNormalizedP_true_eq_one`).

### 2. Subgoal Partition Index Range Typo (Section 2.5, `main.tex` line 184)

- **Source statement**: In `main.tex`, line 182 indexes the $p$ trajectory segments as $\mathcal{D}_j$ for $j = 0, \ldots, p - 1$ (with $p + 1$ boundary indices $t_0, \ldots, t_p$), whereas line 184 writes $j = 0, \ldots, p$.
- **Resolution**: Formalized with `j : Fin p` and boundary map `t : Fin (p + 1) → ℕ` in `Papers/arxiv_2501_15957/Subgoal.lean` (`subgoalSegment`, `flatten_ofFn_subgoalSegment_eq_self`).

## Source & Attribution

- **Title**: *Inverse Reinforcement Learning via Convex Optimization*
- **Author(s)**: Hao Zhu, Yuan Zhang, Joschka Boedecker
- **Copyright**: Copyright © 2025 Hao Zhu, Yuan Zhang, Joschka Boedecker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15957 (`arXiv:2501.15957v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical statements, definitions, formulations, and proofs in `main.tex` (`arXiv:2501.15957v2`) are formalized under standard Lean axioms inside `namespace Papers.arxiv_2501_15957`:

- **MDP foundations and convex IRL formulation** (Sections 2.1–2.2): resolvent invertibility of $I - \gamma P_{a^\star}$ for row-stochastic $P_{a^\star}$ and $|\gamma| < 1$, unique discounted value function $v = (I - \gamma P_{a^\star})^{-1} r$, bridge to `PMF`-based `ProbabilityTheory.policyValue` and `ProbabilityTheory.optValue`, row-wise action permutation reducing general policies $\pi : \mathcal{S} \to \mathcal{A}$ to a constant action $a^\star$, three-way Bellman optimality equivalence, feasible sets (both symmetric box $-r^{\max} \le r \le r^{\max}$ and nonnegative box $0 \le r \le r^{\max}$), feasibility of constant reward vectors, convexity and compactness of the feasible set, convexity/continuity/positive homogeneity of $J(r)$ and $J(r) + \lambda \lVert r \rVert_1$, and existence of global minimizers.
- **Hyperparameter selection and bisection auto-tuning** (Section 2.3 and Appendix A): characterization of $\partial \lVert \cdot \rVert_1(0)$ and $\partial(\lambda \lVert \cdot \rVert_1)(0)$, nonemptiness and compactness of $\partial J(0)$, critical threshold $\lambda^{\max} = \inf_{z \in \partial J(0)} \lVert z \rVert_\infty$ via the Moreau–Rockafellar subdifferential sum rule, optimality of $r = 0$ for $\lambda \ge \lambda^{\max}$, existence of negative objective values for $0 \le \lambda < \lambda^{\max}$, positive $r^{\max}$-scaling invariance preserving support, unboundedness below without box bounds, and monotonicity/bisection invariants for the Appendix A auto-tuning procedure.
- **Regularized epigraph LP reformulation** (Section 2.4): equivalence of the epigraph linear program over $(r, s)$ with $2|\mathcal{S}||\mathcal{A}|$ inequality constraints to the original convex IRL problem (feasible projections, optimal slack $s^\star(r)$, minimizer correspondence, and equal optimal values), as well as entrywise nonpositivity $s \le 0$ at optimality and invariance under adjoining $s \le 0$.
- **Trajectory subgoal relaxation and barrier renormalization** (Section 2.5): contiguous trajectory segmentation, visited-state subsets $\mathcal{S}_j$, restricted transition submatrices $\tilde{P}_a$, unconditional Neumann-series invertibility of $I - \gamma \tilde{P}_{a^\star}$ for $|\gamma| < 1$ (see `## Formalization Notes`), row-wise barrier renormalization restoring row-stochasticity (including self-loops on zero rows), and transfer of all CIRL, threshold, bisection, and epigraph LP theorems to normalized subgoals.
- **Gridworld environments and non-vacuity / sharpness witnesses** (Section 4): general $H \times W$ five-action noisy gridworld transition kernels (`16 \times 16` and `48 \times 48` instances at $10\%$ action noise) together with concrete `Fin 2` and `Fin 3` witnesses verifying exact resolvent inversion, threshold attainment, strict separation between constrained and unconstrained critical thresholds, and zero-row submatrix behavior.

Empirical runtime benchmarks and numerical solver output plots (Figures 1–2 in Section 4) are experimental measurements rather than mathematical theorems; the underlying $16 \times 16$ and $48 \times 48$ gridworld MDPs and optimization formulations are formalized in `Examples.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2501_15957.lean`](Papers/arxiv_2501_15957/) | Root export module for `Papers.arxiv_2501_15957`. |
| [`Defs.lean`](Papers/arxiv_2501_15957/Defs.lean) | Sections 2.1–2.2: discounted MDP resolvent and value function, `PMF` policy/optimal value bridge, policy reindexing, Bellman optimality equivalence, CIRL feasible sets, objectives $J(r)$ and $J(r) + \lambda \lVert r \rVert_1$, convexity, compactness, and minimizer existence. |
| [`Hyperparameters.lean`](Papers/arxiv_2501_15957/Hyperparameters.lean) | Section 2.3 and Appendix A: subdifferentials of $\lVert \cdot \rVert_1$ and $J$ at $0$, $\lambda^{\max}$ threshold theorem via Moreau–Rockafellar sum rule, $r^{\max}$ scaling invariance, unboxed unboundedness, and bisection auto-tuning invariants. |
| [`EpigraphLP.lean`](Papers/arxiv_2501_15957/EpigraphLP.lean) | Section 2.4: epigraph LP formulation, $2\lvert\mathcal{S}\rvert\lvert\mathcal{A}\rvert$ constraint count, minimizer and optimal-value equivalence, and $s \le 0$ slack nonpositivity at optimality. |
| [`Subgoal.lean`](Papers/arxiv_2501_15957/Subgoal.lean) | Section 2.5: trajectory partitioning, visited-state submatrices $\tilde{P}_a$, unconditional invertibility of $I - \gamma \tilde{P}_{a^\star}$, barrier row-renormalization, and transfer of CIRL/LP/threshold theorems to subgoals. |
| [`Examples.lean`](Papers/arxiv_2501_15957/Examples.lean) | Section 4: parametric five-action noisy gridworld (`16 \times 16` and `48 \times 48` instances) and concrete `Fin 2` / `Fin 3` non-vacuity and sharpness witnesses. |
