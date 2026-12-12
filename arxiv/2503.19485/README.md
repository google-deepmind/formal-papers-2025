# A multiobjective approach to robust predictive control barrier functions for discrete-time systems (`arXiv:2503.19485v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A multiobjective approach to robust predictive control barrier functions for
discrete-time systems* (`arXiv:2503.19485v1`) by Alexandre Didier and Melanie N. Zeilinger.

A predictive control barrier function (PCBF) is the optimal value of a soft-constrained predictive
control problem. It can be used to steer a system back into a safe set while a primary objective is
optimised. The paper extends the method to systems with bounded disturbances by tightening the
constraints with a robust positive invariant set. It then merges the two optimisation problems of the
method into one, with a constraint on the decrease of the PCBF relative to a warmstart solution.

## Source & Attribution

- **Source:** <https://arxiv.org/abs/2503.19485v1>
- **Authors:** Alexandre Didier, Melanie N. Zeilinger
- **License of the paper:** [arXiv.org non-exclusive license to distribute 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/)
  (`arXiv-1.0`). The contributor of this package states that they hold the rights to the paper.
- **License of this formalization:** Apache-2.0

## Main Results

Line numbers refer to the LaTeX source `root.tex` of v1, and equation numbers to the compiled PDF.
All declarations are in the namespace `Papers.arxiv_2503_19485`.

| Source result | `root.tex` | Lean declaration | File |
| :--- | :--- | :--- | :--- |
| System (1), Assumption 1 | 92–112 | `RobustProblem` | [`Problem.lean`](Papers/arxiv_2503_19485/Problem.lean) |
| Definition 1 | 125–139 | `IsCBFWith`, `IsCBF`, `nextInf_le_iff` | [`CBF.lean`](Papers/arxiv_2503_19485/CBF.lean) |
| Assumptions 2, 3 and 4 | 159–204 | `RobustProblem` | [`Problem.lean`](Papers/arxiv_2503_19485/Problem.lean) |
| Robust PCBF (7) | 207–218 | `RobustProblem.IsFeasible`, `RobustProblem.h`, `RobustProblem.isLeast_h` | [`Problem.lean`](Papers/arxiv_2503_19485/Problem.lean) |
| Problem (8), Algorithm 1 | 220–244 | `RobustProblem.closedLoop`, `RobustProblem.exists_optimal_objective` | [`Robust.lean`](Papers/arxiv_2503_19485/Robust.lean) |
| $\mathcal{S} \subseteq \mathcal{X}$ | 308 | `RobustProblem.S_subset_constraints` | [`Problem.lean`](Papers/arxiv_2503_19485/Problem.lean) |
| Proof of Theorem 1, part 1 | 253–255 | `RobustProblem.continuous_h`, `RobustProblem.isCompact_D`, `RobustProblem.isCompact_S` | [`Problem.lean`](Papers/arxiv_2503_19485/Problem.lean) |
| Proof of Theorem 1, part 2, with (9) | 257–272 | `RobustProblem.isFeasible_warmstart`, `RobustProblem.exists_isOptimalSlack` | [`Warmstart.lean`](Papers/arxiv_2503_19485/Warmstart.lean), [`Robust.lean`](Papers/arxiv_2503_19485/Robust.lean) |
| Proof of Theorem 1, part 3 | 274–305 | `RobustProblem.exists_warmstart_decrease`, `RobustProblem.exists_closedLoop_decrease` | [`Warmstart.lean`](Papers/arxiv_2503_19485/Warmstart.lean), [`Robust.lean`](Papers/arxiv_2503_19485/Robust.lean) |
| **Theorem 1**, corrected | 246–248 | `RobustProblem.exists_isRobustlyAsymptoticallyStable` | [`Robust.lean`](Papers/arxiv_2503_19485/Robust.lean) |
| $h$ is a CBF, corrected | 250 | `RobustProblem.exists_isCBF_h` | [`Robust.lean`](Papers/arxiv_2503_19485/Robust.lean) |
| Assumption 5 | 315–321 | `RobustProblem.IsTerminalPolicy` | [`Multiobjective.lean`](Papers/arxiv_2503_19485/Multiobjective.lean) |
| Warmstart (10), corrected | 323–334 | `RobustProblem.wsStates`, `RobustProblem.wsInputs`, `RobustProblem.wsSlack`, `RobustProblem.wsTerminal` | [`Warmstart.lean`](Papers/arxiv_2503_19485/Warmstart.lean) |
| Problem (11), Algorithm 2 | 349–391 | `RobustProblem.IsRun`, `RobustProblem.exists_optimal_multiobjective` | [`Multiobjective.lean`](Papers/arxiv_2503_19485/Multiobjective.lean) |
| **Theorem 2**, corrected | 393–412 | `RobustProblem.exists_recursive_feasibility`, `RobustProblem.exists_convergence`, `RobustProblem.exists_run` | [`Multiobjective.lean`](Papers/arxiv_2503_19485/Multiobjective.lean) |

Theorems 1 and 2 are proved under a stronger assumption on the terminal set, see below.

`tube_isRobustlyAsymptoticallyStable` and `tube_exists_run_tendsto` in
[`Examples.lean`](Papers/arxiv_2503_19485/Examples.lean) apply Theorems 1 and 2 to a disturbed integrator
with $\mathcal{E} = [-1, 1]$, so their hypotheses can be satisfied. In this example $\mathcal{D}$ is larger than $\mathcal{S}$.

### Not formalized

- The numerical examples of Section 6 and the design procedures for $\mathcal{E}$, $\kappa$ and $h_f$.
- The nominal algorithm with (4) and (5), which is reviewed from earlier work. The claim that the
  nominal PCBF is a CBF is the case $\mathcal{E} = \{0\}$, $\kappa = 0$ of
  `RobustProblem.exists_isCBF_h`, for dynamics without influence of the disturbance.
- Remark 1, which compares the analysis with other approaches.

## Formalization Notes

### How the statements are read

- **Spaces.** States, inputs and disturbances are in arbitrary normed groups, and the constraint
  function has finitely many components. This includes $\mathbb{R}^n$ and $\mathbb{R}^m$.
- **Terminal function.** $h_f$ is evaluated at arbitrary predicted states in (7), so it is assumed to be
  defined and continuous everywhere and not only on $\mathcal{D}_f$.
- **Infima in (3a) and (3b).** The infimum is taken in the extended reals, and is $\infty$ if no input
  leads to $\mathcal{D}$. In (3b) the constraint $f(z,v,0) \in \mathcal{D}$ is added, because $h$ is only
  defined there. `nextInf_le_iff` shows that the infimum is attained.
- **Assumption 3.** The paper does not quantify $v$ and $w$. Here the condition is required for
  $v \in \mathcal{U} \ominus \kappa(\mathcal{E})$ and $w \in \mathcal{W}$, which is all that is used. The
  set $\mathcal{E}$ is assumed to be non-empty.
- **Robust asymptotic stability.** The paper gives no definition. `IsRobustlyAsymptoticallyStable`
  requires robust invariance of $\mathcal{S}$ and $\mathcal{D}$, stability, and convergence, for all
  disturbances in $\mathcal{W}$. $\lim_{k\to\infty} x_k \in \mathcal{S}$ is read as
  $\lVert x_k\rVert_{\mathcal{S}} \to 0$.
- **Choice of the solutions.** Algorithms 1 and 2 apply an optimal solution of (8) or (11) for a primary
  objective $J$. The theorems are proved for every feasible solution, and therefore for every $J$ and
  $p_k$. Optimal solutions exist if $J$ is continuous.
- **Runs of Algorithm 2.** The paper describes the closed loop by the inclusion (12) for the nominal
  state and the inputs. The slack variables are free optimisation variables in (11), so a run here also
  contains the chosen slack variables. In the first step, (11g) reads $\tilde h(\xi_0) \le h(x_0)$.
- **Rates.** The paper argues by contradiction. Here both theorems come with a bound
  $\lVert x_k\rVert_{\mathcal{S}} \le \beta(\lVert x_0\rVert_{\mathcal{S}}, k)$ with $\beta$ of class
  $\mathcal{KL}$, uniformly over the disturbances and the chosen solutions. The proof does not need
  continuity of the decrease $\Delta h$, which depends on the chosen optimal solution.

### Discrepancies in the source

The counterexamples are in [`Examples.lean`](Papers/arxiv_2503_19485/Examples.lean).

1. **Theorems 1 and 2 need a stronger assumption** (lines 203, 246, 393). Assumption 4 requires
   $\mathcal{S}_f \subseteq \overline{\mathcal{X}}_{N-1}(0) \ominus \mathcal{E}$, that is
   $c_x(z + e) \le -\Delta_{N-1}$ for $z \in \mathcal{S}_f$ and $e \in \mathcal{E}$. If equality occurs,
   both theorems can fail for every $\alpha_f > 0$. The example is $f(x,u,w) = x - 2ux + ux^3$ with
   $\mathcal{U} = \{0, 1\}$, $\mathcal{E} = \{0\}$, $\kappa = 0$, $N = 2$, $\Delta_1 = 1$,
   $h_f(x) = |x|$ and $c_x(x) = \max\{x, |x| - 1\} - 1$. There is a state $-r \in \mathcal{D} \setminus
   \mathcal{S}$ in which Algorithm 1 stays forever for every objective $J$ (`closedLoop_waiting`,
   `not_isRobustlyAsymptoticallyStable_waiting`). Algorithm 2 can stay there as well, for every
   $c_\alpha \in [0, 1)$ (`exists_run_not_tendsto_waiting`). The step which fails is the positivity of the
   decrease $\Delta h$, which is cited from earlier work. The theorems are proved here if
   $c_x(z + e) < -\Delta_{N-1}$ holds strictly (`RobustProblem.StrictTerminal`). Continuity of $h$,
   compactness of $\mathcal{S}$ and $\mathcal{D}$, and feasibility of (7), (8) and of the warmstart
   sequence are proved without this hypothesis.
2. **Size of $\alpha_f$** (lines 246, 393). The theorems do not mention a condition on $\alpha_f$. They are
   proved here for all sufficiently large $\alpha_f$. The bound does not depend on the disturbances, on
   $\pi_f$ or on $c_\alpha$.
3. **Candidate and warmstart slacks for $i \le N - 2$** (lines 264, 329). They are printed as
   $\max(0, \xi_{i|k} + (\Delta_i - \Delta_{i+1})\mathbf{1})$. As $\tilde z_{i|k+1} = z_{i+1|k}$, the slack
   $\xi_{i+1|k}$ has to be used, as in the later formula for the decrease.
4. **Candidate and warmstart slacks for $i = N - 1$** (lines 265, 330). They are printed as
   $\max(0, c_x(z_{N|k}) + \Delta_{N-1}\mathbf{1})$. The constraints (7e) and (11e) are tightened by
   $\mathcal{E}$, so $c_x(z_{N|k})$ has to be replaced by $\max_{e \in \mathcal{E}} c_x(z_{N|k} + e)$. The
   slacks in the proof of continuity (line 253) need the same change.
5. **Misprints.** The nominal system (2) (line 119) reads $z_k = f(z_k, v_k, 0)$ in place of
   $z_{k+1} = f(z_k, v_k, 0)$. Assumption 5 (lines 318–319) uses $h$ in place of $h_f$, and does not say that
   $\pi_f(z) \in \mathcal{U} \ominus \kappa(\mathcal{E})$. The sum in the definition of $\tilde h$ in
   Section 5 (line 346) ends at $N - 2$ in place of $N - 1$. In (12) (line 371), $\kappa(x_k, z^*_{0|k})$ stands for
   $\kappa(x_k - z^*_{0|k})$.

Items 3 to 5 are corrected in the Lean statements. That the printed formulas in items 3 and 4 fail is
argued here in words and is not machine-checked.
