# Linear, Nested, and Quadratic Ordered Measures (`arXiv:2503.18097`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victor Blanco, Miguel A. Pozo, Justo Puerto, and Alberto Torrejon,
*"Linear, nested, and quadratic ordered measures: Computation and incorporation into optimization
problems"* (`arXiv:2503.18097`, 2025-03-23), inside `namespace Papers.arxiv_2503_18097`.

## Formalization Notes

Formalization notes documenting statement discrepancies encountered while formalizing Victor Blanco,
Miguel A. Pozo, Justo Puerto, and Alberto Torrejon, *"Linear, nested, and quadratic ordered
measures: Computation and incorporation into optimization problems"* (`arXiv:2503.18097`,
2025-03-23). Every item below cites the compiled TeX source (`template.tex`) and links directly to
a compiling Lean counterexample on canonical carriers (`Fin n → ℝ` and `Matrix (Fin n) (Fin n) ℝ`)
in [`Errata.lean`](Papers/arxiv_2503_18097/Errata.lean) as well as the corresponding amended statement.

### 1. Quantile LP Formulation (Theorem 1, Formulation (13), Section 3.1)

- **Note**: With 1-indexed $k \in \{1, \dots, n\}$, Formulation (13) sets the quantile
  level to $\tau_k = k / n$ (corresponding to `(k.val + 1 : ℝ) / n` in 0-indexed `Fin n`), which
  evaluates $\min_\gamma \mathcal{L}_{k/n}(x, \gamma) + (1 - k/n) \sum_i x_i = S_{k+1}(x)$
  ($S_{n+1} := 0$) rather than $S_k(x)$, and sets dual bounds $-k/n \le \alpha_{ik} \le 1 - k/n$
  rather than $\tau_k - 1 \le \alpha_{ik} \le \tau_k$.
- **Counterexamples**: [`erratum_theo_L_q_mean_fin2`](Papers/arxiv_2503_18097/Errata.lean) (`x = ![1, 1]`,
  `lam = ![1/2, 1/2]`: literal formulation attains `1 / 2 ≠ 1 = lMeasure x lam`),
  [`erratum_theo_L_q_max_fin2`](Papers/arxiv_2503_18097/Errata.lean) (`x = ![1, 10]`, `lam = ![0, 1]`: literal formulation
  attains `0 ≠ 10 = lMeasure x lam`), and [`erratum_alpha_bounds_fin3`](Papers/arxiv_2503_18097/Errata.lean) (`x = ![0, 0, 3]`
  at `k = 2`: `-τ ≤ α ≤ 1 - τ` attains `1` vs. `2` under `τ - 1 ≤ α ≤ τ`).
- **Amended formalization**: `IsL3RepairedFeasible`, `l3RepairedObj`, and `isLeast_l3RepairedObj`
  in [`LinearMeasures.lean`](Papers/arxiv_2503_18097/LinearMeasures.lean) use 0-indexed `τ_k = (k.val : ℝ) / n` and dual
  bounds `τ_k - 1 ≤ α i k ≤ τ_k`.

### 2. Constant $c_3$ in the `Δ⁺`/`Δ⁻` Quantile Decomposition (Section 3.1)

- **Note**: The constant term $c_3$ stated after Formulation (13) writes
  $\sum_{k \in \Delta^+} \sum_i \Delta_k (1 - k/n) x_i - \sum_{k \in \Delta^-} \sum_i \Delta_k x_i$,
  omitting the $(1 - k/n)$ factor and reversing the sign on $\Delta^-$ relative to the constant
  term in (13a).
- **Counterexample**: [`erratum_c3_paper_fin2`](Papers/arxiv_2503_18097/Errata.lean) (`x = ![1, 10]`, `lam = ![1, 0]`:
  `l3PaperConst x lam = 11 / 2 ≠ 33 / 2 = c3Paper x lam`).
- **Amended formalization**: `l3ConstRepaired` and `lMeasure_eq_l3Plus_sub_l3Minus_add` in
  [`LinearMeasures.lean`](Papers/arxiv_2503_18097/LinearMeasures.lean).

### 3. Nonnegativity Restriction $\theta \ge 0$ in Nested Formulations (Theorem 2, Formulations (19) and (23), Section 3.2)

- **Note**: Constraints (19h) and (23h) require $\theta \ge 0$,
  which makes the feasible region empty whenever $\ell(x, \lambda) < 0$ (as also occurs in the
  Section 6.1 pentagon instance).
- **Counterexample**: [`erratum_thr_nested1_empty_fin2`](Papers/arxiv_2503_18097/Errata.lean) (`x = ![-1, -1]`,
  `lam = ![1/2, 1/2]`: `lMeasure x lam = -1` and `¬ ∃ θ t v d, IsN1PaperFeasible x lam θ t v d`).
- **Amended formalization**: `IsN1RepairedFeasible`, `isLeast_n1Repaired`, `IsN2RepairedFeasible`,
  and `isLeast_n2Repaired` in [`NestedMeasures.lean`](Papers/arxiv_2503_18097/NestedMeasures.lean) quantify over
  `θ : ℝ`, with conditional variants `isLeast_n1Repaired_nonneg` and `isLeast_n2Repaired_nonneg`
  when `0 ≤ lMeasure x lam`.

### 4. Inverted Dual Signs in Nested Quantile Formulation (Theorem 3, Formulation (23), Section 3.2)

- **Note**: In addition to the quantile indexing, dual bounds, and $\theta \ge 0$ constraint
  above, (23b) and (23c) carry inverted signs on the $\alpha$-sums
  (`+ ∑_{Δ⁻}` and `- ∑_{Δ⁺}`), decoupling $\theta$ from $\ell(x, \lambda)$ even when
  $\ell(x, \lambda) \ge 0$.
- **Counterexamples**: [`erratum_thr_nested2_paper_fin2`](Papers/arxiv_2503_18097/Errata.lean) (`x = ![1, 1]`,
  `lam = ![1/2, 1/2]`: pins $\theta = 1/2 \neq 1$) and [`erratum_thr_nested2_sign_flip_fin3`](Papers/arxiv_2503_18097/Errata.lean)
  (`x = ![0, 3, 3]`, `lam = ![0, 0, 1]`, $\rho(x, \theta) = -\theta$: isolating the sign flip
  alone permits $\theta = 4$ and objective $-4 < -3$).
- **Amended formalization**: `IsN2RepairedFeasible` and `isLeast_n2Repaired` in
  [`NestedMeasures.lean`](Papers/arxiv_2503_18097/NestedMeasures.lean).

### 5. Normalization Factor $1 / n$ in `MeanAD` Bilevel Objective (Example 1, Formulation (25), Section 3.2)

- **Note**: In Example 1 (objective (25a)), the objective omits the $1/n$ denominator
  from the definition of MeanAD in Table 2.
- **Counterexample**: [`erratum_meanAD_missing_inv_n_fin2`](Papers/arxiv_2503_18097/Errata.lean) (`x = ![0, 2]`,
  `lam = ![1/2, 1/2]`: `MeanAD = 1 ≠ 2`).
- **Amended formalization**: `meanAD`, `meanADSOS1Obj`, and `isLeast_meanADSOS1_bilevel` in
  [`NestedMeasures.lean`](Papers/arxiv_2503_18097/NestedMeasures.lean).

### 6. Global vs. Weyl-Chamber Convexity of Quadratic Ordered Measures (Section 4)

- **Note**: Section 4 states that $x \mapsto \mathrm{QO}(x, M)$ is convex on $\mathbb{R}^n$
  if and only if $M \succeq 0$. While $M \succeq 0$ implies convexity on each monotone Weyl chamber
  $\{x \mid \mathrm{Monotone}(x \circ \sigma)\}$, global convexity on $\mathbb{R}^n$ can fail even
  for strictly positive definite diagonal matrices $M$.
- **Counterexamples**: [`erratum_qMeasure_posDef_not_convex`](Papers/arxiv_2503_18097/Errata.lean) (`M = diag(4, 1)` is
  positive definite yet `qMeasure ![0, 2] M = 4`, `qMeasure ![2, 0] M = 4`, and
  `qMeasure ![1, 1] M = 5`) and [`not_convexOn_qMeasure_univ_fin2`](Papers/arxiv_2503_18097/QuadraticMeasures.lean)
  (`M = diag(1, 0)`).
- **Amended formalization**: `convexOn_qMeasure_monotone`, `strictConvexOn_qMeasure_monotone`, and
  `convexOn_qMeasure_perm` in [`QuadraticMeasures.lean`](Papers/arxiv_2503_18097/QuadraticMeasures.lean).

### 7. Boundary Index in $(r, s)$-Winsorized Variance Matrix (Example 5, Equation (28), Section 4)

- **Note**: In Example 5, the off-diagonal case for the upper winsorized boundary entry
  prints $j = n - 1$ instead of $j = n - s$ ($n - s - 1$ in 0-based indexing).
- **Counterexample**: [`erratum_winsorizedVariance_fin6`](Papers/arxiv_2503_18097/Errata.lean) (`n = 6`, `r = 1`, `s = 2`,
  `x = ![0, 1, 2, 3, 4, 5]`: `17 / 6 ≠ 29 / 6`).
- **Amended formalization**: `winsorizedVarianceMatrix` and `winsorizedVariance_eq_qMeasure` in
  [`QuadraticMeasures.lean`](Papers/arxiv_2503_18097/QuadraticMeasures.lean).

### 8. Table 1 Location Weights (Table 1, Section 2)

- **Weighted mean**: Setting $\lambda_k = w_k / \sum_i w_i$ yields $(\sum_i w_i x_i) / \sum_i w_i$
  when `Monotone x` (`lMeasure_weightedMean_of_monotone`), whereas for unsorted inputs `lMeasure`
  multiplies $\lambda_k$ against `TauCeti.orderStatistic k x`.
  - **Counterexample**: [`erratum_weightedMean_unsorted_fin2`](Papers/arxiv_2503_18097/Errata.lean) (`w = ![1, 0]`,
    `x = ![10, 0]`: `0 ≠ 10`).
- **$(r, s)$-mid mean**: The printed formula sums $i = n - s, \dots, n$ ($s + 1$ terms), whereas
  the weight vector assigns $1/s$ to the $s$ largest order statistics ($n - s + 1, \dots, n$).
  - **Counterexample**: [`erratum_table1_midMean_fin3`](Papers/arxiv_2503_18097/Errata.lean) (`n = 3`, `r = 1`, `s = 1`,
    `x = ![1, 2, 10]`: `13 ≠ 11`).
  - **Amended formalization**: `midMeanWeights` and `lMeasure_midMeanWeights` in [`Defs.lean`](Papers/arxiv_2503_18097/Defs.lean).

### 9. Table 2 Interquantile Range Sign (Table 2, Section 2)

- **Note**: For $r < s$, the printed expression reads $x_{(r)} - x_{(s)}$ (nonpositive),
  opposite in sign to the $\lambda$-vector assigning $-1$ at $r$ and $+1$ at $s$.
- **Counterexample**: [`erratum_table2_iqr_sign_fin2`](Papers/arxiv_2503_18097/Errata.lean) (`x = ![1, 5]`, `r = 0 < 1 = s`:
  `-4 ≠ 4`).
- **Amended formalization**: `interquantileRangeWeights` and `lMeasure_interquantileRangeWeights` in
  [`Defs.lean`](Papers/arxiv_2503_18097/Defs.lean).

## Source & Attribution

- **Title**: *Linear, nested, and quadratic ordered measures: Computation and incorporation into optimization problems*
- **Author(s)**: Victor Blanco, Miguel A. Pozo, Justo Puerto, Alberto Torrejon
- **Copyright**: Copyright © 2025 Victor Blanco, Miguel A. Pozo, Justo Puerto, Alberto Torrejon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.18097 (`arXiv:2503.18097v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, formulations, structural theorems, counterexamples, and optimization
case studies in Sections 2, 3, 4, and 6 of the compiled preprint (`template.tex` up to
`\end{document}`, excluding commented draft text) are formalized with zero `sorry`s and verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized**:
  - **Section 2**: Linear ordered measures (`lMeasure`), permutation invariance, continuity, and
    exact weight identities for Tables 1 and 2 (`location` and `dispersion` measures).
  - **Section 3.1**: Elementary mean/max/min LPs, assignment-based MILP (`IsOrderAssignment`,
    `l1Obj`), `k`-sum primal/dual LPs and `l2Obj`, sample `τ`-quantile loss and primal/dual LP
    duality (`exists_quantile_duality`), and repaired 0-indexed quantile LP (`l3RepairedObj`).
  - **Section 3.2**: Repaired single-level KKT reformulations (`IsN1RepairedFeasible`,
    `IsN2RepairedFeasible`), `meanAD` and `medianAD`, and `SOS1` absolute-deviation formulations.
  - **Section 4**: Quadratic (`qMeasure`) and combined linear–quadratic (`combinedQMeasure`)
    measures, matrix representations for squared deviation, mean squared deviation, sample variance,
    trimmed variance, and winsorized variance, quadratic integer (`q0Obj`) and McCormick-linearized
    (`qLinearizedObj`, `combinedQLinearizedObj`) formulations, matrix symmetrization, and
    Weyl-chamber convexity vs. global non-convexity.
  - **Section 6**: Single-level embeddings and concrete criterion-separation theorems for
    (6.1) scenario analysis over nonnegative half-space polyhedra and the planar pentagon (`imgs/polyhedron.tex`),
    (6.2) the DFJ directed traveling salesman problem on an asymmetric 4-node graph and the
    8-node Euclidean graph (`imgs/graph_tsp.tex`), and
    (6.3) the weighted multicover set problem on the 6-item, 6-set instance (`imgs/wmcm_tikz.tex`,
    where the prose typo `$n = 10$` refers to the 6 depicted covering sets).
- **Not formalized**: Section 5 empirical solver runtime and accuracy benchmarking tables
  (`tab:results-Lmeasures`, `tab:results-nestedLmeasures`, `tab:results-Qmeasures`).
- **Statement discrepancies**: Minor indexing, sign, bound, and convexity discrepancies in the
  preprint are documented with verified counterexamples and amended formulations in
  `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2503_18097/Errata.lean). In Section 6.1, imposing $\theta \ge 0$
  in Formulation (19) causes the plotted nested `mean` and `median` points in
  `imgs/polyhedron_solutions.tex` to achieve $\ell(Cz, \lambda) = 0$; `pentagon_criterion_separation`
  certifies strict improvement of nested criteria at those plotted points alongside the exact
  unrestricted `IsLeast` global optima (`isLeast_pentagon_lMean`, `isLeast_pentagon_lMax`,
  `isLeast_pentagon_lMedian`).

## Module Map

| Module | Source Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2503.18097.lean`](Papers/arxiv_2503_18097/) | Umbrella | Public export of all submodules |
| [`Defs.lean`](Papers/arxiv_2503_18097/Defs.lean) | Sec. 2, 3.1, 3.2, 4 | `lMeasure`, `kSum`, `lDelta`, `nestedMeasure`, `qMeasure`, `combinedQMeasure`, Tables 1–2 |
| [`OrderAssignment.lean`](Papers/arxiv_2503_18097/OrderAssignment.lean) | Sec. 3.1, 4 | `IsOrderAssignment`, `Equiv.Perm.permMatrix` characterization, `l1Obj` |
| [`LinearMeasures.lean`](Papers/arxiv_2503_18097/LinearMeasures.lean) | Sec. 3.1 | `k`-sum LPs, `l2Obj`, `quantileLoss` LP duality, `l3RepairedObj` |
| [`NestedMeasures.lean`](Papers/arxiv_2503_18097/NestedMeasures.lean) | Sec. 2, 3.2 | `IsN1RepairedFeasible`, `IsN2RepairedFeasible`, `meanAD`, `medianAD`, `SOS1` formulations |
| [`QuadraticMeasures.lean`](Papers/arxiv_2503_18097/QuadraticMeasures.lean) | Sec. 2, 4 | Variance matrices, `q0Obj`, McCormick `qLinearizedObj`, Weyl-chamber convexity |
| [`ScenarioLP.lean`](Papers/arxiv_2503_18097/ScenarioLP.lean) | Sec. 6.1 | `nonnegHalfspacePolyhedron`, LP embeddings, pentagon H/V equivalence & optima |
| [`TravelingSalesman.lean`](Papers/arxiv_2503_18097/TravelingSalesman.lean) | Sec. 6.2 | `IsTSPTourArcs`, Hamilton-cycle equivalence, `Fin 4` optima, 8-node Euclidean separation |
| [`WeightedMulticover.lean`](Papers/arxiv_2503_18097/WeightedMulticover.lean) | Sec. 6.3 | `IsWMCSPFeasible`, set-family equivalence, 6-set global `ℓ-mean` optimum & separation |
| [`Errata.lean`](Papers/arxiv_2503_18097/Errata.lean) | Sec. 2–4 | Verified counterexamples for preprint statement discrepancies |
