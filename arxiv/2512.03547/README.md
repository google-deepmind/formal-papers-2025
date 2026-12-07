# Learning-Based Hierarchical Approach for Fast Mixed-Integer Optimization (`arXiv:2512.03547`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefan Clarke and Bartolomeo Stellato, *Learning-Based Hierarchical Approach for Fast Mixed-Integer Optimization* (`arXiv:2512.03547`).

## Formalization Notes

This file documents mathematical discrepancies identified during the Lean 4 formalization of
compiled `main_arxiv.tex` (`arXiv:2512.03547`: Stefan Clarke and
Bartolomeo Stellato, *Learning-Based Hierarchical Approach for Fast Mixed-Integer Optimization*).
Every entry below includes a compiling Lean 4 counterexample on genuine objects satisfying all
standing assumptions of the paper, together with the corresponding amended statement.

### 1. Exposed-Point Hypothesis in Lemma 3.1 and Proof of Theorem 3.1(4)

- **Source location**: `main_arxiv.tex` (`arXiv:2512.03547`),
  `Lemma 3.1` statement (lines 605–610) and proof (lines 616, 618), and `Theorem 3.1(4)` statement
  and proof (lines 600, 655–660).
- **Note**: `Lemma 3.1` assumes that `xStar` is an extreme point of a compact set
  `X ⊆ ℝ^n` and that `g` satisfies Assumption 3.1. On line 616, the proof
  asserts the existence of `cTilde ∈ ℝ^n` such that `xStar` is the unique minimizer of
  `x ↦ cTilde ⬝ᵥ x` on `X` (i.e., that `xStar` is an exposed point of `X`), and uses this unique
  minimization on line 618 to shrink sublevel sets `{x | cTilde ⬝ᵥ (x - xStar) ≤ δ}` to `{xStar}`.
  Even for compact convex sets in `ℝ²`, an extreme point need not be exposed, and the conclusion of
  `Lemma 3.1` can fail at a non-exposed extreme point. Because the proof of `Theorem 3.1(4)` in
  lines 655–660 invokes `Lemma 3.1`, that proof also does not apply directly at non-exposed extreme
  points.
- **Lean counterexample**: `Papers.arxiv_2512_03547.counterexample_lemma_sharpmin`
  ([`ExtremePointSeparation.lean`](Papers/arxiv_2512_03547/ExtremePointSeparation.lean)) constructs the compact convex
  2D stadium `stadiumSet` (`[-1, 0] × [0, 1] ∪ {(x₀, x₁) | 0 ≤ x₀ ∧ x₀² + (x₁ - 1/2)² ≤ 1/4}`)
  with smooth strictly convex cost `stadiumCost` (`g(x) = x₀² + x₁²`). The point `![0, 0]` is an
  extreme point of both `stadiumSet` and `convexHull ℝ stadiumSet`, satisfies `CostAssumption`, is
  not exposed (`∉ stadiumSet.exposedPoints ℝ`), and admits no `c : Fin 2 → ℝ` minimizing
  `x ↦ c ⬝ᵥ x` at `![0, 0]` while satisfying `g x - g ![0, 0] - 1 / 2 ≤ c ⬝ᵥ (x - ![0, 0])` on
  `stadiumSet`. In [`ExtremePointSeparation.lean`](Papers/arxiv_2512_03547/ExtremePointSeparation.lean),
  `counterexample_theorem_derivative5_noncompact` and
  `counterexample_theorem_derivative5_nonconvex_extremePoints` further verify that compactness of
  `X` and extremality in `convexHull ℝ X` (rather than `X` itself for nonconvex sets) cannot be
  omitted from `Theorem 3.1(4)`.
- **Amended statements**:
  - `lemma_sharpmin_repaired` ([`ExtremePointSeparation.lean`](Papers/arxiv_2512_03547/ExtremePointSeparation.lean))
    establishes `Lemma 3.1` under the exposed-point assumption `xStar ∈ X.exposedPoints ℝ`.
  - `exists_genLoss_lt_of_extremePoints_convexHull` (with specializations
    `exists_genLoss_lt_of_convex_extremePoints`, `exists_genLoss_lt_of_exposedPoints`, and
    `exists_gspoPlusLoss_lt_of_extremePoints_convexHull` in
    [`ExtremePointSeparation.lean`](Papers/arxiv_2512_03547/ExtremePointSeparation.lean)) gives a self-contained proof of
    `Theorem 3.1(4)` for every `xStar ∈ (convexHull ℝ X).extremePoints ℝ` on compact `X`, without
    requiring exposedness, by applying Hahn–Banach separation to `(xStar, -ε / 2)` and the compact
    convex hull of the truncated shifted hypograph.

### 2. Quantile Index in Lemma 4.1

- **Source location**: `main_arxiv.tex` (`arXiv:2512.03547`),
  `Lemma 4.1` statement and proof (lines 1013–1034).
- **Note**: For `α ∈ (0, 1)` and continuous i.i.d. random variables
  `X₁, …, X_n, X_{n+1}` in `[0, ∞]`, `Lemma 4.1` defines `Q` as the `⌈n α⌉ / n` quantile (the
  `⌈n α⌉`-th smallest value of `{X₁, …, X_n}`) and asserts
  `P(X_{n+1} ≤ Q) = 1 - ⌈n α⌉ / (n + 1)`. By symmetry of the `n + 1` ranks, `X_{n+1}` lies at or
  below the `q`-th smallest of the remaining `n` values exactly when `X_{n+1}` falls in the bottom
  `q` positions among all `n + 1` variables, which has probability `q / (n + 1)` rather than
  `1 - q / (n + 1)` (the proof in lines 1026–1028 also shifts indices when defining `E` and mixes
  bottom-`q` and top-`q` counts).
- **Lean counterexamples**: `Papers.arxiv_2512_03547.counterexample_lemma_rvorder` (valued in `ℝ`)
  and `Papers.arxiv_2512_03547.counterexample_lemma_rvorder_ennreal` (valued in `[0, ∞]` via
  `ℝ≥0∞`, both in [`Conformal.lean`](Papers/arxiv_2512_03547/Conformal.lean)) take `n = 2`, `α = 1 / 4`, and i.i.d.
  `Uniform(0, 1)` draws. Here `⌈2 * (1 / 4)⌉₊ = 1`, and the `1`-st smallest order statistic
  (`TauCeti.orderStatistic ⟨0, _⟩`) achieves coverage `1 / 3 ≠ 2 / 3 = 1 - 1 / 3`.
- **Amended statements**: `lemma_rvorder_repaired_ge` ([`Conformal.lean`](Papers/arxiv_2512_03547/Conformal.lean)) proves
  the unconditional lower bound `1 - ⌈n * α⌉₊ / (n + 1) ≤ P(X_{n+1} ≤ Q)` at the
  `(n + 1 - ⌈n * α⌉₊)`-th smallest order statistic (`TauCeti.orderStatistic ⟨n - ⌈n * α⌉₊, _⟩`),
  and `lemma_rvorder_repaired` proves exact equality when the marginal law is atomless
  (`[NullSingletonClass ν]`).

### 3. Quantile Index and Atomlessness Hypothesis in Theorem 4.1

- **Source location**: `main_arxiv.tex` (`arXiv:2512.03547`),
  `Theorem 4.1` statement and proof (lines 995–1010, 1035–1050).
- **Note**:
  1. Following `Lemma 4.1`, `Theorem 4.1` defines `ν_α = ⌈M α⌉ / (M + 1)` and selects
     `q_α = Φ_{[ν_α (M + 1)]} = Φ_{[⌈M α⌉]}` (lines 1003–1004), giving coverage `⌈M α⌉ / (M + 1)`
     rather than `1 - ⌈M α⌉ / (M + 1)` even for atomless conformal scores.
  2. Even with the repaired index `M + 1 - ⌈M α⌉`, `Theorem 4.1` states exact equality without
     requiring the distribution of the conformal score `Φ(θ)` to be atomless (`NullSingletonClass`).
     Although `θ ~ ϑ` may have a continuous distribution, ties in `Φ` (for example, `h(θ) = l(θ)`
     making `Φ(θ) = 0` everywhere) cause coverage to equal `1` rather than `1 - ⌈M α⌉ / (M + 1)`.
- **Lean counterexamples**:
  - `Papers.arxiv_2512_03547.counterexample_thm_conformal` ([`Conformal.lean`](Papers/arxiv_2512_03547/Conformal.lean))
    instantiates `M = 2`, `α = 1 / 4`, i.i.d. `θᵢ ~ Uniform(0, 1)`, `l = 0`, `u = 2`, `z = 1`,
    `φ = artanhScaleENN`, and `h(θ) = 2 * tanh(clamp_{[0, 1]}(θ) * artanh(1 / 2))`; the induced
    score law satisfies `NullSingletonClass`, yet `Φ_{[⌈M α⌉]}` gives coverage `1 / 3 ≠ 2 / 3`.
  - `Papers.arxiv_2512_03547.counterexample_thm_conformal_discrete`
    ([`Conformal.lean`](Papers/arxiv_2512_03547/Conformal.lean)) takes the same continuous `Uniform(0, 1)` parameter
    distribution (`NullSingletonClass ν`) and repaired quantile `conformalQuantile`, setting
    `h = l = 0` so every score is `0` and coverage equals `1 ≠ 2 / 3`.
- **Amended statements**: `thm_conformal_repaired_ge` ([`Conformal.lean`](Papers/arxiv_2512_03547/Conformal.lean)) proves
  the unconditional lower bound `1 - ⌈M * α⌉₊ / (M + 1) ≤ P(Φ_{M+1} ≤ q_α)` using
  `conformalQuantile` (the `(M + 1 - ⌈M * α⌉₊)`-th smallest score), and `thm_conformal_repaired`
  proves exact equality under `[NullSingletonClass (Measure.map score ν)]`.

### 4. Bound Formula Inversion in Step 6 of Algorithm 1

- **Source location**: `main_arxiv.tex` (`arXiv:2512.03547`),
  `Algorithm 1`, line 1091 (and line 1105).
- **Note**: Given a threshold `q` such that `φ_{l,u}(h(θ)) / φ_{l,u}(z(θ)) ≤ q` with high
  probability, isolating `z(θ)` using monotonicity of `φ_{l,u}` gives
  `φ_{l,u}(h(θ)) / q ≤ φ_{l,u}(z(θ))`, so a valid lower bound is
  `ω(θ) = φ_{l,u}⁻¹(φ_{l,u}(h(θ)) / q) ≤ z(θ)`. Line 1091 of `Algorithm 1` instead sets
  `ω(θ) ← φ_{l,u}⁻¹(q · φ_{l,u}(h(θ)))`, multiplying by `q` rather than dividing by `q`. Whenever
  `q > 1`, multiplying shifts `ω(θ)` above `h(θ)` and can violate `ω(θ) ≤ z(θ)`.
- **Lean counterexample**: `Papers.arxiv_2512_03547.counterexample_alg1_mul`
  ([`Conformal.lean`](Papers/arxiv_2512_03547/Conformal.lean)) shows at `l = 0`, `u = 10`, `h = 5`, `z = 2`, `q = 3` that
  `artanhScale 0 10 5 / artanhScale 0 10 2 ≤ 3` holds, while
  `z = 2 < artanhScaleInv 0 10 (3 * artanhScale 0 10 5)`.
- **Amended statements**: `conformalLowerBound` ([`Conformal.lean`](Papers/arxiv_2512_03547/Conformal.lean)) defines
  `φ⁻¹ l u (φ l u h / q)` for `0 < q < ⊤` while handling `q = 0` and `q = ⊤` explicitly on `ℝ≥0∞`;
  `conformalLowerBound_le_of_score_le`, `conformalLowerBound_le_of_conformalScore_le`, and
  `alg1_conformalLowerBound_prob_ge` ([`Conformal.lean`](Papers/arxiv_2512_03547/Conformal.lean)), together with the general
  monotonic scaling theorems `conformalLowerBound_le_of_conformalScore_le_general`,
  `alg1_conformalLowerBound_prob_ge_general`, and `alg1_hierarchicalProgram_conformalLowerBound_prob_ge`
  ([`ConformalBounds.lean`](Papers/arxiv_2512_03547/ConformalBounds.lean)), prove deterministic and probabilistic lower-bound
  soundness `ω(θ) ≤ z(θ)`.

### 5. Uniqueness and Convexity Conditions in Table 1 for `Z`-Loss and `FY`-Loss

- **Source location**: `main_arxiv.tex` (`arXiv:2512.03547`),
  `Table 1` (`\label{tab:losses}`, lines 700–701) and `Section 3.4` (`\eqref{eq:genloss}`, lines 810, 815).
- **Note**:
  1. For `Z`-loss (`g(x) = 0`, `Ω(x) = 0`), Table 1 line 700 states that
     `\ell_Z(\hat{c}) = 0 \implies \ell_{\mathrm{SUB}}(\hat{c}) = 0` whenever `\hat{c} \neq 0`.
     However, `\ell_Z(\hat{c}) = 0` holds iff `x^\star \in \arg\min_{x \in X} \hat{c}^\top x`; when
     `\arg\min_{x \in X} \hat{c}^\top x` contains other points with strictly higher true cost,
     `\ell_{\mathrm{SUB}}(\hat{c}) > 0` even for `\hat{c} \neq 0`.
  2. For Fenchel–Young loss (`FY`, `g(x) = 0`, `Ω(x) = \|x\|_2^2`), Table 1 line 701 states
     `\ell_{FY}(\hat{c}) = 0 \implies \ell_{\mathrm{SUB}}(\hat{c}) = 0` unconditionally. While strict
     convexity of `Ω` forces uniqueness of the regularized minimizer on convex `X`, on non-convex
     binary feasible sets `X` distinct points can tie for the minimum of `\hat{c}^\top x + \|x\|_2^2`.
  3. Line 810 defines `\ell^{\Omega}_{\mathrm{GEN}}(\hat{c})` with `+\hat{c}^\top (x - x^\star)`
     rather than `-\hat{c}^\top (x - x^\star)`, so setting `Ω = 0` recovers `\ell_{\mathrm{GEN}}(-\hat{c})`
     rather than `\ell_{\mathrm{GEN}}(\hat{c})` (line 815).
- **Lean counterexamples**:
  - `Papers.arxiv_2512_03547.counterexample_table1_zeroLoss_nonzero`
    ([`SurrogateLoss.lean`](Papers/arxiv_2512_03547/SurrogateLoss.lean)) exhibits `unitSimplex2` with smooth strictly convex
    `quadraticCost2` and `cHat = ![0, 1] ≠ 0`, where `zeroLoss = 0` yet `suboptimalityLoss = 1 ≠ 0`.
  - `Papers.arxiv_2512_03547.counterexample_table1_fenchelYoung_nonconvex`
    ([`SurrogateLoss.lean`](Papers/arxiv_2512_03547/SurrogateLoss.lean)) exhibits the compact binary set `binaryCube2` with
    `quadraticCost2` and `Ω = sqNorm`, where `fenchelYoungLoss` vanishes at `-![-1, -1]` yet
    `nonlinearSuboptimalityLoss = 3 ≠ 0`.
  - `Papers.arxiv_2512_03547.counterexample_genloss_sign` ([`SurrogateLoss.lean`](Papers/arxiv_2512_03547/SurrogateLoss.lean))
    shows `genLoss` vanishes at `![-2, 1]` on `simplexVertices2` while `generalizedPenaltyLoss` with
    `Ω = 0` evaluates to `6 ≠ 0`.
- **Amended statements**: `suboptimalityLoss_eq_zero_of_zeroLoss_eq_zero_of_unique` establishes zero
  suboptimality loss for `Z`-loss under uniqueness of the upper minimizer, and
  `nonlinearSuboptimalityLoss_eq_zero_of_fenchelYoungLoss_neg_eq_zero` /
  `nonlinearSuboptimalityLoss_eq_zero_of_fenchelYoungLoss_sqNorm_neg_eq_zero` establish zero
  nonlinear suboptimality loss for `FY`-loss on bounded convex sets `X` with strictly convex `Ω`
  ([`SurrogateLoss.lean`](Papers/arxiv_2512_03547/SurrogateLoss.lean)).

## Source & Attribution

- **Title**: *Learning-Based Hierarchical Approach for Fast Mixed-Integer Optimization*
- **Author(s)**: Stefan Clarke, Bartolomeo Stellato
- **Copyright**: Copyright © 2025 Stefan Clarke, Bartolomeo Stellato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.03547 (`arXiv:2512.03547v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all mathematical definitions, assumptions, propositions, theorems, algorithms, and optimization problem formulations in compiled `main_arxiv.tex` (Sections 1.2, 2, 3, 4, and 5.1–5.3, plus Section 5 regret and conformal bound-quality metrics).
- **Excluded empirical material**: Experimental benchmark tables, neural network training setups, and Gurobi/SCIP runtime plots in Section 5 report empirical computational data rather than mathematical claims and are excluded.
- **Formalization notes**: Mathematical discrepancies in `arXiv:2512.03547` are documented with compiling Lean counterexamples and amended theorem statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| §1.2 (`sec:product`), §2 (`sec:setup`) | [`Setup.lean`](Papers/arxiv_2512_03547/Setup.lean) | Multi-factory production MIPs, parametric two-level programs (`HierarchicalProgram`, `DecomposableProgram`), recursive feasibility (`Assumption 2.1`), master/true-cost equivalence, suboptimality loss & bounds, worked binary example |
| §3.1–§3.5 (`sec:surrogate`, excl. Lemma 3.1 & Thm 3.1(4)) | [`SurrogateLoss.lean`](Papers/arxiv_2512_03547/SurrogateLoss.lean) | `Assumption 3.1` (`CostAssumption`), general surrogate loss `genLoss`, `Theorem 3.1(1)–(3)` (convexity, exact/`ε`-subgradients, zero-loss optimality & uniqueness), GSPO+, ASL, Z-loss, generalized penalty, Fenchel–Young loss, `Theorem 3.2`, worked simplex example |
| §3 (`lemma:sharpmin`, `thm:derivative:5`) | [`ExtremePointSeparation.lean`](Papers/arxiv_2512_03547/ExtremePointSeparation.lean) | Exposed-point characterizations, repaired `Lemma 3.1` + `stadiumSet` counterexample, full `Theorem 3.1(4)` for extreme points of `convexHull ℝ X` on compact sets via Hahn–Banach separation, compactness and convex-hull extremality sharpness counterexamples |
| §4 (`sec:lowerbounds`, `sec:conformal`), §5 metrics | [`Conformal.lean`](Papers/arxiv_2512_03547/Conformal.lean) | Empirical training risk, conformal MSE loss, regret/bound evaluation metrics, exchangeable/i.i.d. rank coverage (`Lemma 4.1` repaired + counterexamples), conformal coverage (`Theorem 4.1` repaired + counterexamples), `artanh` bijection, amended bound extraction (`Algorithm 1` + counterexample) |
| §4.1 (`sec:conformal`, `alg:hierarchical-mip-solution-conformal`) | [`ConformalBounds.lean`](Papers/arxiv_2512_03547/ConformalBounds.lean) | General monotonic scaling `\phi_{l, u}` lift (`scaleENN`), general scaling lower-bound soundness, end-to-end `HierarchicalProgram` wiring for `Algorithm 1`, non-degenerate positive joint witness |
| §5.1–§5.3 (`sec:computation`) | [`Applications.lean`](Papers/arxiv_2512_03547/Applications.lean) | Hierarchical knapsack, capacitated facility location (with lower-level convexity), and heterogeneous fuel-constrained multi-agent VRP formulations, structural decompositions, closed-walk feasibility theorems, and concrete non-degenerate instances |
