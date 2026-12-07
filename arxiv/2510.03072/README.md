# Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors (`arXiv:2510.03072v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martijn Gösgens and Bart P. G. Van Parys, *"Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors"* (`arXiv:2510.03072v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2510_03072` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Formalization Notes

All items below concern compiled text in `nonsmooth.tex`
(`arXiv:2510.03072v1`), *Subgradient Methods for Nonsmooth Convex Functions with Adversarial
Errors* by Martijn Gösgens and Bart P. G. Van Parys. Each note includes a compiling Lean 4
counterexample on canonical carriers satisfying the paper's standing assumptions, together with the
repaired Lean statement proved in `Papers/arxiv_2510_03072/`.

### 1. Initial step-size inequality in the admissible class

- **Location**: Section 2.1 (`nonsmooth.tex:240–276`), Lemma `\ref{eq:lambda-condition}`.
- **Note**: The prose at `nonsmooth.tex:240–244` defines the admissible set
  $\mathcal{H}$ solely by requiring
  $$k \mapsto \frac{1}{N - k} \sum_{j = k + 1}^N h_j$$
  to be nondecreasing on $\{0, \dots, N - 1\}$. However, the multiplier lemma at
  `nonsmooth.tex:247–252` characterizes $h \in \mathcal{H}$ by the existence of nonnegative
  multipliers $\lambda'_0, \dots, \lambda'_{N+1} \ge 0$ solving
  $$(N - k)\lambda'_k - \sum_{i=0}^{k-1} \lambda'_i = \frac{1}{N + 1} - \frac{h_k}{\sum_{i=0}^N h_i} \quad \forall k \in \{0, \dots, N - 1\}.$$
  As the paper's own proof at `nonsmooth.tex:263–270` shows, nonnegativity of $\lambda'_0$ is
  equivalent to the additional initial inequality
  $$h_0 \le \frac{1}{N} \sum_{i=1}^N h_i$$
  (equivalently, monotonicity of $m \mapsto \frac{1}{N + 1 - m} \sum_{j=m}^N h_j$ across
  $m \in \{0, \dots, N\}$). Without this initial inequality, nondecreasing tail averages on
  $\{0, \dots, N - 1\}$ do not imply existence of nonnegative multipliers.
- **Lean counterexample**: `Papers.arxiv_2510_03072.not_exists_nonneg_lambda_of_tailAvg_mono_counterexample`
  in `Papers/arxiv_2510_03072/Admissible.lean`, using $N = 2$ and $h = (5, 1, 2)$ (all entries
  strictly positive, tail averages $\frac{1+2}{2} = \frac{3}{2} \le 2 = \frac{2}{1}$, yet
  $2\lambda'_0 = \frac{1}{3} - \frac{5}{8} < 0$).
- **Amended formalization**: `StepSchedule.IsAdmissible` requires
  `w_k ≤ tailWeight k / (N - k)` for all `k : Fin N`, proved equivalent to suffix-average
  monotonicity across `Fin (N + 1)` (`isAdmissible_ofFin_iff_suffixAvg_mono`), tail-average
  monotonicity plus `h 0 ≤ (∑_{j ≥ 1} h j) / N` (`isAdmissible_ofFin_iff_tailAvg_mono_and_init`),
  and the nonnegative multiplier system (`isAdmissible_iff_exists_nonneg_lambda`,
  `isAdmissible_ofFin_iff_exists_nonneg_lambda`).

### 2. Upper index bound $k \le N$ in the polynomial bound

- **Location**: Appendix (`nonsmooth.tex:706–717`), Lemma `\ref{lem:x-seq-sum}`.
- **Note**: For $(y_k)_{k \in \mathbb{N}}$ defined by $y_{k+1} = y_k + y_k^2$ from
  $y_0 \ge 0$, the lemma states
  $$y_0 \sum_{r=0}^{2^N} (k)_r y_0^r \le y_k \le y_0 \sum_{r=0}^{2^N} k^r y_0^r$$
  for all $k \in \mathbb{N}$ without restricting $k \le N$. Because $y_k$ is a polynomial of degree
  $2^k$ in $y_0$, truncating the sum at $2^N$ fails when $k > N$.
- **Lean counterexample**: `Papers.arxiv_2510_03072.not_ySeq_le_sum_pow_two_pow_counterexample` in
  `Papers/arxiv_2510_03072/QuadRecursion.lean`, taking $N = 1$, $k = 2$, and $y_0 = 3$, where
  $y_2 = 156 > 129 = 3 \sum_{r=0}^{2^1} 2^r 3^r$.
- **Amended formalization**: `ySeq_bounds` proves the two-sided bound summing to $2^k$ for all
  $k \in \mathbb{N}$, and `ySeq_bounds_of_le` proves the sum up to $2^N$ under the hypothesis
  $k \le N$.

### 3. Missing $(N + 1)^{-1}$ factor inside $\sqrt{\cdot}$ in Theorem `\ref{thm:optimal-bound-z}`

- **Location**: Appendix (`nonsmooth.tex:804–817`), Theorem `\ref{thm:optimal-bound-z}`.
- **Note**: Under the optimality equation $\sigma^2 = y_0 S_N'(y_0) - S_N(y_0)$, substituting $\sigma^2 + S_N(y_0) = y_0 S_N'(y_0)$ into
  $$(u_N^{\mathbb{L}}(\sigma))^2 = \frac{\sigma^2 + S_N(y_0)}{(N + 1) y_0}$$
  gives $u_N^{\mathbb{L}}(\sigma) = \sqrt{S_N'(y_0) / (N + 1)}$, whereas the theorem statement
  at `nonsmooth.tex:809` omits the denominator $N + 1$ and writes
  $u_N^{\mathbb{L}}(\sigma) = \sqrt{S_N'(y_0)}$.
- **Lean counterexample**: `Papers.arxiv_2510_03072.uLBound_ne_sqrt_deriv_counterexample` in
  `Papers/arxiv_2510_03072/QuadRecursion.lean`, at $N = 1$ and $\sigma = 1/2$, where
  $y_0 = 1/2$, $S_1'(1/2) = 3$, and $u_1^{\mathbb{L}}(1/2) = \sqrt{3/2} \ne \sqrt{3}$.
- **Amended formalization**: `uLBound_eq_sqrt_deriv_div` proves
  `uLBound N σ = Real.sqrt ((sumYPoly N).derivative.eval (optY0 N σ) / (N + 1 : ℝ))`, and
  `suboptimality_le_uLBound` establishes the corresponding suboptimality guarantee
  `f (x (Fin.last (N + 1))) - minVal f ≤ (R * L / Real.sqrt (N + 1)) * uLBound N (γ / L)`.

### 4. Ambient dimension hypothesis in the universal lower bounds

- **Location**: Section 2.2 (`nonsmooth.tex:864–883` and `nonsmooth.tex:944–950`), Theorem
  `\ref{thm:lower-matrix}` and Corollary `\ref{cor:lower}`.
- **Note**: Realizing an arbitrary feasible $(2N + 3) \times (2N + 3)$ Gram matrix
  $G$ as inner products of vectors $x_0 - x_\star, g_0, \dots, g_{N+1}, e_0, \dots, e_{N-1}$ in
  the ambient inner product space $X$ requires $\mathrm{rank}(G) \le \dim(X)$ (so
  $2N + 3 \le \dim(X)$ in general, or $N + 1 \le \dim(X)$ for the rank-$(N+1)$ block Gram
  construction of Corollary `\ref{cor:lower}`). Without a lower bound on $\dim(X)$, a
  cone-condition algorithm in low dimension can outperform both the universal Gram lower bound and
  $\frac{RL}{\sqrt{N+1}}\ell_N(\sigma)$.
- **Lean counterexample**: `Papers.arxiv_2510_03072.exists_coneConditionAlg_real_lt_ellBound` in
  `Papers/arxiv_2510_03072/LowerBounds.lean`, on $X = \mathbb{R}$ with $N = 1$, $R = L = 1$, and
  $\gamma = 1/2$, constructing a deterministic cone-condition algorithm whose worst-case
  suboptimality over `problemClass 1 1 0` is at most $\frac{5}{6} < \frac{\sqrt{3}}{2} =
  \frac{1}{\sqrt{2}} \ell_1(1/2) \le \mathrm{lowerMatrixBound}\; 1\; 1\; (1/2)\; 1$.
- **Amended formalization**: `exists_instance_ge_of_gram_factor` takes explicit rank
  $m \le \mathrm{Module.rank}\;\mathbb{R}\;E$ for an $m$-row factorization $G = M^\top M$;
  `exists_instance_ge_lowerMatrixBound` assumes `((2 * N + 3 : ℕ) : Cardinal) ≤ Module.rank ℝ E`;
  and `exists_instance_ge_ellBound` assumes `((N + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ E`.

### 5. Intermediate second-derivative expression for $u(\sigma)$

- **Location**: Appendix (`nonsmooth.tex:1383–1386`), proof of Lemma `\ref{lem:lambda}`.
- **Note**: Differentiating $2\sigma = u'(2u - 2/u)$ with respect to $\sigma$
  produces $2 = u''(2u - 2/u) + 2(u')^2(1 + u^{-2})$, whereas `nonsmooth.tex:1384` writes
  $2 = u''(2u - 2/u) + 2(u')^2(1 - u^{-2})$ and deduces the intermediate formula
  $$u''(\sigma) = \frac{u}{(u^2 - 1)^2}(u^2 - 1 - \sigma^2).$$
  The correct second derivative is
  $$u''(\sigma) = \frac{u \bigl((u^2 - 1)^2 - \sigma^2 (u^2 + 1)\bigr)}{(u^2 - 1)^3}.$$
- **Lean counterexample**: `Papers.arxiv_2510_03072.deriv2_uImplicit_ne_paper_formula_counterexample`
  in `Papers/arxiv_2510_03072/ImplicitFactor.lean`, evaluated at $\sigma = \sqrt{1 - \log 2}$
  (where $u(\sigma) = \sqrt{2}$).
- **Amended formalization**: `hasDerivAt_deriv_uImplicit` proves the exact second derivative,
  `deriv2_uImplicit_pos` proves $u''(\sigma) > 0$ via the sharper inequality
  $2(t - 1) < (t + 1)\log t$ for $t = u^2 > 1$, and `convexOn_uImplicit_univ` proves the
  claimed convexity of $u$ on all of $\mathbb{R}$.

## Source & Attribution

- **Title**: *Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors*
- **Author(s)**: Martijn Gösgens, Bart P. G. Van Parys
- **Copyright**: Copyright © 2025 Martijn Gösgens, Bart P. G. Van Parys (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03072 (`arXiv:2510.03072v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

Every numbered definition, lemma, proposition, theorem, corollary, and analytic step from the compiled preprint (`nonsmooth.tex`, `arXiv:2510.03072v1`) is formalized and proved in `Papers/arxiv_2510_03072/` under standard Lean axioms:

- **Canonical carriers**: Objectives live in `problemClass R L x₀` over general real inner product spaces `{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]` using `Optimization.hilbertSubdiff`, `Optimization.IsSubdifferentiableOn`, `Optimization.HasBoundedSubgradOn`, `TauCeti.maxAffineFun`, `Submodule.span ℝ≥0`, `Matrix.PosSemidef`, `Matrix.PosDef`, `EuclideanSpace ℝ (Fin d)`, `harmonic`, and `Asymptotics.IsEquivalent`/`IsBigO`.
- **Amended statement discrepancies (`## Formalization Notes`)**: Five formalization notes are documented in `## Formalization Notes`, each backed by a compiling Lean 4 counterexample on canonical carriers together with the amended theorem proved in the codebase:
  1. `\label{eq:lambda-condition}` (`Admissible.lean`): admissible schedules require the `k = 0` inequality `h 0 ≤ (∑_{j ≥ 1} h j) / N` in addition to monotonicity of the tail averages `k ↦ (∑_{j > k} h_j) / (N - k)` (`not_exists_nonneg_lambda_of_tailAvg_mono_counterexample`).
  2. `\label{lem:x-seq-sum}` (`QuadRecursion.lean`): the `2^N`-truncated polynomial bound requires `k ≤ N` (`not_ySeq_le_sum_pow_two_pow_counterexample`).
  3. `\label{thm:optimal-bound-z}` (`QuadRecursion.lean`): `u_N^𝕃(σ) = √(S_N'(y₀) / (N + 1))` includes the factor `(N + 1)^{-1}` inside the square root (`uLBound_ne_sqrt_deriv_counterexample`).
  4. `\label{thm:lower-matrix}` and `\label{cor:lower}` (`LowerGram.lean`, `LowerBounds.lean`): universal lower bounds over all cone-condition first-order algorithms require the ambient rank hypothesis `(2 N + 3 : Cardinal) ≤ Module.rank ℝ E` (respectively `(N + 1 : Cardinal) ≤ Module.rank ℝ E` for `ellBound`, witnessed in 1D by `exists_coneConditionAlg_real_lt_ellBound`).
  5. `\label{lem:lambda}` (`ImplicitFactor.lean`): the intermediate second-derivative expression in the convexity proof is `u'' = u ((u^2 - 1)^2 - σ^2 (u^2 + 1)) / (u^2 - 1)^3` (`deriv2_uImplicit_ne_paper_formula_counterexample`), which remains strictly positive and yields `convexOn_uImplicit_univ`.
- **Discussion remarks and empirical figures**: Numerical solver curves plotted from CSV tables in Figures 1–2 and the qualitative Section 4 discussion extensions (projected subgradient relaxation `\label{eq:proj_prop_relax_2}`, adaptive/normalized subgradient open questions, and smooth-case literature remarks) are outside the numbered theorem chain; the mathematical theorems underlying those figures (`alphaL_reindexed_isEquivalent`, `reindexed_more_aggressive_iff`, and `relGapS_isBigO`/`relGapL_isBigO`) are formally proved.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2510_03072.lean` | Root umbrella re-exporting all 10 submodules |
| [`Defs.lean`](Papers/arxiv_2510_03072/Defs.lean) | Problem class `problemClass`, unified `StepSchedule`, adversarial trajectories `IsAdversarialSubgradTraj` |
| [`ClassicalBounds.lean`](Papers/arxiv_2510_03072/ClassicalBounds.lean) | Classical bound `classicalEstimate`, Zamani–Glineur schedule equivalence, quadratic adversarial lower bound |
| [`Admissible.lean`](Papers/arxiv_2510_03072/Admissible.lean) | Admissible schedules `admissibleClass`, multiplier characterization, counterexample, inner-product bound |
| [`UpperBounds.lean`](Papers/arxiv_2510_03072/UpperBounds.lean) | SDP performance program `uSBound`, optimality `suboptimality_le_uSBound`, full-corruption evaluation `uSBound_sqrt_nat_eq` |
| [`QuadRelaxation.lean`](Papers/arxiv_2510_03072/QuadRelaxation.lean) | Quadratic-recursion relaxation `uLBound`, Schur-complement feasibility, dominance `uSBound_le_uLBound` |
| [`QuadRecursion.lean`](Papers/arxiv_2510_03072/QuadRecursion.lean) | Bounds on `y_{k+1} = y_k + y_k^2`, index/root counterexamples, `suboptimality_le_uLBound` |
| [`LowerGram.lean`](Papers/arxiv_2510_03072/LowerGram.lean) | Causal `FirstOrderAlg`, cone condition, rank-parameterized Gram lower bound `exists_instance_ge_lowerMatrixBound` |
| [`LowerBounds.lean`](Papers/arxiv_2510_03072/LowerBounds.lean) | Explicit lower factor `ellBound`, block Gram Cholesky identities, `exists_instance_ge_ellBound`, 1D counterexample |
| [`ImplicitFactor.lean`](Papers/arxiv_2510_03072/ImplicitFactor.lean) | Generalized harmonic numbers `genHarmonic`, implicit factor `uImplicit` (Lambert `W_{-1}`, convexity, asymptotics), analytic schedule `alphaAnalytic`, linear-in-`γ` and iteration-complexity bounds |
| [`SqueezeAsymptotics.lean`](Papers/arxiv_2510_03072/SqueezeAsymptotics.lean) | Squeeze theorem `squeeze_bounds`, `O(log N / N)` relative gap decay, nontriviality threshold `σ^2 < N - log(N + 1)`, uniform moderate-noise asymptotics, full-corruption attainment, joint non-vacuity |
