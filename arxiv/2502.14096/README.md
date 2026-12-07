# Aligned Multi Objective Optimization (`arXiv:2502.14096v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Canonical carriers**: Objectives live on `EuclideanSpace ℝ (Fin n)`, smoothness is modeled by
  `TauCeti.HasLipschitzGrad`, self-concordance by `Optimization.IsSelfConcordant`, Hessian matrices
  by `Optimization.hessianMat`, simplex weights by `ProbabilityTheory.IsProbDist`, and symmetric
  eigenvalues by `Matrix.IsHermitian.eigenvalues₀`.
- **Proof refinements for verbatim statements**: In `appendix.tex` lines 351 and 480 of
  `arXiv:2502.14096v2`, substituting `ω(t) ≥ t² / (2(1 + t))` into the intermediate `CAMOO`
  descent bound drops a factor of `1 / 2`. Both theorem statements (`thm:exact_amoo_convergence`
  and `thm:epsilon_camoo_convergence`) hold verbatim and are proved in `Camoo.lean` via a
  weighted-sum directional curvature Gronwall estimate combined with smooth convex co-coercivity.
- **Notational normalization**: In `appendix.tex` line 289 (`lemma:epsilon_app_iteration_bound`),
  the exponent `(k' - k) / 2` in the `k ≥ k₀` branch contains an unbound index `k'` carried over
  from the proof on line 784; `Recurrences.lean` uses the intended exponent `(k - k₀) / 2`.
- **Statement discrepancies**: Five statement-level discrepancies in `arXiv:2502.14096v2` are
  documented with compiling Lean counterexamples and amended statements in
  `## Formalization Notes` and `Papers/arxiv_2502_14096/Errata.lean`.

All entries below refer specifically to version **`arXiv:2502.14096v2`** (submitted 2025-03-04) of
Yonathan Efroni, Ben Kretzu, Daniel Jiang, Jalaj Bhandari, Zheqing (Bill) Zhu, and Karen Ullrich,
*"Aligned Multi Objective Optimization"*. Each item is backed by a compiling Lean 4 counterexample
in `Papers/arxiv_2502_14096/Errata.lean` on smooth, self-concordant Euclidean objectives satisfying
the manuscript's standing assumptions, together with the corresponding amended statement.

### 1. Sign in Nesterov's auxiliary function (`lemma:self_con_consequences`)

- **Source location**: `appendix.tex`, line 223 (`\label{lemma:self_con_consequences}`, `arXiv:2502.14096v2`).
- **Note**: The auxiliary function is printed as $\omega(t) := t - \ln(1 - t)$ rather than
  Nesterov's $\omega(t) := t - \ln(1 + t)$ (which appears in Theorem 5.1.8 and Lemma 5.1.5 of
  Nesterov's *Lectures on Convex Optimization*, 2nd ed., 2018, corresponding to Lemma 4.1.5 and
  Theorem 4.1.7 in *Introductory Lectures on Convex Optimization*, 2004/2013). For $t \in (0, 1)$,
  $t - \ln(1 - t)$ strictly exceeds the quadratic growth of a smooth self-concordant function (and
  blows up at $t = 1$), so the printed lower bound
  $f(y) \ge f(x) + \langle \nabla f(x), y - x \rangle + M_{\mathrm{f}}^{-2}\omega(M_{\mathrm{f}}\|y - x\|_x)$
  does not hold with $t - \ln(1 - t)$.
- **Counterexample**: `Papers.arxiv_2502_14096.counterexample_lemma_self_con_omega_typo` in
  `Papers/arxiv_2502_14096/Errata.lean`, using the globally $1$-smooth, $1$-self-concordant
  function $f(x) = x_0 \arctan(x_0) - \frac{1}{2}\ln(1 + x_0^2)$ on $\mathbb{R}^1$ at $x = 0$,
  $y = \frac{1}{2} e_0$, where $\|y - x\|_x = \frac{1}{2}$ yet
  $f(y) \le \frac{1}{4} < \frac{1}{2} - \ln(1 - \frac{1}{2})$.
- **Formalized statement**: `Papers.arxiv_2502_14096.self_concordant_lower_bound` in
  `Papers/arxiv_2502_14096/Structural.lean` (via `Optimization.IsSelfConcordant.le_apply_sub` and
  `Conic.sq_div_two_mul_one_add_le_nesterovOmega` with $\omega(t) = t - \ln(1 + t)$).

### 2. Incremental-regime slope in approximate `PAMOO` convergence (`thm:epsilon_pamoo_convergence`)

- **Source location**: `appendix.tex`, lines 504–511 and 568–575
  (`\label{thm:epsilon_pamoo_convergence}`, `arXiv:2502.14096v2`).
- **Note**: In the proof at line 567, applying `lemma:epsilon_app_iteration_bound` with
  $\alpha_1 = \frac{3\mu_{\mathrm{L}}^\epsilon}{16\beta}$ and
  $\alpha_2 = \frac{3\sqrt{m}\beta M_{\mathrm{f}}}{\sqrt{\mu_{\mathrm{L}}^\epsilon}}$ yields the
  threshold $k_0 = \lceil 16(r_0 \alpha_2 - 1)/\alpha_1 \rceil$ (numerator $4^4 = 256$, as printed
  at lines 504 and 575) paired with the $k < k_0$ incremental decrement
  $\frac{\alpha_1}{16\alpha_2} = \frac{(\mu_{\mathrm{L}}^\epsilon)^{3/2}}{256\beta^2\sqrt{m}M_{\mathrm{f}}}$.
  Lines 509 and 572 instead print denominator $64$ (matching exact `PAMOO`, where $k_0$ has
  numerator $64$, and also print $\mu_{\mathrm{L}}$ in place of $\mu_{\mathrm{L}}^\epsilon$). With
  denominator $64$ paired against the $4^4$-numerator threshold $k_0$, the printed right-hand side
  becomes strictly negative for $k < k_0$.
- **Counterexample**: `Papers.arxiv_2502_14096.counterexample_epsilon_pamoo_incremental_rate` in
  `Papers/arxiv_2502_14096/Errata.lean`, using $f(x) = \frac{1}{2}\|x\|^2$ on $\mathbb{R}^1$
  ($m = 1$, $\beta = 1$, $M_{\mathrm{f}} = 1$, $\epsilon = 2^{-16}$, $\mu_{\mathrm{L}}^\epsilon = 1$)
  with initial point $x_0 = 10 e_0$ and exact `PAMOO` trajectory $x_k = 10 \cdot 2^{-k} e_0$, where
  $k_0 = 2475$ yet at $k = 641 < k_0$ the printed upper bound evaluates to $-1/64 < 0 \le \|x_{641}\|$.
- **Formalized statement**: `Papers.arxiv_2502_14096.epsilon_pamoo_convergence` in
  `Papers/arxiv_2502_14096/Pamoo.lean`, using denominator $256$ and $\mu_{\mathrm{L}}^\epsilon$
  throughout.

### 3. Asymptotic residual scaling in approximate `PAMOO` convergence (`thm:epsilon_pamoo_convergence`)

- **Source location**: `appendix.tex`, lines 508, 553, and 571
  (`\label{thm:epsilon_pamoo_convergence}`, `arXiv:2502.14096v2`).
- **Note**: Substituting the lower bound of line 549–551 into line 544 divides by $2\beta$,
  which multiplies the linear gradient-error term $\sqrt{2\beta\epsilon}\,\|x_k - \hat{x}_\star^\epsilon\|$
  by $\frac{1}{2\beta}$, giving $\alpha_4 = \sqrt{\frac{\epsilon}{2\beta}}$ rather than
  $\alpha_4 = \sqrt{2\beta\epsilon}$ as written at lines 553 and 567. Consequently,
  $\frac{2\alpha_4}{\alpha_1\alpha_2} = \frac{16\sqrt{2\epsilon/\beta}}{9\sqrt{\mu_{\mathrm{L}}^\epsilon m}\,M_{\mathrm{f}}}$
  rather than $\frac{32\sqrt{2\beta\epsilon}}{9\sqrt{\mu_{\mathrm{L}} m}\,M_{\mathrm{f}}}$.
  When $\beta \ge \frac{1}{2}$, one has $16\sqrt{2\epsilon/\beta} \le 32\sqrt{2\beta\epsilon}$, so
  the printed residual remains a valid (weaker) upper bound; however, for $0 < \beta < \frac{1}{2}$
  the printed residual underestimates the true error bound and fails on valid instances.
- **Counterexample**: `Papers.arxiv_2502_14096.counterexample_epsilon_pamoo_asymptotic_residual`
  in `Papers/arxiv_2502_14096/Errata.lean`, using $f(x) = \frac{\beta}{2}\|x\|^2$ on $\mathbb{R}^1$
  with $\beta = \frac{1}{128}$, $M_{\mathrm{f}} = 1$, $\epsilon = \frac{1}{2048}$,
  $\mu_{\mathrm{L}}^\epsilon = \beta$, $\hat{x}_\star^\epsilon = \frac{1}{\sqrt{8}} e_0 \in \mathcal{C}_\epsilon$,
  and stationary exact `PAMOO` iterates $x_k = -\hat{x}_\star^\epsilon$, $w_k = 0$. All hypotheses
  hold with $k_0 = 0$, yet at $k = 100$ one has $\|x_{100} - \hat{x}_\star^\epsilon\| = \frac{1}{\sqrt{2}}$
  while the printed right-hand side is strictly below $\frac{103}{150} < \frac{1}{\sqrt{2}}$.
- **Amended statements**: `Papers.arxiv_2502_14096.epsilon_pamoo_convergence` (dimensionally
  consistent residual $\sqrt{\frac{16\epsilon}{3\mu_{\mathrm{L}}^\epsilon} + \frac{16\sqrt{2\epsilon/\beta}}{9\sqrt{\mu_{\mathrm{L}}^\epsilon m}\,M_{\mathrm{f}}}}$
  valid for all $\beta > 0$) and `Papers.arxiv_2502_14096.epsilon_pamoo_convergence_of_half_le`
  (recovering the printed residual form under $\frac{1}{2} \le \beta$) in
  `Papers/arxiv_2502_14096/Pamoo.lean`.

### 4. Per-objective-minimum vs. reference-point `PAMOO` subproblem under `ε`-AAMOO (`alg:PAMOO`, `thm:informal_epsilon_AAMOO`, `thm:epsilon_pamoo_convergence`)

- **Source location**: `main_paper.tex`, lines 407–408 and 483–493, compared with `appendix.tex`, line 517
  (`\label{thm:epsilon_pamoo_convergence}`, `arXiv:2502.14096v2`).
- **Note**: In `main_paper.tex` line 493 it is stated that `PAMOO` applies to $\epsilon$-AAMOO
  without modification, whereas the proof of `thm:epsilon_pamoo_convergence` at `appendix.tex`
  line 517 replaces the per-objective gaps $f_i(x_k) - f_i(x_\star^i)$ in `alg:PAMOO` with the
  reference-point gaps $f_i(x_k) - f_i(\hat{x}_\star^\epsilon)$. When $\epsilon > 0$ and the
  objectives do not share a minimizer, the per-objective-minimum quadratic program
  $\max_{w \in \mathbb{R}_+^m} \bigl(2 \sum_i w_i (f_i(x) - f_i(x_\star^i)) - \|\nabla f_w(x)\|^2\bigr)$
  can be unbounded above on $\mathbb{R}_+^m$ (so no maximizer $w_k$ exists) at points $x \in \mathcal{C}_\epsilon$
  where a nontrivial conic combination of gradients vanishes while the gaps remain positive.
- **Counterexample**: `Papers.arxiv_2502_14096.counterexample_pamoo_indiv_unbounded_eps_aamoo` in
  `Papers/arxiv_2502_14096/Errata.lean`: for every $\epsilon > 0$, the two $1$-smooth,
  $1$-self-concordant objectives $f_0(x) = \frac{1}{2}(x_0 - \sqrt{2\epsilon})^2$ and
  $f_1(x) = \frac{1}{2}(x_0 + \sqrt{2\epsilon})^2$ on $\mathbb{R}^1$ satisfy $0 \in \mathcal{C}_\epsilon$
  and $\mu_{\mathrm{L}}^\epsilon = 1$, yet along the ray $w = (t, t)$ the per-objective-minimum
  objective equals $4 t \epsilon \to +\infty$ (hence no maximizer exists), while the
  reference-point objective relative to $0 \in \mathcal{C}_\epsilon$ attains its maximum at $w = 0$.
- **Amended statements**: `Papers.arxiv_2502_14096.epsilon_pamoo_convergence` and
  `Papers.arxiv_2502_14096.informal_epsilon_aamoo_pamoo` in `Papers/arxiv_2502_14096/Pamoo.lean`
  use the reference-point formulation `IsPamooWeight f xHat` from `appendix.tex` line 517, while
  `Papers.arxiv_2502_14096.isPamooIndivWeight_iff_isPamooWeight_of_isMinOn` in
  `Papers/arxiv_2502_14096/Structural.lean` proves that the two formulations coincide under exact
  alignment ($\epsilon = 0$).

### 5. Uniform-average formula and strong-convexity scaling in the Selection Example

- **Source location**: `main_paper.tex`, lines 160–172 (Section 3, *The Selection Example*,
  `arXiv:2502.14096v2`).
- **Note**: For $m - 1$ copies of $f_i(x) = (1 - \Delta) x_1^2 + \Delta \sum_{j=2}^n x_j^2$
  and one copy of $f_m(x) = \sum_{j=1}^n x_j^2$ ($\Delta \in [0, 0.5]$), line 170 prints the
  uniform average as $f_{w_U}(x) = \frac{2 - \Delta}{m} x_1^2 + \sum_{j=2}^n \frac{\Delta + 1}{m} x_j^2$
  and line 172 states that it is $O(1/m)$-strongly convex. This drops the multiplicity factor
  $m - 1$ on the first $m - 1$ objectives: the actual uniform average is
  $f_{w_U}(x) = \frac{(m - 1)(1 - \Delta) + 1}{m} x_1^2 + \sum_{j=2}^n \frac{(m - 1)\Delta + 1}{m} x_j^2$,
  whose minimal Hessian eigenvalue is $\frac{2((m - 1)\Delta + 1)}{m} = 2\Delta + \frac{2(1 - \Delta)}{m}$.
  Thus the printed expression disagrees with $f_{w_U}$ whenever $m \ge 3$, and for any fixed
  $\Delta \in (0, 0.5]$ the strong-convexity constant remains strictly above $2\Delta$ rather than
  decaying as $O(1/m)$ (it scales as $O(1/m)$ only when $\Delta = O(1/m)$, e.g. $\Delta = 0$).
- **Counterexample**: `Papers.arxiv_2502_14096.counterexample_selection_example_uniform_average`
  in `Papers/arxiv_2502_14096/Errata.lean`, showing on `selectExample m (n + 1) Δ` for every
  $m + 1 \ge 3$ objectives, dimension $n + 2 \ge 2$, and $\Delta \in [0, \frac{1}{2}]$ that
  $f_{w_U}(e_0)$ differs from the printed expression `(2 - Δ) / (m + 1)` and that the minimal
  Hessian eigenvalue of $f_{w_U}$ exceeds $2\Delta$ everywhere.
- **Formalized statement**: `Papers.arxiv_2502_14096.selectExample_uniform_curvature` in
  `Papers/arxiv_2502_14096/Examples.lean`.

## Source & Attribution

- **Title**: *Aligned Multi Objective Optimization*
- **Author(s)**: Yonathan Efroni, Ben Kretzu, Daniel Jiang, Jalaj Bhandari, Zheqing, Zhu, Karen Ullrich
- **Copyright**: Copyright © 2025 Yonathan Efroni, Ben Kretzu, Daniel Jiang, Jalaj Bhandari, Zheqing, Zhu, Karen Ullrich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.14096 (`arXiv:2502.14096v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the theoretical framework, algorithms, structural propositions,
convergence guarantees, motivating examples, and analytical challenges of Efroni, Kretzu, Jiang,
Bhandari, Zhu, and Ullrich, *"Aligned Multi Objective Optimization"* (`arXiv:2502.14096v2`).

All definitions and theorems are proved entirely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms. Every theoretical
definition, lemma, proposition, theorem, algorithm specification, Section 3 motivating example,
and Appendix B challenge in the compiled `arXiv:2502.14096v2` manuscript is formalized; the
empirical neural-network experiments in Section 6 and Appendix A are purely empirical and are not
formalized.

Shared textbook prerequisites on global Nesterov lower bounds, directional average-Hessian
curvature, and positive linear combinations of self-concordant functions are formalized in
`PaperLib/Optimization/SelfConcordant/LowerBound.lean`.

## Module Map

| Module | Paper Sections & Labels | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_14096/Defs.lean` | Sections 3–5, Appendix C (`eq:aligned_functions`, `alg:Weighted-GD`, `def:mu_global`, `alg:AMOOO`, `def:mu_local`, `alg:PAMOO`, `eq:Ce_set`, `def:mulocaleps`, `thm:weyls`) | Weighted objectives, restricted probability simplex `Δ_{m, wmin}`, `minEigenvalue`/`maxEigenvalue`, Weyl's perturbation theorem, curvature parameters `μ_G`, `μ_L`, `𝒞_ε`, `μ_L^ε`, and `Weighted-GD`, `CAMOO`, and `PAMOO` specifications |
| `Papers/arxiv_2502_14096/Structural.lean` | Sections 4–5, Appendices C, D, F (`ass:smooth`, `lemma:smooth-gradient-norm`, `lemma:self_con_consequences`, `lemma:sum_of_self_con`, `prop:sun_of_self_con`, `lemma:optimality_of_x_star`, `lemma:self_concordant`, `lemma:wmin_minimal_eigenvalue`, `prop:unique_optimal_sol`, `thm:app_hessian`) | Smooth and self-concordant preliminary bridges, weighted gradient/Hessian calculus, restricted-simplex eigenvalue continuity and weight attainment, minimizer uniqueness, diagonal and general symmetric Hessian approximation stability, and `μ_G ≤ μ_L ≤ μ_L^ε` |
| `Papers/arxiv_2502_14096/Recurrences.lean` | Appendices C.1, F.3–F.4 (`lemma:exact_iteration_bound`, `lemma:epsilon_app_iteration_bound`) | Reusable two-regime squared-contraction lemma and the exact AMOO and approximate `ε`-AAMOO rational recurrence bounds |
| `Papers/arxiv_2502_14096/Camoo.lean` | Sections 4–5, Appendices D.1, E (`thm:exact_amoo_convergence`, `thm:epsilon_camoo_convergence`, `thm:informal_epsilon_AAMOO`) | Directional weighted-sum Gronwall curvature estimates and exact and approximate `ε`-AAMOO convergence rates for `CAMOO` |
| `Papers/arxiv_2502_14096/Pamoo.lean` | Sections 5, Appendices D.2, E (`thm:exact_pamoo_convergence`, `thm:epsilon_pamoo_convergence`, `thm:informal_epsilon_AAMOO`) | Exact `PAMOO` convergence, compactness of `𝒞_ε` and attainment of `x̂_⋆^ε ∈ 𝒞_ε`, and approximate `ε`-AAMOO convergence rates for `PAMOO` (both the general amended form and the printed-residual specialization under `1 / 2 ≤ β`) |
| `Papers/arxiv_2502_14096/Examples.lean` | Section 3, Appendix B (`app:fwk is not strongly convex`, `app:naive reduction failure`) | Specification, selection, and local-curvature examples, non-strong-convexity of `f_{w_k}`, failure of naive pointwise-weight reductions (non-convex smooth and discontinuous selections), and a 1D non-quadratic smooth self-concordant benchmark |
| `Papers/arxiv_2502_14096/Benchmark.lean` | Joint non-vacuity checks for Sections 4–5 & Appendix E | Concrete two-objective, two-dimensional non-quadratic (`D³ f ≠ 0`) smooth self-concordant family with `0 < μ_G = 1 < 3 / 2 = μ_L = μ_L^ε` and explicit nontrivial (`x_0 = (1, 1)`) `CAMOO` and `PAMOO` trajectories inhabiting every theorem hypothesis |
| `Papers/arxiv_2502_14096/Errata.lean` | Verified discrepancies in `arXiv:2502.14096v2` | Compiling Lean counterexamples on smooth self-concordant Euclidean objectives for the five statement discrepancies documented in `## Formalization Notes` |
| `Papers/arxiv_2502_14096.lean` | Top-level entry point | Exports all modules in `Papers.arxiv_2502_14096` |
