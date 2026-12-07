# Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness Criteria (`arXiv:2503.04226v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, remark, lemma, proposition, theorem, corollary, and application in Nguyen Dinh, Miguel A. Goberna, and Michel Volle, *Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness Criteria* (`arXiv:2503.04226v1`).

## Source & Attribution

- **Title**: *Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness Criteria*
- **Author(s)**: Nguyen Dinh, Miguel A. Goberna, Michel Volle
- **Copyright**: Copyright © 2025 Nguyen Dinh, Miguel A. Goberna, Michel Volle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04226 (`arXiv:2503.04226v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

- **Carriers**: Stated at full infinite-dimensional generality on locally convex real topological vector spaces (`LocallyConvexSpace ℝ X`, `LocallyConvexSpace ℝ Y`), weak$^\star$ topological duals (`WeakDual ℝ X`), arbitrary Tychonoff product spaces (`T → ℝ`) paired with finitely supported direct sums (`T →₀ ℝ`), extended-real Legendre–Fenchel conjugates (`TauCeti.fenchelConjugate`), subdifferentials (`TauCeti.subdifferential`), support functions (`VariationalAnalysis.supportFun`), barrier cones (`VariationalAnalysis.barrierCone`), recession cones (`Set.recessionCone`), and continuous functions `C(Set.Icc (0 : ℝ) 1, ℝ)`.

## Shared `PaperLib` Prerequisites Added

- `PaperLib/Analysis/LocallyConvex/ProductBoxDual.lean`: weak$^\star$-continuous transpose `ContinuousLinearMap.weakDualMap`, canonical weak$^\star$ evaluation pairing `LocallyConvex.weakDualPairing`, linear isomorphisms `LocallyConvex.finsuppStrongDualEquiv` and `LocallyConvex.finsuppWeakDualEquiv` identifying the continuous linear dual of an arbitrary product `ι → ℝ` with `ι →₀ ℝ`, coordinate evaluation `LocallyConvex.evalFamilyCLM`, and closed-form support functions of Tychonoff product boxes $\prod_{i \in \iota} [\alpha_i, \beta_i]$.
- `PaperLib/Optimization/VariationalAnalysis/ClosednessRegarding.lean`: Boț's closedness-regarding relation `Set.IsClosedRegarding` ($\overline{U} \cap V = U \cap V$), barrier cone `VariationalAnalysis.barrierCone`, Correa–Hantoute–López polar-recession identity $(\mathrm{barr}\,D)^- = 0^+ D$, and Burachik–Jeyakumar conjugate-sum epigraph identity $\mathrm{epi}\,(f + g)^\star = \overline{\mathrm{epi}\,f^\star + \mathrm{epi}\,g^\star}$.

## Paper Module Map (`namespace Papers.arxiv_2503_04226`)

- [`Papers/arxiv_2503_04226.lean`](Papers/arxiv_2503_04226/): Top-level umbrella exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2503_04226/Defs.lean): Core definitions across Sections 1–3 and 6.1 ($\mathrm{dom}\,f$, proper convex functions, $\Gamma(X)$, dual cones $Q^+$ and $Q^-$, normal cones $N(C, a)$, Farkas statements $(\mathcal{A})$, $(\mathcal{B})$, and $(\mathcal{B}_0)$, primal map $H$, primal sets $\mathcal{F}$ and $\mathcal{F}_0$, perturbation functions $F$ and $F_0$, dual set $\Lambda$, characteristic dual cone $K = \Lambda + \mathrm{epi}\,\sigma_C$, and conjugate graph $\mathrm{gph}\,f^\star$).
- [`PrimalClosedness.lean`](Papers/arxiv_2503_04226/PrimalClosedness.lean): Section 2 (`DGV_25_3_3.tex:1163–1312`) — first primal closedness characterization via the full perturbation set $\mathcal{F}$.
- [`PerturbationPrimal.lean`](Papers/arxiv_2503_04226/PerturbationPrimal.lean): Section 2 (`DGV_25_3_3.tex:1314–1387`) — perturbation-function reformulations and epigraphical projections for $F$ and $F_0$.
- [`PrimalCorollaries.lean`](Papers/arxiv_2503_04226/PrimalCorollaries.lean): Section 2 (`DGV_25_3_3.tex:1389–1487`) — second primal closedness characterization and affine/conic primal corollaries.
- [`DualClosedness.lean`](Papers/arxiv_2503_04226/DualClosedness.lean): Section 3, part 1 (`DGV_25_3_3.tex:1488–1714`) — weak$^\star$ epigraph closures (`\label{lemma1}`–`\label{lemma4}`).
- [`DualFarkas.lean`](Papers/arxiv_2503_04226/DualFarkas.lean): Section 3, part 1 (`DGV_25_3_3.tex:1720–1881`) — existence theorem, third characterization of Farkas' lemma, and conjugate-graph identity.
- [`DualCorollaries.lean`](Papers/arxiv_2503_04226/DualCorollaries.lean): Section 3, part 2 (`DGV_25_3_3.tex:1883–2054`) — affine, conic-affine, and homogeneous dual closedness corollaries (`\label{Cor4}`–`\label{Cor6}`) and characterization of the stable Farkas lemma.
- [`LinearInfiniteSystems.lean`](Papers/arxiv_2503_04226/LinearInfiniteSystems.lean): Section 4 (`DGV_25_3_3.tex:2056–2286`) — linear infinite interval systems, product-box support formula, second moment cone $N$ vs. $\Lambda$, and primal, dual, and stable characterizations (`\label{Cor7}`–`\label{Cor10}`).
- [`ConcaveFarkas.lean`](Papers/arxiv_2503_04226/ConcaveFarkas.lean): Section 5 (`DGV_25_3_3.tex:2288–2393`) — simili-$w^\star$-closedness regarding $\mathrm{epi}\,f^\star$ and characterization of the concave Farkas lemma.
- [`ConstrainedMinimization.lean`](Papers/arxiv_2503_04226/ConstrainedMinimization.lean): Section 6.1 (`DGV_25_3_3.tex:2396–2710`) — optimality conditions, Rockafellar Lagrangian $L$ and dual problem $(P')$, conjugate-epigraph inclusion, strong duality, and stable strong duality.
- [`PolynomialApproximation.lean`](Papers/arxiv_2503_04226/PolynomialApproximation.lean): Section 6.2 (`DGV_25_3_3.tex:2712–2815`) — biobjective uniform/$L_1$ polynomial approximation on $[0, 1]$, $\varepsilon$-constraint scalarization $(P_\varepsilon)$, consistency via $\Lambda$ and $N$, primal and dual Farkas characterizations, and intended-domain non-vacuity witnesses.

## Formalization Notes

During formalization of Nguyen Dinh, Miguel A. Goberna, and Michel Volle, *Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness Criteria* (`arXiv:2503.04226v1`, `DGV_25_3_3.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), five statement discrepancies in the compiled preprint were identified, verified via machine-checked counterexamples on locally convex spaces satisfying all standing and theorem-level assumptions, and formalized in their sharp intended form matching the authors' proofs.

### 1. Quantifier Scope in the Stable Farkas Characterization (`\label{prop2}`, `DGV_25_3_3.tex:1988–2016`)

- **Compiled statement**: In Proposition `\label{prop2}` (Section 3, `DGV_25_3_3.tex:1993–2010`), the universal quantifier $\forall (x', r) \in X' \times \mathbb{R}$ is written separately inside each of the two statements $(\mathcal{A}_4)$ and $(\mathcal{B}_6)$, followed by the claim that $(\mathcal{A}_4)$ and $(\mathcal{B}_6)$ are equivalent if and only if $\mathrm{epi}\,f^\star + K$ is $w^\star$-closed.
- **Discrepancy**: Whenever $C \cap \mathbb{A}^{-1}(D) \cap \mathrm{dom}\,f \neq \emptyset$ (assumed in Proposition `\label{prop2}`), picking $\bar{x} \in C \cap \mathbb{A}^{-1}(D) \cap \mathrm{dom}\,f$, $x' = 0$, and $r > f(\bar{x})$ makes both separately-quantified statements $(\forall (x', r), \dots)$ false. Their equivalence `False ↔ False` therefore holds unconditionally even when $\mathrm{epi}\,f^\star + K$ fails to be $w^\star$-closed. As shown in the proof (`DGV_25_3_3.tex:2026–2049`, following Jeyakumar and Lee, *Math. Program.* **114**A (2008), 335–347), the intended uniform (stable) Farkas characterization places $\forall (x', r) \in X' \times \mathbb{R}$ outside the equivalence:
  $$\forall (x', r) \in X' \times \mathbb{R},\; \bigl((\mathcal{A}_4^{r, x'}) \Longleftrightarrow (\mathcal{B}_6^{r, x'})\bigr).$$
- **Lean counterexample**: `Papers.arxiv_2503_04226.exists_counterexample_prop2_separate_quantifiers` (`DualCorollaries.lean`), on $X = Y = \mathbb{R} \times \mathbb{R}$ with $\mathbb{A} = \mathrm{id}$, closed convex parabola epigraph $C = \{(x_1, x_2) \mid x_1^2 \le x_2\}$, closed subspace $D = \{(x_1, x_2) \mid x_2 = 0\}$, and $f \equiv 0 \in \Gamma(X)$.
- **Repaired theorem**: `Papers.arxiv_2503_04226.stableFarkas_iff_isClosed_epigraph_add_dualConeK` (together with pointwise `Papers.arxiv_2503_04226.stableFarkas_at_iff_isClosedRegarding` in `DualCorollaries.lean`).

### 2. Sign of the Box-Ray Summand in the First Linear Infinite Primal Criterion (`\label{Cor7}`, `DGV_25_3_3.tex:2194–2206`)

- **Compiled statement**: Corollary `\label{Cor7}` (Section 4, `DGV_25_3_3.tex:2198–2205`) writes the third Minkowski summand inside the primal cone as $+\{0_X\} \times \prod_{t \in T} [\alpha_t, \beta_t] \times \mathbb{R}_-$.
- **Discrepancy**: Specializing Theorem `\label{Th1}` (`DGV_25_3_3.tex:1178–1193`) to $D = \prod_{t \in T} [\alpha_t, \beta_t]$ requires $+\{0_X\} \times (-D) \times \mathbb{R}_+ = -(\{0_X\} \times \prod_{t \in T} [\alpha_t, \beta_t] \times \mathbb{R}_-)$ (matching the subtraction sign written in Corollary `\label{Cor8}` at `DGV_25_3_3.tex:2225–2226`). With $+$ in front of $\{0_X\} \times \prod_{t \in T} [\alpha_t, \beta_t] \times \mathbb{R}_-$, downward rays along $\mathbb{R}_-$ can place $(0_X, 0_T, -1)$ directly inside the cone—making it trivially closed regarding $\{(0_X, 0_T, -1)\}$—even when statement `(7)` holds and statement `(8)` fails.
- **Lean counterexample**: `Papers.arxiv_2503_04226.exists_counterexample_cor7_printed_sign` (`LinearInfiniteSystems.lean`), on $X = \mathbb{R} \times \mathbb{R}$ and $T = \mathrm{Unit}$ with $a'_{()} = \mathrm{snd}$, $\alpha_{()} = \beta_{()} = 0$, $C = \{(x_1, x_2) \mid x_1^2 \le x_2\}$, and $f(x_1, x_2) = x_1$.
- **Repaired theorems**: `Papers.arxiv_2503_04226.linearInfinite_farkas_iff_primalClosedness` and `Papers.arxiv_2503_04226.linearInfinite_farkas_iff_primalClosedness_add_neg` (`LinearInfiniteSystems.lean`).

### 3. Domain of Quantification in Equation `(9)` and the Second Linear Infinite Primal Criterion (`\label{Cor8}`, `DGV_25_3_3.tex:2209–2229`)

- **Compiled statement**: Equation `\label{9}` (`DGV_25_3_3.tex:2210–2214`), referenced by Corollary `\label{Cor8}` (`DGV_25_3_3.tex:2218–2229`), quantifies the dual inequality over $\forall x \in X$:
  $$\exists \lambda \in \mathbb{R}^{(T)} \text{ such that } f(x) + \sum_{t \in T} \lambda_t \langle a'_t, x \rangle \ge \sum_{t \in T} (\lambda_t^+ \beta_t - \lambda_t^- \alpha_t),\; \forall x \in X.$$
- **Discrepancy**: Corollary `\label{Cor8}` is obtained by applying Theorem `\label{Th2}` (`DGV_25_3_3.tex:1389–1408`), whose dual condition `\label{2.0}` (`DGV_25_3_3.tex:1375–1377`) quantifies over $\forall x \in C$ rather than $\forall x \in X$ (in Section 6.2, $C = \mathbb{R}^n = X$, where the two coincide). When $C \subsetneq X$, requiring the inequality on all $x \in X$ can fail even when `(7)` and the closedness-regarding condition of Corollary `\label{Cor8}` hold.
- **Lean counterexample**: `Papers.arxiv_2503_04226.exists_counterexample_cor8_forall_univ` (`LinearInfiniteSystems.lean`), on $X = \mathbb{R}$ and $T = \mathrm{Unit}$ with $a'_{()} = 0$, $\alpha_{()} = \beta_{()} = 0$, $C = [1, +\infty)$, and $f(x) = x$.
- **Repaired theorem**: `Papers.arxiv_2503_04226.linearInfinite_simpleFarkas_iff_primalClosedness0` (`LinearInfiniteSystems.lean`), using `Papers.arxiv_2503_04226.LinearInfiniteSimpleDual` ($\forall x \in C$).

### 4. Quantifier Scope and Translated Conjugate Domain in the Linear Infinite Stable Farkas Criterion (`\label{Cor10}`, `DGV_25_3_3.tex:2256–2286`)

- **Compiled statement**: Corollary `\label{Cor10}` (`DGV_25_3_3.tex:2262–2285`) places $\forall (x', r) \in X' \times \mathbb{R}$ inside $(\mathcal{A}_5)$ (leaving $(x', r)$ unquantified in $(\mathcal{B}_7)$, and writing $\mathrm{dom}(f^\star - x')$ in place of $\mathrm{dom}\,f^\star - x'$ as in Proposition `\label{prop2}` at `DGV_25_3_3.tex:2004`).
- **Discrepancy**: As in Proposition `\label{prop2}`, Corollary `\label{Cor10}` is an immediate specialization of Proposition `\label{prop2}` to $Y = \mathbb{R}^T$ and $D = \prod_{t \in T} [\alpha_t, \beta_t]$; quantifying $(x', r)$ separately on each side makes both sides false at $(0, f(\bar{x}) + 1)$ even when $\mathrm{epi}\,f^\star + \widetilde{K}$ is not $w^\star$-closed, whereas quantifying $\forall (x', r) \in X' \times \mathbb{R}$ outside the equivalence with $u' \in \mathrm{dom}\,f^\star - \{x'\}$ yields the exact characterization.
- **Lean counterexample**: `Papers.arxiv_2503_04226.exists_counterexample_cor10_separate_quantifiers` (`LinearInfiniteSystems.lean`), on $X = \mathbb{R} \times \mathbb{R}$ and $T = \mathrm{Unit}$ with $a'_{()} = \mathrm{snd}$, $\alpha_{()} = \beta_{()} = 0$, $C = \{(x_1, x_2) \mid x_1^2 \le x_2\}$, and $f \equiv 0$.
- **Repaired theorem**: `Papers.arxiv_2503_04226.linearInfinite_stableFarkas_iff_isClosed` (together with pointwise `Papers.arxiv_2503_04226.linearInfinite_stableFarkas_at_iff_isClosedRegarding` in `LinearInfiniteSystems.lean`).

### 5. Reference Point in the Optimality Condition for `(P)` (`\label{prop61nw}`, `DGV_25_3_3.tex:2431–2452`)

- **Compiled statement**: Proposition `\label{prop61nw}` (Section 6.1, `DGV_25_3_3.tex:2432–2452`) assumes that $\mathrm{epi}\,f^\star + K$ is $w^\star$-closed regarding $\{(0_{X'}, 0)\}$ for a feasible point $\bar{x} \in C \cap \mathbb{A}^{-1}(D) \cap \mathrm{dom}\,f$.
- **Discrepancy**: In the proof of $\mathrm{(i)} \Longrightarrow \mathrm{(ii)}$ (`DGV_25_3_3.tex:2456–2469`), Theorem `\label{Th3}` is applied to $f - \alpha$ with $\alpha = f(\bar{x}) \in \mathbb{R}$. Since $(f - \alpha)^\star = f^\star + \alpha$, one has
  $$\mathrm{epi}\,(f - \alpha)^\star + K = \{(0_{X'}, \alpha)\} + (\mathrm{epi}\,f^\star + K),$$
  so $w^\star$-closedness of $\mathrm{epi}\,(f - \alpha)^\star + K$ regarding $\{(0_{X'}, 0)\}$ is equivalent to $w^\star$-closedness of $\mathrm{epi}\,f^\star + K$ regarding $\{(0_{X'}, -f(\bar{x}))\}$ (which coincides with $\{(0_{X'}, 0)\}$ when $f(\bar{x}) = 0$). When $f(\bar{x}) < 0$, $(f + \delta_{B \cap C})^\star(0_{X'}) = -f(\bar{x}) > 0$ at an optimal solution $\bar{x}$, so $(0_{X'}, 0) \notin \overline{\mathrm{epi}\,f^\star + K}$ holds automatically even when KKT / dual attainment fails at $(0_{X'}, -f(\bar{x}))$.
- **Lean counterexample**: `Papers.arxiv_2503_04226.exists_counterexample_prop61nw_zero_ref` (`ConstrainedMinimization.lean`), on $X = \mathbb{R} \times \mathbb{R}$ and $Y = \mathbb{R}$ with $\mathbb{A} = \mathrm{snd}$, $C = \{(x_1, x_2) \mid x_1^2 \le x_2\}$, $D = \{0\}$, $f(x_1, x_2) = -x_1 - 1$, and optimal solution $\bar{x} = (0, 0)$ ($f(\bar{x}) = -1$), satisfying $w^\star$-closedness of $\mathrm{epi}\,f^\star + K$ regarding $\{(0, 0)\}$ while both conditions `(ii)` and `(iii)` fail.
- **Repaired theorems**: `Papers.arxiv_2503_04226.optimality_tfae`, `Papers.arxiv_2503_04226.isPrimalOptimal_iff_exists_fenchelConjugate_le`, and `Papers.arxiv_2503_04226.isPrimalOptimal_iff_zero_mem_subdifferential_sum` (with $f(\bar{x}) = 0$ specialization `Papers.arxiv_2503_04226.optimality_tfae_of_eq_zero`, in `ConstrainedMinimization.lean`).
