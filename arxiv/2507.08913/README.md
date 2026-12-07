# Revisiting Convergence: Shuffling Complexity Beyond Lipschitz Smoothness (`arXiv:2507.08913v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file records localized mathematical discrepancies and explicit formalization adjustments relative to the compiled LaTeX source `icml_2025.tex` (`arXiv:2507.08913v1`) encountered during formalization. Each substantive source discrepancy is accompanied by a formal counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with a proved adjusted formulation used in all downstream results.

### 1. Extraneous square in Lemma A.4 (`icml_2025.tex:681–684`)

- **Source statement**: For $t < \tau$ and $\eta_t \le \frac{1}{2L}$, Lemma A.4 (`icml_2025.tex:683`) states
  $$\|w_0^{(t)} - w_k^{(t)}\|^2 \le \frac{G'}{\ell(2G')}.$$
- **Note**: The proof immediately following (`icml_2025.tex:686–710`) proves the unsquared bound $\|w_0^{(t)} - w_k^{(t)}\| \le \frac{G'}{\ell(2G')}$, which is also the inequality required to keep $w_k^{(t)}$ inside the smoothness ball $\mathcal{B}(w_0^{(t)}, G'/\ell(2G'))$. The squared form does not hold as stated when $G'/\ell(2G') > 1$.
- **Counterexample**: `Papers.arxiv_2507_08913.lemma_epsilon_sq_counterexample` (`Papers/arxiv_2507_08913/Algorithm.lean`) exhibits a $1$-dimensional $n=1$ quadratic instance $f_0(w) = \frac{1}{2}\|w\|^2$, $\ell \equiv 1$, $A = \sigma = 1$, $w_0 = 100$ ($\Delta_1 = 5000$), $\delta = \frac{1}{4}$ ($H = 4\Delta_1/\delta = 80000$, $G = 400$), $\eta = \frac{1}{2}$ satisfying all standing hypotheses with $0 < \tau$, where $\|w_0 - w_1\| = 50 \le 800 + \sqrt{2} = G'/L$ yet $\|w_0 - w_1\|^2 = 2500 > G'/L$.
- **Formalization**: `Papers.arxiv_2507_08913.norm_epochIter_sub_le` (and its per-epoch form `norm_shufflingEpoch_sub_le`) proves the unsquared bound $\|w_k^{(t)} - w_0^{(t)}\| \le G' / \ell(2G')$, which suffices for every downstream argument in the paper.

### 2. Missing escape condition in Lemma A.8 (`icml_2025.tex:929–944`)

- **Source statement**: Lemma A.8 (`icml_2025.tex:931`) states that if $H \ge \frac{3\sigma^2}{4\mu}\log\bigl(\frac{4}{\epsilon}\bigr) + \Delta_1$ and $\eta_t = \eta$, then $\tau \ge \frac{2}{\mu\eta}\log\bigl(\frac{4}{\epsilon}\bigr)$.
- **Note**: The stopping time $\tau$ is truncated at the horizon $T$ (with $1$-based indexing in the paper, $\tau \le T + 1$; with $0$-based indexing in Lean, $\tau \le T$). The proof (`icml_2025.tex:934–944`) uses $F(w_0^{(\tau)}) - F^* > H$, which holds only on the event that the algorithm actually escapes before $T$. When $T$ is small (so the trajectory never escapes and $\tau$ hits the horizon cap), the inequality $\tau \ge \frac{2}{\mu\eta}\log(4/\epsilon)$ can fail even though all standing assumptions and stepsize bounds hold.
- **Counterexample**: `Papers.arxiv_2507_08913.lemma_valueofH_counterexample` (`Papers/arxiv_2507_08913/StronglyConvex.lean`) constructs a $1$-dimensional $n=1$ strongly convex quadratic instance $f_0(w) = \frac{1}{2}\|w\|^2$ with $T = 1$ and $\epsilon = \frac{1}{100}$ satisfying all standing hypotheses, stepsize bounds, and $H \ge \frac{3\sigma^2}{4\mu}\log(4/\epsilon) + \Delta_1$, yet $\tau + 1 \le 2 < \frac{2}{\mu\eta}\log(4/\epsilon)$.
- **Formalization**: `Papers.arxiv_2507_08913.escapeTime_gt_of_lt` proves the sharp bound under the escape hypothesis $\tau < T$ (for any real scalar $c$, in particular $c = \log(4/\epsilon)$): $\frac{2}{\mu\eta} c < \tau$. In `strongly_convex_random_reshuffling` (Theorem 4.8), the proof operates on the non-escape event $\tau = T$ directly via `prob_escape_le` without needing the unconditioned form of Lemma A.8.

### 3. Sublevel set and missing smoothness stepsize bound in Theorem 4.12 (`icml_2025.tex:433–439`)

- **Source statement**: Theorem 4.12 (`icml_2025.tex:433–439`, without the bounded-variance assumption) defines $S = \{w \mid F(w) \le F(w_0^{(1)})\}$, $G' = \max\{\|\nabla f(w; i)\| \mid w \in S,\, i \in [n]\}$, $L = \ell(2G')$, and assumes only
  $$\eta \le \frac{1}{G'}\sqrt{\frac{3\epsilon}{2L}}, \qquad T \ge \frac{\|w_0^{(1)} - w_*\|^2}{\eta \epsilon},$$
  claiming $\|\nabla F(w_0^{(t)})\| \le G$ for all $1 \le t \le T$ and $\min_{t \in [T]} F(w_0^{(t)}) - F^* \le \epsilon$.
- **Note**: Two related gaps occur in the literal statement:
  1. The inductive proof (`icml_2025.tex:1132–1151`) maintains invariance of the **Euclidean ball** $\|w_0^{(t)} - w_*\| \le \|w_0^{(1)} - w_*\|$ rather than the sublevel set $S = \{w \mid F(w) \le F(w_0^{(1)})\}$. For a convex finite sum $F$, an iterate can satisfy $\|w_0^{(t)} - w_*\| \le \|w_0^{(1)} - w_*\|$ while lying outside $S$, or—absent a smoothness stepsize bound—can overshoot $S$ on the first epoch.
  2. The stepsize condition $\eta \le \frac{1}{G'}\sqrt{\frac{3\epsilon}{2L}}$ alone does not enforce the smoothness step-size restriction $\eta \le \frac{1}{2L}$ needed for the per-epoch smoothness ball containment (Lemma A.4) and convex descent recursion (Equation (12), `icml_2025.tex:1091`) when $\epsilon$ is not tiny relative to $(G')^2 / L$.
- **Counterexample**: `Papers.arxiv_2507_08913.theorem_nonstronglyany_counterexample` (`Papers/arxiv_2507_08913/Convex.lean`) constructs a $1$-dimensional $n=2$ smooth convex finite-sum instance ($g_0(x) = e^{-K(x + s)} + \frac{1}{2}x^2 - 10x$, $g_1(x) = e^{K(x - s)} + \frac{1}{2}x^2 + 10x$ with $K = 10^{12}$, $s = 1 + 200/K$, $w_0 = 1$, $w_* = 0$, $\epsilon = \frac{1}{10}$) satisfying all literal hypotheses of Theorem 4.12, yet $F(w_0^{(t)}) - F^* > \epsilon$ for every $t \le T$ and $\|\nabla F(w_0^{(2)})\| > G'$.
- **Formalization**: `Papers.arxiv_2507_08913.convex_arbitrary_shuffling` defines $G' = \text{ballMaxGradNorm}(f, w_0, w_*)$ as the maximum component gradient norm over the compact closed ball $\overline{B}(w_*, \|w_0 - w_*\|)$ and includes the smoothness stepsize condition $\eta \le \frac{1}{2L}$ alongside $\eta G' \le \sqrt{\frac{3\epsilon}{2L}}$ and $T \ge \|w_0 - w_*\|^2 / (\eta\epsilon)$. Under these hypotheses, the ball invariance induction closes cleanly and yields an epoch $t < T$ with $F(w_0^{(t)}) - F^* \le \epsilon$ and $\|\nabla F(w_0^{(s)})\| \le G'$ for all $s \le t$.

### 4. Explicit proof/domain guards and non-asymptotic bounds in Theorems 4.4, 4.6, 4.8, 4.9, 4.11, and 4.12

- **Non-increasing positive stepsizes (Theorems 4.4 & 4.6, `icml_2025.tex:224, 311–316, 329–333, 812, 846, 899`)**: `nonconvex_random_reshuffling` and `nonconvex_arbitrary_shuffling` make explicit the Algorithm 1 non-increasing stepsize condition `AntitoneOn ηSeq (Set.Iio T)` (`icml_2025.tex:224`, used at `icml_2025.tex:846` and `918`) and strict positivity `∀ t < T, 0 < ηSeq t` (`icml_2025.tex:812, 899`) to guard the `ηSeq (T - 1)` denominator.
- **Non-zero initial suboptimality guard (Theorem 4.8, `icml_2025.tex:351–358`)**: `strongly_convex_random_reshuffling` makes explicit `0 < Δ₁` (`0 < finiteSumObj f w₀ - objInf (finiteSumObj f)`) so the cubic threshold `(T σ² L² / (n Δ₁))^(1/3)` (`icml_2025.tex:355`) and `H` avoid division by zero.
- **Non-asymptotic epoch bounds and cleared denominators (Theorem 4.9, `icml_2025.tex:367–374`; Theorems 4.11 & 4.12, `icml_2025.tex:421–427, 433–439`)**: `strongly_convex_arbitrary_shuffling` replaces the asymptotic condition $T = \widetilde{\mathcal{O}}(\epsilon^{-1/2})$ (`icml_2025.tex:371`) with the explicit non-asymptotic epoch bounds `2 * Δ₁ ≤ T^2 * ε` and `288 * L^2 * σ_*^2 * (log T)^2 ≤ μ^3 * ε * T^2`, and clears the `σ_*^2` denominator in `9 * (μ^2 + L^2) * σ_*^2 * η ≤ Δ₁ * μ^2` so the theorem also holds when $\sigma_* = 0$. Similarly, `convex_random_reshuffling` and `convex_arbitrary_shuffling` clear the `σ_*^2` and `G'` denominators in `hη_ub3` and `hη_eps` to guard against totalized division by zero at $\sigma_* = 0$ or $G' = 0$.

## Source & Attribution

- **Title**: *Revisiting Convergence: Shuffling Complexity Beyond Lipschitz Smoothness*
- **Author(s)**: Qi He, Peiran Yu, Ziyi Chen, Heng Huang
- **Copyright**: Copyright © 2025 Qi He, Peiran Yu, Ziyi Chen, Heng Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.08913 (`arXiv:2507.08913v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical theory in `icml_2025.tex` (`arXiv:2507.08913v1`). Every compiled definition, assumption, intermediate lemma, and convergence theorem in Sections 2–4 and Appendix A (nonconvex, strongly convex, and non-strongly convex finite-sum objectives under both random reshuffling and arbitrary shuffling schemes) is proved in `namespace Papers.arxiv_2507_08913` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatic pillars.

Three localized statement discrepancies found during formalization (in Lemma A.4, Lemma A.8, and Theorem 4.12) together with explicit proof/domain guards and non-asymptotic bounds are documented in [Formalization Notes](#formalization-notes), each discrepancy accompanied by a formal counterexample theorem and a proved adjusted formulation; all downstream theorems are proved in full. Section 5 of the paper reports empirical experiments and training plots, which are out of formalization scope.

## Module Structure

- [`Papers/arxiv_2507_08913/Algorithm.lean`](Papers/arxiv_2507_08913/Algorithm.lean): finite-sum objective `finiteSumObj`, infimum `objInf`, generalized smoothness and variance assumptions (`IsL0L1HessianSmooth`, `IsAlmostEverywhereLSmooth`, `HasSubquadraticComponentSmoothness`, `HasBoundedGradientVariance`), shuffling algorithm (`shufflingEpoch`, `shufflingIterate`, `epochIter`), escape stopping time `escapeTime`, random-reshuffling product probability measure `rrMeasure`, component gradient bound (`norm_component_grad_le`), epoch iterate drift bound (`norm_epochIter_sub_le` and `lemma_epsilon_sq_counterexample`), and per-epoch descent inequality (`epoch_descent_le`).
- [`Papers/arxiv_2507_08913/Nonconvex.lean`](Papers/arxiv_2507_08913/Nonconvex.lean): random-reshuffling epoch drift variance (`expected_epoch_drift_sq_le`, `expected_sum_epoch_diff_sq_le`), stopped-process Lyapunov bounds (`expected_stopped_excess_add_grad_sq_le`, `expected_stopped_excess_le`), escape probability bound (`prob_escape_le`), nonconvex random reshuffling (`nonconvex_random_reshuffling`), deterministic epoch drift (`sum_epoch_drift_sq_le`), nonconvex arbitrary shuffling (`nonconvex_arbitrary_shuffling`), and non-vacuity witness (`nonconvex_hypotheses_nonempty`).
- [`Papers/arxiv_2507_08913/StronglyConvex.lean`](Papers/arxiv_2507_08913/StronglyConvex.lean): Polyak–Łojasiewicz inequality and minimizer existence (`polyak_lojasiewicz_of_strongConvex`, `exists_isMinOn_of_strongConvex`, `strongConvex_le_ballLSmooth`), stopping-time lower bound (`escapeTime_gt_of_lt` and `lemma_valueofH_counterexample`), strongly convex random reshuffling (`strongly_convex_random_reshuffling`), sublevel-set gradient bound (`sublevelSet`, `sublevelMaxGradNorm`), strongly convex arbitrary shuffling (`strongly_convex_arbitrary_shuffling`), and non-vacuity witness (`strongly_convex_hypotheses_nonempty`).
- [`Papers/arxiv_2507_08913/Convex.lean`](Papers/arxiv_2507_08913/Convex.lean): per-epoch convex distance inequality (`epoch_dist_sq_convex`), non-strongly convex random reshuffling (`convex_random_reshuffling`), closed-ball gradient bound (`ballMaxGradNorm`), non-strongly convex arbitrary shuffling (`convex_arbitrary_shuffling` and `theorem_nonstronglyany_counterexample`), and non-vacuity witness (`convex_hypotheses_nonempty`).

## Shared Mathematical Foundations

Paper-independent analytical and probabilistic prerequisites are placed in `PaperLib/`:

- `PaperLib.Optimization.FirstOrder.SubquadraticSmoothness`: ball-local generalized $\ell$-smoothness (`Optimization.IsBallLSmooth`), subquadratic growth moduli (`Optimization.IsSubquadraticModulus`), sublevel gradient bound (`Optimization.gradSublevelSup`), ball Lipschitz smoothness, descent lemma, and convex Bregman cocoercivity.
- `PaperLib.Probability.Combinatorics.RandomPermutation.PrefixVariance`: random-permutation sampling-without-replacement prefix variance bound (`Equiv.Perm.integral_sum_prefixMean_sub_sq_le_quarter`) and tail variance identity (`Equiv.Perm.integral_sum_tail_sq`).

## Paper-to-Lean Correspondence

| Paper Reference (`icml_2025.tex`) | Lean Declaration (`Papers.arxiv_2507_08913.*`) | Notes |
|---|---|---|
| Definition 2.1 (`icml_2025.tex:169`) | `IsL0L1HessianSmooth`, `IsL0L1HessianSmooth.isAlmostEverywhereLSmooth` | $(L_0, L_1)$-smoothness implies a.e. $\ell$-smoothness |
| Definition 2.2 (`icml_2025.tex:179`) | `Optimization.IsBallLSmooth` | Canonical carrier in `PaperLib` |
| Definition 2.3 (`icml_2025.tex:188`) | `IsAlmostEverywhereLSmooth` | Almost-everywhere $\ell$-smoothness |
| Assumptions 4.1–4.3, 4.7, 4.10 (`icml_2025.tex:242, 247, 273, 346, 416`) | `BddBelow (Set.range (finiteSumObj f))`, `HasSubquadraticComponentSmoothness`, `HasBoundedGradientVariance`, `StrongConvexOn`, `ConvexOn` | Standing assumptions |
| Algorithm 1 (`icml_2025.tex:216`) | `shufflingEpoch`, `shufflingIterate`, `epochIter`, `rrMeasure` | Arbitrary and random reshuffling |
| Lemma A.1 (`icml_2025.tex:625`) | `Optimization.IsBallLSmooth.lipschitz_on_closedBall`, `.apply_le_add_inner_add_div_norm_sq` | Ball smoothness & descent in `PaperLib` |
| Lemma A.3 (`icml_2025.tex:669`) | `Optimization.IsBallLSmooth.norm_gradient_le_gradSublevelSup` | Sublevel gradient bound in `PaperLib` |
| Lemma A.2 (`icml_2025.tex:634`) | `norm_component_grad_le` | Component gradient bound $G'$ |
| Lemma A.4 (`icml_2025.tex:681`) | `norm_epochIter_sub_le`, `lemma_epsilon_sq_counterexample` | Repaired (see `## Formalization Notes`) |
| Lemma A.5 (`icml_2025.tex:746`) | `expected_stopped_excess_le` | Stopped excess objective expectation |
| Per-epoch descent (`icml_2025.tex:760`) | `epoch_descent_le` | Per-epoch descent bound |
| Stopped drift bound (`icml_2025.tex:801`) | `expected_sum_epoch_diff_sq_le` | Stopped RR iterate drift bound |
| Stopped Lyapunov bound (`icml_2025.tex:809`) | `expected_stopped_excess_add_grad_sq_le` | Stopped Lyapunov telescoping bound |
| Lemma A.6 (`icml_2025.tex:820`) | `prob_escape_le` | Escape probability bound $\mathbb{P}(\tau < T) \le \delta / 2$ |
| Theorem 4.4 (`icml_2025.tex:311`) | `nonconvex_random_reshuffling` | High-probability nonconvex RR convergence |
| Lemma A.7 (`icml_2025.tex:897`) | `sum_epoch_drift_sq_le` | Deterministic arbitrary-shuffling drift |
| Theorem 4.6 (`icml_2025.tex:329`) | `nonconvex_arbitrary_shuffling` | Deterministic nonconvex arbitrary shuffling |
| Lemma A.8 (`icml_2025.tex:929`) | `escapeTime_gt_of_lt`, `lemma_valueofH_counterexample` | Repaired (see `## Formalization Notes`) |
| Theorem 4.8 (`icml_2025.tex:351`) | `strongly_convex_random_reshuffling` | High-probability strongly convex RR |
| Theorem 4.9 (`icml_2025.tex:367`) | `strongly_convex_arbitrary_shuffling` | Deterministic strongly convex arbitrary shuffling |
| Convex distance recursion (`icml_2025.tex:1092`) | `epoch_dist_sq_convex` | Per-epoch convex distance recursion |
| Theorem 4.11 (`icml_2025.tex:421`) | `convex_random_reshuffling` | High-probability non-strongly convex RR |
| Theorem 4.12 (`icml_2025.tex:433`) | `convex_arbitrary_shuffling`, `theorem_nonstronglyany_counterexample` | Repaired (see `## Formalization Notes`) |

## Verification

All modules compile under Lean `v4.36.0` with zero `sorry`s and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe axioms \
  --module Papers.arxiv_2507_08913.Algorithm \
  --module Papers.arxiv_2507_08913.Nonconvex \
  --module Papers.arxiv_2507_08913.StronglyConvex \
  --module Papers.arxiv_2507_08913.Convex
```
