# Formalization of `arXiv:2512.05089v7`

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Eduardo Di Santi, *"The Blueprints of Intelligence: A Functional–Topological Foundation for Perception and Representation"*, `arXiv:2512.05089v7`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Eduardo Di Santi, *"The Blueprints of Intelligence: A Functional–Topological Foundation for Perception and Representation"*, `arXiv:2512.05089v7` (`the_geometry_of_intelligence.tex`). Each entry includes a compiling Lean 4 counterexample on the intended continuous signal carrier `C([0, T], ℝ)` (`SignalSpace T`) under all standing hypotheses of the preprint, together with the amended statement proved in the formalization.

---

### 1. Theorem 3.1 & Appendix A.1: Compact Closure vs. Compactness

- **Source location**: `the_geometry_of_intelligence.tex`, Section 3.2, Theorem 3.1, and Appendix A.1.
- **Note**: Theorem 3.1 states that if the family $\{f(s, \theta) : s \in \mathcal{S}, \theta \in \Theta\}$ is uniformly bounded and equicontinuous on $[0, T]$, then the perceptual set $\mathcal{M} = \{f(s, \theta) : s \in \mathcal{S}, \theta \in \Theta\}$ itself is compact in $C^0([0, T])$. Appendix A.1 concludes compactness directly from the Arzelà–Ascoli compact-closure property (*"has compact closure in $C^0([0, T])$. Thus $\mathcal{M}$ is compact"*) without assuming that $\mathcal{M}$ is closed in $C^0([0, T])$ (or that $\mathcal{S} \times \Theta$ is compact with $f$ continuous).
- **Compiling counterexample**: For every $T \ge 0$, take $\mathcal{S} = \{q \in \mathbb{Q} : 0 < q < 1\}$, $\Theta = \{()\}$, and constant signals $f(q, ())(t) = q$. This family is nonempty, uniformly bounded by $1$, and uniformly equicontinuous (zero temporal oscillation), and its closure in $C([0, T], \mathbb{R})$ is compact, yet $\mathcal{M}$ is not compact because the constant signal $t \mapsto \sqrt{2}/2$ belongs to $\overline{\mathcal{M}} \setminus \mathcal{M}$.
  - Lean counterexamples in `Papers.arxiv_2512_05089.PerceptualSet`:
    - `rationalConstSignalFamily_counterexample`
    - `not_forall_isCompact_perceptualSet_of_uniformlyBounded_equicontinuous`
- **Amended formalization**: `isCompact_closure_perceptualSet` proves compactness of `closure (perceptualSet f S Θ)` from uniform boundedness and equicontinuity alone; `isCompact_perceptualSet_of_isClosed` adds closedness of `perceptualSet f S Θ`; and `isCompact_perceptualSet_of_isCompact_of_continuousOn` proves compactness of `perceptualSet f S Θ` when `S` and `Θ` are compact and `Function.uncurry f` is continuous on `S ×ˢ Θ` (the hypothesis pattern used in the synthetic generator appendices).

---

### 2. Theorem 5.1 & Appendix A.5: Generator Continuity and Sampling Assumptions

- **Source location**: `the_geometry_of_intelligence.tex`, Section 5.2, Theorem 5.1, and Appendix A.5.
- **Note**: Theorem 5.1 states that if samples $(s_i, \theta_i)$ have support dense in $\mathcal{S} \times \Theta$, then $\hat{r}_n = \max_{1 \le i \le n} \|f(s_i, \theta_i) - x_0\|_\infty \to r$ almost surely as $n \to \infty$, and Appendix A.5 infers $f(s_{i_k}, \theta_{i_k}) \to x^\star$ from a subsequence $(s_{i_k}, \theta_{i_k}) \to (s^\star, \theta^\star)$ without assuming continuity of $(s, \theta) \mapsto f(s, \theta)$ on $\mathcal{S} \times \Theta$ (nor specifying boundedness of $\mathcal{M}$ or i.i.d./ergodic sampling across $i$). Even when $\mathcal{M}$ is compact and the samples are i.i.d. with full support on $\mathcal{S} \times \Theta$, a discontinuous generator can realize its extremal signal only on a null set of parameters.
- **Compiling counterexample**: For every $T \ge 0$, take $\mathcal{S} = [0, 1]$, $\Theta = \{()\}$, $\nu$ the Lebesgue probability measure on $[0, 1] \times \{()\}$, i.i.d. coordinate draws $Z_i \sim \nu$ on the infinite product space, $x_0 = 0$, and the spike generator $f(1/2, ()) = 1$, $f(s, ()) = 0$ for $s \neq 1/2$. Then $\mathcal{M} = \{0, 1\}$ is compact in $C([0, T], \mathbb{R})$, $r(\mathcal{M}, 0) = 1$, and $\nu$ has full support $[0, 1] \times \{()\}$, yet $\mathbb{P}(\forall n,\, \hat{r}_n = 0) = 1$, so $\hat{r}_n \not\to 1$ almost surely.
  - Lean counterexample in `Papers.arxiv_2512_05089.MonteCarloRadius`:
    - `discontinuousGenerator_mc_counterexample`
- **Amended formalization**: `tendsto_empiricalRadius_of_dense_range` proves convergence for any trajectory dense in a nonempty bounded set $\mathcal{M}$, and `ae_tendsto_empiricalRadius_mc` proves almost-sure convergence $\hat{r}_n \to r$ under explicit i.i.d. sampling (`ProbabilityTheory.IsIIDSample`), boundedness of $\mathcal{M}$, and continuity of `(s, θ) ↦ f s θ` on `S ×ˢ Θ`.

---

### 3. Proposition 5.2 & Appendix A.6: Symmetric Hausdorff Distance vs. Point-to-Set Infimum Distance

- **Source location**: `the_geometry_of_intelligence.tex`, Section 5.3, Proposition 5.2, and Appendix A.6.
- **Note**: Proposition 5.2 writes the minimum-distance recognition criterion as $d_H(\{x\}, \mathcal{M}) < \varepsilon$, and Appendix A.6 writes *"For singleton sets $\{x\}$, the Hausdorff distance reduces to: $d_H(\{x\}, \mathcal{M}) = \inf_{y \in \mathcal{M}} \|x - y\|_\infty$."* While the directed excess $e(\{x\}, \mathcal{M}) = \mathrm{dist}(x, \mathcal{M})$ equals $\inf_{y \in \mathcal{M}} \|x - y\|_\infty$, the standard symmetric Hausdorff distance (as in Edgar 2008, cited in Section 5.1) is $d_H(\{x\}, \mathcal{M}) = \max\bigl(\inf_{y \in \mathcal{M}} \|x - y\|_\infty,\, \sup_{y \in \mathcal{M}} \|y - x\|_\infty\bigr) = \sup_{y \in \mathcal{M}} \|y - x\|_\infty$, which equals the perceptual radius $r(\mathcal{M}, x)$ rather than $\inf_{y \in \mathcal{M}} \|x - y\|_\infty$ whenever $\mathcal{M}$ contains more than one point.
- **Compiling counterexample**: For every $T \ge 0$, take the compact nonempty set $\mathcal{M} = \{0, 1\} \subset C([0, T], \mathbb{R})$ of constant signals $0$ and $1$, observed signal $x = 0 \in \mathcal{M}$, and tolerance $\varepsilon = 1/2$. Then $\mathrm{dist}(x, \mathcal{M}) = 0 < 1/2$, whereas $d_H(\{x\}, \mathcal{M}) = 1 \ge 1/2$.
  - Lean counterexample in `Papers.arxiv_2512_05089.MonteCarloRadius`:
    - `hausdorffDist_singleton_ne_infDist_counterexample`
- **Amended formalization**: `infDist_lt_iff_exists_mem_norm_sub_lt` and `exists_mem_norm_sub_eq_infDist` establish the intended minimum-distance equivalence and attainment for `Metric.infDist x M`, while `hausdorffDist_singleton_eq_perceptualRadius` and `hausdorffDist_singleton_lt_iff_forall_mem_norm_sub_lt` prove the exact symmetric Hausdorff identities $d_H(\{x\}, \mathcal{M}) = r(\mathcal{M}, x)$ and $d_H(\{x\}, \mathcal{M}) < \varepsilon \iff \forall y \in \mathcal{M},\, \|x - y\|_\infty < \varepsilon$.

## Source & Attribution

- **Title**: *The Blueprints of Intelligence: A Functional–Topological Foundation for Perception and Representation*
- **Author(s)**: Eduardo Di Santi
- **Copyright**: Copyright © 2026 Eduardo Di Santi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.05089 (`arXiv:2512.05089v7`); arXiv cs.LG (2025/2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, propositions, online algorithm recurrences, synthetic functional manifold constructions, and appendix proofs of `arXiv:2512.05089v7` are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external axiom declarations and zero open-conjecture hypotheses.

Notes on scope and formalization fidelity:

- **Statement discrepancies and repairs**: Three mathematical statement discrepancies in `arXiv:2512.05089v7` (Theorem 3.1 compact closure vs. closedness, Proposition 5.2 symmetric Hausdorff distance `d_H({x}, 𝓜)` vs. point-to-set infimum distance `dist(x, 𝓜)`, and Theorem 5.1 generator continuity and i.i.d. sampling hypotheses) are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.
- **Appendix A.4 discretization map**: In the proof of Theorem 4.2 (Appendix A.4), the finite-resolution sampling map `π_N : C([0, T], ℝ) → ℝ^{N+1}` need not be injective on an infinite-dimensional compact set `𝓜`, so `Φ ∘ π_N⁻¹` is replaced in the formal proof by extending `Φ` continuously to `C([0, T], ℝ)` via the Tietze extension theorem and pulling back along the continuous piecewise-linear polygonal reconstruction operator `polygonalReconstruct`, whose uniform discretization error on compact `𝓜` vanishes as `N → ∞`.
- **Synthetic generator regularity**: In the synthetic electromechanical actuation generator, adjacent envelope segments meet continuously via piecewise-linear clamped transitions across `[0, T]`, and in the McSharry and Gaussian synthetic ECG generators, nonzero Gaussian widths `σ_k ≠ 0` (bounded away from `0` on compact parameter sets) avoid division-by-zero singularities in `exp(-(t - t_k)² / (2 σ_k²))`.
- **Empirical evaluations**: Section 7 empirical saturation curves and Table 1–2 measurements on external sensor datasets (Chinese Railway Point Machine, NASA Battery Aging, MIT-BIH Arrhythmia, NSRDB solar irradiance, and NOAA tidal records, plus MNIST / Spoken MNIST benchmarks) are numerical experiments rather than mathematical theorem statements.

## Module Structure

- [`Papers/arxiv-2512.05089.lean`](Papers/arxiv_2512_05089/) — Top-level umbrella re-exporting all modules for `Papers.arxiv_2512_05089`.
- [`PerceptualSet.lean`](Papers/arxiv_2512_05089/PerceptualSet.lean) — Observation window `[0, T]`, Banach space `C([0, T], ℝ)`, deterministic perceptual sets `perceptualSet`, Arzelà–Ascoli compactness (Theorem 3.1) + rational counterexample, perceptual radius `perceptualRadius` (Proposition 3.2), singleton Hausdorff equivalence, closed-ball containment, and extremal attainment (Sections 3.1–3.3, 5.1, Appendices A.1–A.2).
- [`UniversalApproximation.lean`](Papers/arxiv_2512_05089/UniversalApproximation.lean) — Uniform continuity of perceptual functionals (Proposition 4.1), uniform grid evaluation `uniformGridEval`, polygonal reconstruction `polygonalReconstruct`, and universal approximation (Theorem 4.2) for shallow sigmoidal networks, depth-2 `NeuralNetwork.ANN` architectures, logistic networks, and ReLU ridge networks (Sections 4.1–4.2, Appendices A.3–A.4).
- [`MonteCarloRadius.lean`](Papers/arxiv_2512_05089/MonteCarloRadius.lean) — Empirical perceptual radius `empiricalRadius`, Algorithm 1 online recurrence and accumulated manifold `empiricalManifold`, early-warning condition, deterministic and i.i.d. Monte Carlo consistency (Theorem 5.1) + discontinuous-generator counterexample, minimum-distance identification (Proposition 5.2) + two-point Hausdorff counterexample, self-supervised radius recovery (Proposition 5.3), finite-dimensional norm equivalence, and unit-sphere cosine-distance equivalence (Sections 5.2–5.4, 6.1, 6.3–6.4, Algorithm 1, Remark 6.1, Appendices A.5–A.6).
- [`SyntheticGenerators.lean`](Papers/arxiv_2512_05089/SyntheticGenerators.lean) — Smooth basis perturbations `basisPerturbation`, electromechanical AC actuation and sliding-window RMS manifolds (electromechanical generator appendix), battery discharge voltage manifold (battery discharge generator appendix), and 5-wave McSharry and 3-wave Gaussian synthetic ECG manifolds (synthetic ECG generators appendix).
- [`IntendedDomainWitnesses.lean`](Papers/arxiv_2512_05089/IntendedDomainWitnesses.lean) — Non-degenerate concrete instantiations verifying joint satisfiability across the compactness, finite perceptual radius, uniform continuity, `NeuralNetwork.ANN` approximation, i.i.d. Monte Carlo convergence, and domain-generator compactness theorems.
- `## Formalization Notes` — Statement discrepancies, compiling counterexamples, and amended theorems for `arXiv:2512.05089v7`.

## Verification

Verified with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2512_05089'
lake exe axioms --module 'Papers.arxiv_2512_05089'
```
