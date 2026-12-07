# Hölder Continuity of Bounded Harmonic Functions on Unbounded Lipschitz Epigraphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Marijan Marković's characterization of global $\alpha$-Hölder continuity for bounded harmonic functions on strict epigraphs of Lipschitz functions.

## Formalization Notes

The qualitative statements and linear constant dependence in Marković (`arXiv:2507.14511v1`, compiled source `Harmonic_on_Epigraph.tex`, dated `2025-07-19`) hold as intended. Two explicit quantitative constant steps in the proof of Theorem 1.1 require slightly larger valid constants, recorded below with formalized counterexamples and repairs.

### 1. Part I Quadratic Constant Upper Bound (`2 / γ ≤ 7 K_N`)

- **Source location**: `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`), Section 2, Proof of Theorem 1.1, *I part*, lines 374–381.
- **Note**: Choosing the unique root $\gamma \in (0, 1)$ of $\frac{2\gamma K_N}{(1-\gamma)^2} = \frac{1}{2}$ yields $A_\lambda \le \frac{2}{\gamma} C$. The text then states the inequality $\frac{2}{\gamma} \le 7 K_N$ and sets $C_1 = 7 K_N C$. However, solving the quadratic equation gives $\gamma = 1 + 2K_N - 2\sqrt{K_N(K_N + 1)}$ and
  $$\frac{2}{\gamma} = 2 + 4K_N + 4\sqrt{K_N(K_N + 1)} > 8K_N + 2 > 7K_N$$
  for every $N \ge 1$ (since $K_N \ge 1$). In particular, when $N = 1$ ($K_1 = 1$), $\gamma = 3 - 2\sqrt{2}$ gives $\frac{2}{\gamma} = 6 + 4\sqrt{2} \approx 11.657 > 7$.
- **Lean counterexamples**:
  - `Papers.arxiv_2507_14511.partOne_two_div_gamma_gt_seven_mul` and `Papers.arxiv_2507_14511.partOne_two_div_gamma_gt_seven_mul_of_eq` ([`SchwarzEstimates.lean`](Papers/arxiv_2507_14511/SchwarzEstimates.lean)): prove `7 * harmonicSchwarzConst (n + 1) < 2 / γ` for every `n : ℕ` ($N = n + 1 \ge 1$) and every $\gamma \in (0, 1)$ solving `2 * γ * harmonicSchwarzConst (n + 1) / (1 - γ) ^ 2 = 1 / 2`.
  - `Papers.arxiv_2507_14511.exists_partOne_gamma_one_dim_counterexample` ([`SchwarzEstimates.lean`](Papers/arxiv_2507_14511/SchwarzEstimates.lean)): exhibits the concrete $1$-dimensional witness at $N = 1$.
- **Amended constant**: `Papers.arxiv_2507_14511.partOneConst n := 2 / partOneGamma n` ([`DerivativeBounds.lean`](Papers/arxiv_2507_14511/DerivativeBounds.lean)) uses the exact bound $\frac{2}{\gamma_n}$, which satisfies `partOneConst n ≤ 8 * harmonicSchwarzConst (n + 1) + 4 ≤ 12 * harmonicSchwarzConst (n + 1)` (`partOneConst_le_add`, `partOneConst_le`).

### 2. Part III Horizontal-Segment Boundary Distance Under `min{λ, λ'} = (1 + L)|x - y|`

- **Source location**: `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`), Section 2, Proof of Theorem 1.1, *III part*, lines 466–496.
- **Note**: For arbitrary $x = (x', x_N), y = (y', y_N) \in E_\Psi$, lines 466–470 pick $\lambda, \lambda' > 0$ with $x_N + \lambda = y_N + \lambda'$ and $\min\{\lambda, \lambda'\} = (1 + L)|x - y|$, and line 473 asserts that $d(z, \partial E_\Psi) \ge |x - y|$ for every $z \in [x_\lambda, y_{\lambda'}]$, concluding with $C_3 = (2L + 3)C + C_2$ (lines 494–496). When $N \ge 3$ and $L$ is sufficiently large, the lower bound $d(z, \partial E_\Psi) \ge |x - y|$ does not hold in general because a point in $\mathbb{R}^{N-1}$ displaced orthogonally to the segment $[x', y']$ can raise $\Psi$ close to the height of the midpoint of $[x_\lambda, y_{\lambda'}]$. Concretely, for $N = 3$ ($n = 2$), $L = 10$, $\Psi(u) = 10 \min\{\mathrm{dist}(u, (-1, 0)), \mathrm{dist}(u, (1, 0))\}$, $x = (-1, 0, \tfrac{1}{100})$, $y = (1, 0, \tfrac{1}{100})$ ($\|x - y\| = 2$), and $\lambda = \lambda' = 22 = (1 + L)\|x - y\|$, the midpoint $z = (0, 0, 22 + \tfrac{1}{100}) \in [x_\lambda, y_{\lambda'}]$ is at distance strictly less than $2$ from $(0, \tfrac{39}{20}, \Psi(0, \tfrac{39}{20})) \in \partial E_\Psi$.
- **Lean counterexample**:
  - `Papers.arxiv_2507_14511.exists_segment_verticalShift_infDist_frontier_lt_norm_sub` ([`EpigraphDistance.lean`](Papers/arxiv_2507_14511/EpigraphDistance.lean)): formally constructs the explicit $N = 3$, $L = 10$ witness satisfying all stated hypotheses with `Metric.infDist z (frontier (strictEpigraph Ψ)) < ‖x - y‖`.
  - Note that under the original choice $(1 + L)\|x - y\| \le \min\{\lambda, \lambda'\}$, every point $z \in [x_\lambda, y_{\lambda'}]$ still lies inside $E_\Psi$ with the weaker distance bound $\frac{1}{2}\|x - y\| \le \mathrm{dist}(z, \partial E_\Psi)$ (`Papers.arxiv_2507_14511.segment_verticalShift_subset_strictEpigraph` in [`EpigraphDistance.lean`](Papers/arxiv_2507_14511/EpigraphDistance.lean)).
- **Amended threshold and constant**: Increasing the vertical-shift threshold to $(1 + 2L)\|x - y\| \le \min\{\lambda, \lambda'\}$ restores $\|x - y\| \le \mathrm{dist}(z, \partial E_\Psi)$ along $[x_\lambda, y_{\lambda'}]$ (`Papers.arxiv_2507_14511.norm_sub_le_infDist_frontier_on_segment_of_two_mul` in [`EpigraphDistance.lean`](Papers/arxiv_2507_14511/EpigraphDistance.lean)), yielding the repaired global Hölder constant `(4 * (L : ℝ) + 3) * C + C₂` (`Papers.arxiv_2507_14511.partThreeConst` in [`MainTheorem.lean`](Papers/arxiv_2507_14511/MainTheorem.lean)).

## Source & Attribution

- **Title**: *A condition equivalent to the Hölder continuity of harmonic functions on unbounded Lipschitz domains*
- **Author / Creator**: Marijan Marković (Faculty of Science and Mathematics, University of Montenegro)
- **Source**: [https://arxiv.org/abs/2507.14511](https://arxiv.org/abs/2507.14511) (`arXiv:2507.14511v1`, publication date `2025-07-19`; staged TeX source `Harmonic_on_Epigraph.tex`, license metadata `SOURCE_LICENSE.txt`)
- **Copyright**: Copyright © 2025 Marijan Marković (no explicit copyright notice appears inside `Harmonic_on_Epigraph.tex`; retained under the Creative Commons license below)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided as-is without warranties of any kind; see Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Adaptation Notice**: The Lean 4 formalization modules ([`Papers/arxiv_2507_14511.lean`](Papers/arxiv_2507_14511/), `Papers/arxiv_2507_14511/*.lean`, and supporting reusable modules under `PaperLib/Analysis/Harmonic/` and `PaperLib/Analysis/Holder/LipAlphaExtension/`), together with this `README.md`, are an AI-generated adaptation translating the source preprint's mathematical definitions, statements, and proofs into Lean 4 (with two quantitative constant adjustments documented in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Foundational Assumptions

- **Axiom profile**: Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no unproven conjectures, and no external theorem axioms.
- **Mathematical scope**: Covers every formalizable definition, auxiliary estimate, theorem, proof step, and remark proposition in the compiled source `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`):
  - **Dimension generality**: Formalized over `EuclideanSpace ℝ (Fin (n + 1))` for every `n : ℕ` ($N = n + 1 \ge 1$, including $N = 1$).
  - **Vector-valued and complex-analytic extensions**: Extended beyond real-valued harmonic functions to maps valued in arbitrary real normed spaces (and complete normed spaces for closed-epigraph extensions) via Hahn--Banach, and specialized to complex-analytic maps on planar Lipschitz epigraph preimages in `ℂ`.
  - **$\mathrm{Lip}_\alpha$-extension domain framework**: Proves the Gehring--Martio curve characterization of $\mathrm{Lip}_\alpha$-extension domains ($0 < \alpha < 1$), verifies directly that every strict epigraph $E_\Psi$ of a Lipschitz function satisfies the Gehring--Martio curve bound, and derives the gradient-to-global-Hölder proposition from Section 2's Remark. (Historical background citations in Section 1 and the general remark on uniform/John domains are expository context rather than formal claims of this paper.)
  - **Intended-domain non-vacuity**: Provides an explicit $2$-dimensional non-constant harmonic witness $\Psi(t) = |t_0| / 2$, $U(x) = (x_1 + 1) / (x_0^2 + (x_1 + 1)^2)$ for $\alpha = 1/2$ instantiating all hypotheses and conclusions of the main theorem (`Papers.arxiv_2507_14511.exists_main_theorem_intended_domain_witness`).
- **Source statement notes**: Two quantitative constant bounds in the compiled proof of Theorem 1.1 require repaired upper bounds (`7 * K_N < 2 / γ` in Part I, and `min{λ, λ'} = (1 + L)|x - y|` allowing `d(z, ∂E_Ψ) < |x - y|` in Part III for $N = 3, L = 10$). Both discrepancies are formally refuted on genuine Euclidean carriers and repaired without altering any qualitative theorem statement; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`Harmonic_on_Epigraph.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Paper umbrella re-export | [`Papers/arxiv_2507_14511.lean`](Papers/arxiv_2507_14511/) | Re-exports all seven paper modules (`Papers.arxiv_2507_14511`) |
| Reusable harmonic Schwarz lemma | [`PaperLib/Analysis/Harmonic/SchwarzLemma.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Harmonic/SchwarzLemma.lean) | `InnerProductSpace.harmonicSchwarzConst`, `HarmonicOnNhd.norm_fderiv_zero_le_harmonicSchwarzConst`, `HarmonicOnNhd.norm_gradient_zero_le_harmonicSchwarzConst` |
| Reusable gradient-to-boundary-distance estimates | [`PaperLib/Analysis/Harmonic/GradientDistance.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Harmonic/GradientDistance.lean) | `Metric.infDist_frontier_pos_of_isOpen`, `HarmonicOnNhd.norm_fderiv_le_mul_div_infDist_frontier`, `HarmonicOnNhd.norm_gradient_le_mul_div_infDist_frontier`, `HarmonicOnNhd.tendsto_norm_gradient_infDist_frontier` |
| Reusable Hölder seminorms, curve integrals & extension domains | [`PaperLib/Analysis/Holder/LipAlphaExtension/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Holder/LipAlphaExtension/Defs.lean) | `Metric.IsGlobalHolderOn`, `Metric.IsLocalHolderOn`, `Metric.rectifiableDensityIntegral`, `Metric.IsLipAlphaExtensionDomain`, `Metric.HasGehringMartioCurveBound` |
| Reusable Gehring--Martio criterion & gradient-to-Hölder bound | [`PaperLib/Analysis/Holder/LipAlphaExtension/Criterion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Holder/LipAlphaExtension/Criterion.lean) | `Metric.isLipAlphaExtensionDomain_iff_exists_hasGehringMartioCurveBound`, `Metric.abs_sub_le_of_isLipAlphaExtensionDomain_of_norm_gradient_le` |
| §1–§2 Epigraph coordinates, sets & `TauCeti.normalEpigraph` bridge | [`Epigraph.lean`](Papers/arxiv_2507_14511/Epigraph.lean) | `Papers.arxiv_2507_14511.epigraphProj`, `Papers.arxiv_2507_14511.epigraphLast`, `Papers.arxiv_2507_14511.epigraphPoint`, `Papers.arxiv_2507_14511.verticalShift`, `Papers.arxiv_2507_14511.strictEpigraph`, `Papers.arxiv_2507_14511.closedEpigraph`, `Papers.arxiv_2507_14511.epigraphEquivNormalEpigraph` |
| §2 Epigraph topology, Lemma 2.3, Part III segment geometry & $N=3$ counterexample | [`EpigraphDistance.lean`](Papers/arxiv_2507_14511/EpigraphDistance.lean) | `Papers.arxiv_2507_14511.isOpen_strictEpigraph`, `Papers.arxiv_2507_14511.isConnected_strictEpigraph`, `Papers.arxiv_2507_14511.cos_arctan_mul_le_infDist_frontier_verticalShift`, `Papers.arxiv_2507_14511.norm_sub_le_infDist_frontier_on_segment_of_two_mul`, `Papers.arxiv_2507_14511.exists_segment_verticalShift_infDist_frontier_lt_norm_sub` |
| §2 Prop. 2.1, Lemma 2.2, Part I $\gamma$ root & counterexample, planar isometry | [`SchwarzEstimates.lean`](Papers/arxiv_2507_14511/SchwarzEstimates.lean) | `Papers.arxiv_2507_14511.schwarz_harmonic_ball`, `Papers.arxiv_2507_14511.harmonic_gradient_distance_bound`, `Papers.arxiv_2507_14511.partOneGamma`, `Papers.arxiv_2507_14511.two_div_partOneGamma_le`, `Papers.arxiv_2507_14511.partOne_two_div_gamma_gt_seven_mul`, `Papers.arxiv_2507_14511.exists_partOne_gamma_one_dim_counterexample`, `Papers.arxiv_2507_14511.complexEquivEuclideanTwo` |
| §2 Remark $\mathrm{Lip}_\alpha$-extension theorem & Prop. for $E_\Psi$ | [`ExtensionDomain.lean`](Papers/arxiv_2507_14511/ExtensionDomain.lean) | `Papers.arxiv_2507_14511.hasGehringMartioCurveBound_strictEpigraph`, `Papers.arxiv_2507_14511.isLipAlphaExtensionDomain_strictEpigraph`, `Papers.arxiv_2507_14511.epigraph_gradient_bound_to_global_holder`, `Papers.arxiv_2507_14511.strictEpigraph_gradient_bound_to_global_holder` |
| §2 Proof Parts I & II (vertical & full gradient bounds) | [`DerivativeBounds.lean`](Papers/arxiv_2507_14511/DerivativeBounds.lean) | `Papers.arxiv_2507_14511.partOneConst`, `Papers.arxiv_2507_14511.partOne_vertical_deriv_bound`, `Papers.arxiv_2507_14511.partTwoConst`, `Papers.arxiv_2507_14511.partTwo_gradient_bound`, `Papers.arxiv_2507_14511.derivative_bounds_of_harmonic_vertical_holder` |
| Abstract `(a) ↔ (b)`, §1 Thm. 1.1, §2 Part III, continuous extension & Remark 2.4 | [`MainTheorem.lean`](Papers/arxiv_2507_14511/MainTheorem.lean) | `Papers.arxiv_2507_14511.partThreeConst`, `Papers.arxiv_2507_14511.main_theorem`, `Papers.arxiv_2507_14511.main_theorem_via_extensionDomain`, `Papers.arxiv_2507_14511.harmonic_holder_iff_vertical_holder_linear` |
| Abstract vector-valued & analytic remarks + $2$-D harmonic witness | [`VectorAndAnalytic.lean`](Papers/arxiv_2507_14511/VectorAndAnalytic.lean) | `Papers.arxiv_2507_14511.main_theorem_normed`, `Papers.arxiv_2507_14511.main_theorem_normed_complete`, `Papers.arxiv_2507_14511.main_theorem_analytic`, `Papers.arxiv_2507_14511.main_theorem_analytic_complex`, `Papers.arxiv_2507_14511.holder_iff_vertical_holder_analytic`, `Papers.arxiv_2507_14511.exists_main_theorem_intended_domain_witness` |

## Verification

```bash
lake build --no-ansi -q \
  PaperLib.Analysis.Harmonic.SchwarzLemma \
  PaperLib.Analysis.Harmonic.GradientDistance \
  PaperLib.Analysis.Holder.LipAlphaExtension.Defs \
  PaperLib.Analysis.Holder.LipAlphaExtension.Criterion \
  'Papers.arxiv_2507_14511'
lake exe runLinter --no-build \
  PaperLib.Analysis.Harmonic.SchwarzLemma \
  PaperLib.Analysis.Harmonic.GradientDistance \
  PaperLib.Analysis.Holder.LipAlphaExtension.Defs \
  PaperLib.Analysis.Holder.LipAlphaExtension.Criterion \
  'Papers.arxiv_2507_14511'
lake exe module-system \
  PaperLib.Analysis.Harmonic.SchwarzLemma \
  PaperLib.Analysis.Harmonic.GradientDistance \
  PaperLib.Analysis.Holder.LipAlphaExtension.Defs \
  PaperLib.Analysis.Holder.LipAlphaExtension.Criterion \
  'Papers.arxiv_2507_14511'
lake exe axioms --module 'Papers.arxiv_2507_14511'
```
