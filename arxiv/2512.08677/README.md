# L-Shadowing for the Induced Hyperspace Homeomorphism (`arXiv:2512.08677v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *L-shadowing for the induced hyperspace homeomorphism*
- **Author(s)**: Mayara Antunes, Bernardo Carvalho, Welington Cordeiro
- **Copyright**: Copyright © 2025 Mayara Antunes, Bernardo Carvalho, Welington Cordeiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08677 (`arXiv:2512.08677v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the results of Antunes, Carvalho, and Cordeiro (*L-shadowing for the induced hyperspace homeomorphism*, `arXiv:2512.08677v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), stated on canonical `Mathlib` and `PaperLib` carriers:

- The hyperspace $2^X$ of nonempty compact subsets of a compact metric space $X$ is represented by `TopologicalSpace.NonemptyCompacts X` equipped with the Hausdorff distance `Metric.hausdorffDist` (`Mathlib.Topology.MetricSpace.Closeds`).
- The induced hyperspace homeomorphism $2^f \colon 2^X \to 2^X$ is represented by `Homeomorph.nonemptyCompactsMap f` (`PaperLib.Dynamics.Topological.GluingOrbit`).
- Two-sided shadowing, expansiveness, stable/unstable sets, local stable/unstable plaques, canonical coordinates, and non-wandering sets use `Dynamics.HasTwoSidedShadowing`, `Dynamics.IsTwoSidedExpansive`, `Dynamics.stableSet`, `Dynamics.unstableSet`, `Dynamics.localStableSet`, `Dynamics.localUnstableSet`, `Dynamics.HasCanonicalCoordinates`, and `Dynamics.nonwanderingSet`.

Both external characterizations cited in Sections 1–2 (the characterization of L-shadowing via shadowing and the asymptotic local-product-structure, and the preservation of two-sided shadowing under passing to $2^f$) are proved directly from `Mathlib` and `PaperLib` under standard Lean axioms. Two statements in Section 3 require minor domain refinements; counterexamples and sharp repaired statements are recorded in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Paper Section / Result (`PetropolisII__1_.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2512_08677`) |
| :--- | :--- | :--- |
| §1–2, Definitions 2.1–2.3, Notation $\Gamma_{\varepsilon,\underline{k}}$ | [Defs.lean](Papers/arxiv_2512_08677/Defs.lean) | `IsTwoSidedLimitPseudoOrbit`, `TwoSidedLimitShadows`, `HasLShadowing`, `asympLocalStableSet`, `asympLocalUnstableSet`, `HasAsympLocalProductStructure`, `uniformAsympLPSJet` |
| §1–2, Theorem 1.1 & Hyperspace Shadowing | [LShadowingCharacterization.lean](Papers/arxiv_2512_08677/LShadowingCharacterization.lean) | `hasLShadowing_iff_hasTwoSidedShadowing_and_hasAsympLocalProductStructure`, `hasTwoSidedShadowing_nonemptyCompactsMap_iff` |
| §1–2, Theorem B, Remark 2.4, Theorem A | [HyperspaceLShadowing.lean](Papers/arxiv_2512_08677/HyperspaceLShadowing.lean) | `hasLShadowing_uniformAsympLPS`, `hasLShadowing_exists_uniformAsympLPSJet_nonempty`, `hasLShadowing_iff_nonemptyCompactsMap` |
| §3, Topologically hyperbolic & structurally stable / expansive non-wandering examples (Definition 3.5, Propositions 3.3, 3.6, 3.7, 3.9) | [HyperbolicExamples.lean](Papers/arxiv_2512_08677/HyperbolicExamples.lean) | `isTwoSidedExpansive_hasUniformLocalContraction`, `isTwoSidedExpansiveWith_hasUniformLocalProductStructure_of_le`, `exists_isTwoSidedExpansive_hasCanonicalCoordinates_not_hasUniformLocalProductStructure`, `hasTwoSidedShadowing_expansiveNonwandering_uniformContraction`, `HasUniformLocalContraction.isAsymptoticallyExpansive` |
| §3, Continuum-wise hyperbolic homeomorphisms (Lemma 3.12) | [HyperbolicExamples.lean](Papers/arxiv_2512_08677/HyperbolicExamples.lean) | `isCwExpansiveWith_uniform_continuum_contraction`, `isCwHyperbolic_localContinua_subset_uniformAsympLPSJet` |
| §3, Shift map on the Hilbert cube (Propositions 3.15, 3.16, 3.17) | [HilbertCubeShift.lean](Papers/arxiv_2512_08677/HilbertCubeShift.lean) | `HilbertCube`, `hilbertCubeShift`, `not_hasUniformAsympLocalProductStructure_hilbertCubeShift`, `diam_hilbertCubeStableCube_mem_Icc`, `diam_hilbertCubeUnstableCube_mem_Icc`, `hilbertCubeShift_uniform_cube_contraction`, `not_hilbertCubeShift_cube_lps`, `hilbertCubeShift_cube_lps_of_sup_dist_le_and_subset_jet`, `hilbertCubeShift_splice_lps` |
| §3, L-shadowing without periodic points (Proposition 3.18) | [PeriodicPointFreeSystem.lean](Papers/arxiv_2512_08677/PeriodicPointFreeSystem.lean) | `TwoLoopShift`, `twoLoopShiftHomeo`, `PeriodicFreeProductSpace`, `periodicFreeProductHomeo`, `periodicFreeProductHomeo_no_periodicPts`, `not_isAsymptoticallyExpansive_periodicFreeProductHomeo`, `not_uniformAsympContraction_periodicFreeProductHomeo` |

## Formalization Notes

This section records discrepancies identified when formalizing the compiled LaTeX source (`PetropolisII__1_.tex`, `arXiv:2512.08677v1`) in Lean 4, together with compiling counterexamples and repaired statements.

---

### 1. Small-scale hypothesis for the uniform local-product-structure of expansive systems

- **Source location**: `PetropolisII__1_.tex` (`arXiv:2512.08677v1`), Section 3, *Topologically hyperbolic homeomorphisms*, Definition 3.5 (lines 602–604) and Proposition 3.6 (lines 608–616).
- **Discrepancy**: Definition 3.5 quantifies over all $\varepsilon > 0$, requiring $\delta > 0$ and $\underline{k} = (k_r)_{r > 0} \subset \mathbb{N}$ such that $d(x, y) < \delta$ implies $W^s_\varepsilon(x) \cap W^u_\varepsilon(y) \subset \Gamma_{\varepsilon, \underline{k}}(x, y)$. Proposition 3.6 (lines 608–610) states without restricting $\varepsilon$ that every expansive homeomorphism on a compact metric space with the local-product-structure has a uniform local-product-structure. However, uniform contraction on $W^s_\varepsilon(x)$ and $W^u_\varepsilon(y)$ (Mañé's lemma, cited in the proof) only applies when $\varepsilon$ is bounded by an expansivity constant $c$ of $f$ (such as $2\varepsilon \le c$). For $\varepsilon$ larger than the diameter of the space, $W^s_\varepsilon(x) \cap W^u_\varepsilon(y) = X$ can contain distinct points whose orbits remain separated at distance $\ge c$.
- **Lean counterexample**: `Papers.arxiv_2512_08677.exists_isTwoSidedExpansive_hasCanonicalCoordinates_not_hasUniformLocalProductStructure` in [HyperbolicExamples.lean](Papers/arxiv_2512_08677/HyperbolicExamples.lean) constructs $X = \mathbb{Z}/2\mathbb{Z}$ with the discrete $0$–$1$ metric and $f(x) = x + 1$, which is two-sided expansive (with constant $c = 1/2$) and satisfies the local-product-structure, yet fails the uniform local-product-structure at $\varepsilon = 2$ and $r = 1/2$ since $1 \in W^s_2(0) \cap W^u_2(0)$ while $d(f^{k_{1/2}}(0), f^{k_{1/2}}(1)) = 1 > 1/2$.
- **Repaired statement**: `Papers.arxiv_2512_08677.isTwoSidedExpansiveWith_hasUniformLocalProductStructure_of_le` in [HyperbolicExamples.lean](Papers/arxiv_2512_08677/HyperbolicExamples.lean) proves the uniform local-product-structure property for every $0 < \varepsilon$ satisfying $2\varepsilon \le c$, where $c$ is an expansivity constant of $f$.

---

### 2. Coordinatewise separation condition for $D^s_\varepsilon(x) \cap D^u_\varepsilon(y) \neq \emptyset$ on the Hilbert cube

- **Source location**: `PetropolisII__1_.tex` (`arXiv:2512.08677v1`), Section 3, *Shift map on the Hilbert cube*, Proposition 3.17 (lines 852–871).
- **Discrepancy**: For $\varepsilon \in (0, 1/4)$ and $x = (x_i)_{i \in \mathbb{Z}} \in [0, 1]^{\mathbb{Z}}$, the local stable and unstable continua on line 811 are defined by
  $$D^s_\varepsilon(x) = \prod_{i < 0} \bigl([x_i - \varepsilon, x_i + \varepsilon] \cap [0, 1]\bigr) \times \prod_{i \ge 0} \{x_i\}, \qquad D^u_\varepsilon(x) = \prod_{i < 0} \{x_i\} \times \prod_{i \ge 0} \bigl([x_i - \varepsilon, x_i + \varepsilon] \cap [0, 1]\bigr).$$
  Proposition 3.17 (lines 852–854) asserts that for every $\varepsilon > 0$ there exists $\delta \in (0, \varepsilon)$ such that $d(x, y) < \delta$ implies $D^s_\varepsilon(x) \cap D^u_\varepsilon(y) \neq \emptyset$ and $D^s_\varepsilon(x) \cap D^u_\varepsilon(y) \subset \Gamma_{\varepsilon, \underline{k}}(x, y)$, with the proof claiming that the spliced sequence $z_{(x, y)}$ ($z_i = x_i$ for $i \ge 0$ and $z_i = y_i$ for $i < 0$) lies in $D^s_\varepsilon(x) \cap D^u_\varepsilon(y)$ whenever $d(x, y) < \delta$. Because $d(x, y) = \sum_{i \in \mathbb{Z}} |x_i - y_i| / 2^{|i|}$ weights coordinate $i$ by $2^{-|i|}$, the condition $d(x, y) < \delta$ does not force $|x_i - y_i| \le \varepsilon$ for large $|i|$, so $D^s_\varepsilon(x) \cap D^u_\varepsilon(y)$ can be empty.
- **Lean counterexample**: `Papers.arxiv_2512_08677.not_hilbertCubeShift_cube_lps` in [HilbertCubeShift.lean](Papers/arxiv_2512_08677/HilbertCubeShift.lean) takes $\varepsilon = 1/8 \in (0, 1/4)$, chooses $N \in \mathbb{N}$ with $2^{-N} < \delta$, and sets $x = (0)_{i \in \mathbb{Z}}$ and $y = (\mathbf{1}_{i = N})_{i \in \mathbb{Z}}$; then $d(x, y) = 2^{-N} < \delta$, whereas every $z \in D^s_{1/8}(x)$ has $z_N = 0$ and every $z \in D^u_{1/8}(y)$ has $z_N \in [7/8, 1]$, so $D^s_{1/8}(x) \cap D^u_{1/8}(y) = \emptyset$.
- **Repaired statements**: In [HilbertCubeShift.lean](Papers/arxiv_2512_08677/HilbertCubeShift.lean):
  1. `hilbertCubeStableCube_inter_hilbertCubeUnstableCube_nonempty_iff` proves that $D^s_\varepsilon(x) \cap D^u_\varepsilon(y) \neq \emptyset$ holds if and only if $|x_i - y_i| \le \varepsilon$ for all $i \in \mathbb{Z}$.
  2. `hilbertCubeShift_cube_lps_of_sup_dist_le_and_subset_jet` proves that $D^s_\varepsilon(x) \cap D^u_\varepsilon(y) \subseteq \Gamma_{2\varepsilon, \underline{k}}(x, y)$ unconditionally and is nonempty whenever $\sup_{i \in \mathbb{Z}} |x_i - y_i| \le \varepsilon$.
  3. `hilbertCubeShift_splice_lps` proves that for every $\varepsilon > 0$, taking $\delta = \varepsilon / 4 \in (0, \varepsilon)$, the spliced sequence $z_{(x, y)}$ lies directly in $\Gamma_{\varepsilon, \underline{k}}(x, y)$ whenever $d(x, y) < \delta$.
