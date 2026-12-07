# Expansiveness for Flows on Noncompact Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two statement discrepancies appear in the compiled text of `expansiveness_flows_noncompact_spaces_arXiv1.tex` (`arXiv:2510.13224v1`). Both are documented with compiling Lean counterexamples and amended statements in `Papers/arxiv_2510_13224/Examples.lean`.

### 1. Bowen–Walters expansivity of the radial flow on the punctured plane (Examples 1.1 and 1.4)

- **Source location**: `expansiveness_flows_noncompact_spaces_arXiv1.tex`, Section 1, Example 1.1 (lines 129–134) and Example 1.4 (lines 199–203).
- **Note**: Example 1.1 considers the flow $\phi_t(w) = e^t w$ on $X = \{(x, y, z) \in \mathbb{R}^3 \mid z = 0,\, (x, y) \neq (0, 0)\}$ and states *"It follows that $\phi$ is expansive"*, and Example 1.4 repeats *"since it is conjugate to the expansive (hence topological expansive) flow $\phi$"*. In fact, $\phi$ is **not** Bowen–Walters expansive: for any constant $\delta > 0$, choosing $w = (\delta / (2(e^2 + 2)), 0, 0) \in X$, $w' = \phi_2(w) \notin \phi_{[-1, 1]}(w)$, and the continuous time reparametrization $\alpha(t) = t - 2\max(0, \min(1, t))$ fixing $0$ yields $\|\phi_t(w) - \phi_{\alpha(t)}(w')\| < \delta$ for all $t \in \mathbb{R}$ because both trajectories stay within distance $\delta / 2$ of the origin for $t \le 1$ and coincide for $t \ge 1$.
- **Lean counterexample & amended statements**:
  - Counterexample: `Papers.arxiv_2510_13224.not_isExpansiveFlow_radialPlaneFlow` (`Papers/arxiv_2510_13224/Examples.lean`).
  - Amended statements: $\phi$ is topological expansive (`Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_radialPlaneFlow`, witnessed by the variable gauge $\delta(w) = \min(\tfrac{1}{2}, 1 - e^{-\varepsilon})\,\|w\| / (1 + \|w\|)$ vanishing at the origin), and therefore its stereographic conjugate $\varphi$ on $S^2 \setminus \{(0, 0, \pm 1)\}$ is also topological expansive by Theorem 1 (`Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_puncturedSphereFlow`), while neither flow is Bowen–Walters expansive (`not_isExpansiveFlow_puncturedSphereFlow`).

### 2. Non-expansivity of translation flows on 1-dimensional Banach spaces (Example 1.5)

- **Source location**: `expansiveness_flows_noncompact_spaces_arXiv1.tex`, Section 1, Example 1.5 (lines 207–211 and line 250).
- **Note**: Example 1.5 states that for any Banach space $X$ and any $v \in X \setminus \{0\}$, the translation flow $\phi_t(x) = x + tv$ *"is topological expansive but not expansive"*, arguing at line 250 that *"$\phi$ is not expansive since it is a flow by isometries of a Banach space"*. When $\dim X = 1$ (for instance $X = \mathbb{R}$ with $v = 1$), $\phi_t(x) = x + t$ **is** Bowen–Walters expansive: for any $\varepsilon > 0$, taking $\delta = \varepsilon$ and evaluating $|(x + t) - (y + \alpha(t))| < \varepsilon$ at $t = 0$ (where $\alpha(0) = 0$) immediately gives $|x - y| < \varepsilon$, hence $y = \phi_{y - x}(x)$ with $|y - x| \le \varepsilon$. Non-expansivity requires $\dim X \ge 2$ (i.e., that $v$ does not span $X$).
- **Lean counterexample & amended statements**:
  - Counterexample: `Papers.arxiv_2510_13224.isExpansiveFlow_translationFlow_real_one` (`Papers/arxiv_2510_13224/Examples.lean`).
  - Amended statements: `Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_translationFlow` proves topological expansivity for every nonzero $v$ in any normed $\mathbb{R}$-space $X$, and `Papers.arxiv_2510_13224.not_isExpansiveFlow_translationFlow_of_not_span` proves $\neg\,\mathrm{IsExpansiveFlow}(\phi)$ whenever there exists $w \in X$ outside the linear span of $v$ (in particular whenever $\dim X \ge 2$).

## Source & Attribution

- **Title**: *Expansiveness for flows on noncompact spaces*
- **Author(s)**: Y. Yang, C. A. Morales
- **Copyright**: Copyright © 2025 Y. Yang, C. A. Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13224 (`arXiv:2510.13224v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Y. Yang and C. A. Morales, *Expansiveness for flows on noncompact spaces* (`arXiv:2510.13224v1`, compiled source `expansiveness_flows_noncompact_spaces_arXiv1.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

The preprint introduces **topological expansivity** for continuous-time flows $\phi : \mathbb{R} \times X \to X$ on general (not necessarily compact) metric spaces by replacing the constant expansivity threshold $\delta > 0$ in the Bowen–Walters definition with a strictly positive continuous gauge $\delta \in C^+(X)$, together with the noncompact entropy-like invariant $e^*(\phi)$. All formalizable definitions, examples, preliminary lemmas (including Dowker's insertion lemma on metric spaces and its variable-gauge consequences), and Theorems 1–4 are formalized directly on Mathlib's `Flow ℝ X`, `MetricSpace`, `Homeomorph`, and `Dynamics.coverEntropy` types, with Theorem 3(2) also linked directly to the Adler–Konheim–McAndrew open-cover topological entropy `Dynamics.akmEntropy`.

Example 1.2 (the geometric Lorenz attractor) appears in the preprint as a motivating remark citing Guckenheimer (1976), Wen–Wen (2019), and Bowen–Walters (1972) rather than an autonomous mathematical construction; its structural conclusion—that a compact rescaling-expansive flow with a non-isolated singularity fails to be topological expansive or expansive—is captured both generally by Theorem 2 (`isTopologicalExpansiveFlow_iff_rescaling_and_isolated`) and concretely by `logisticFlow` on `[0, 1]` in `Witnesses.lean`. Two statement discrepancies in Section 1 examples are documented with Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

| Module | Source correspondence (`expansiveness_flows_noncompact_spaces_arXiv1.tex`) | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2510_13224.lean`](Papers/arxiv_2510_13224/) | Whole paper (`arXiv:2510.13224v1`) | Top-level umbrella module re-exporting all submodules. |
| [`Defs.lean`](Papers/arxiv_2510_13224/Defs.lean) | Section 1 (lines 121–358, Definition 1.2) | Positive continuous gauges `PosContMap` ($C^+(X)$), strong domination `StronglyLt` ($\gamma \ll \rho$), singularities `singSet` ($\mathrm{Sing}(\phi)$), rescaling gauges `RescalingModulus` ($C_\phi(X)$), orbit segments `orbitSegment`, conjugacy `IsConjugateFlows`, Bowen–Walters / rescaling / topological expansivity, uniform discreteness, dynamical isolation at infinity, periodic orbit counts $v(t), v_\rho(t)$, growth rate, variable-scale separated/spanning cardinalities $S(t,\delta,K), R(t,\delta,K)$, minimal scale $\beta(t,\delta,K)$, and entropies $e^*(\phi), e(\phi)$. |
| [`DowkerAndLemmas.lean`](Papers/arxiv_2510_13224/DowkerAndLemmas.lean) | Section 2 (lines 390–898: Lemmas 5–14) | Proof of Dowker's insertion theorem (`dowker_insertion`) on metric spaces, closed-set gauge separation (`exists_posCont_disjoint_closed`), existence of $\gamma \ll \rho$ (`exists_posCont_stronglyLt`), isolation of singularities, restriction to regular points, clopen invariant union decomposition, short-time orbit displacement control (`exists_posCont_sup_dist_lt` and explicit `sSup` form `exists_posCont_sSup_dist_lt`), discrete bi-infinite shadowing, and variable-scale separating/spanning cardinality ratios. |
| [`MainTheorems.lean`](Papers/arxiv_2510_13224/MainTheorems.lean) | Sections 1 & 3 (Theorems 1, 2, and 4) | Positive continuous uniform modulus of continuity (`exists_posCont_uniform_modulus_of_continuous`), Theorem 1 (`theorem_thA`: conjugacy invariance and compact reduction to Bowen–Walters expansivity), Theorem 2 (`isTopologicalExpansiveFlow_iff_rescaling_and_isolated`: equivalence with rescaling expansivity plus isolated singularities), and Theorem 4 (`periodicOrbitGrowthRate_le_starEntropy`: periodic orbit growth rate bound $\limsup_{t\to\infty}\frac{1}{t}\log v(t) \le e^*(\phi)$). |
| [`StarEntropyProperties.lean`](Papers/arxiv_2510_13224/StarEntropyProperties.lean) | Sections 1 & 3 (Theorem 3, lines 302 & 370) | Time-rescaled flows `timeRescaleFlow`, Theorem 3 (`theorem_sa`: conjugacy invariance, compact equality $e^*(\phi) = e(\phi)$ and Adler–Konheim–McAndrew open-cover equality `starEntropy_eq_akmEntropy_of_compactSpace`, time-scaling homogeneity $e^*(\phi_{a\cdot}) = a e^*(\phi)$, and Bowen–Dinaburg spanning-set characterization), and the compact Bowen–Walters corollary (`periodicOrbitGrowthRate_le_flowTopEntropy_of_compactSpace`). |
| [`Examples.lean`](Papers/arxiv_2510_13224/Examples.lean) | Section 1 (Examples 1.1 and 1.3–1.6) | Trivial flows on discrete vs. uniformly discrete spaces (`trivialFlow`, `recipNatSubspace`), translation flows on normed spaces (`translationFlow`), linear-exponential planar flow (`linExpPlaneFlow`, `planeShearHomeo`), and radial/stereographic flows on the punctured plane and twice-punctured sphere (`radialPlaneFlow`, `stereoHomeo`, `puncturedSphereFlow`). |
| [`Witnesses.lean`](Papers/arxiv_2510_13224/Witnesses.lean) | Section 1 (Example 1.6, lines 148–156, 287, 357) | ODE derivative verification for Example 1.6 (`hasDerivAt_linExpPlaneFlow`), compact rescaling-expansive non-topological-expansive logistic flow on `[0, 1]` (`logisticFlow`), dynamical isolation at infinity witnesses (`not_isDynamicallyIsolatedAtInfinity_translationFlow_prod`, `isDynamicallyIsolatedAtInfinity_translationFlow_real_one`, `isDynamicallyIsolatedAtInfinity_radialPlaneFlow`), and compact connected periodic-orbit witness (`circleRotationFlow` on `AddCircle 1`). |
