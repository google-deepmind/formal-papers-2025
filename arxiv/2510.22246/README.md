# Topological Stability from a Measurable Viewpoint (`arXiv:2510.22246v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Topological stability from a measurable viewpoint*
- **Author(s)**: Keonhee Lee, Seunghee Lee, C. A. Morales
- **Copyright**: Copyright © 2025 Keonhee Lee, Seunghee Lee, C. A. Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.22246 (`arXiv:2510.22246v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

This directory contains a complete Lean 4 formalization of `arXiv:2510.22246v1` (*Topological stability from a measurable viewpoint*), exported via `Papers/arxiv_2510_22246.lean` inside `namespace Papers.arxiv_2510_22246`.

- **Direct proofs of external citations**: Cited external lemmas invoked in the paper — Koo–Lee–Morales's manifold pointwise stability-to-shadowability lemma, Shin's finitely supported $\mu$-shadowing criterion, Walters's finite-horizon expansivity separation lemma, and classical Walters topological stability, as well as the circle-homeomorphism rotation-limit and periodic-point perturbation lemmas — are proved directly from `Mathlib`, `TauCeti`, and `PaperLib` foundations under standard Lean axioms only.
- **Source statement notes**: Two minor statement discrepancies in §1.1 (Definition 2) and §2 (Lemma 8) concerning upper semicontinuity neighborhoods and the domain of set-valued semiconjugacy are documented with machine-checked counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Mathematical Overview

Given a compact metric space $X$, a continuous map $f \in C^0(X)$, and a Borel probability measure $\mu \in \mathcal{M}(X)$, the paper introduces **$\mu$-topological stability** (`IsMuTopologicallyStable`, locus $\mathcal{M}_{top}(f) = \mathrm{topologicallyStableMeasures}\ f$): for every $\varepsilon > 0$ there exists $\delta > 0$ such that every $g \in C^0(X)$ with $d_{C^0}(f, g) \le \delta$ admits a compact forward $g$-invariant subset $Y \subseteq X$ with $\mu(X \setminus Y) \le \varepsilon$ and a continuous map $h : Y \to X$ satisfying $d_{C^0}(h, i_Y) \le \varepsilon$ and $f \circ h = h \circ g$ on $Y$.

The main theorem establishes seven structural properties of $\mathcal{M}_{top}(f)$:
1. **Pointwise stability via Dirac measures** (Lemma 1): $T(f) = \{p \in X \mid m_p \in \mathcal{M}_{top}(f)\}$.
2. **Downward closure under absolute continuity** (Lemma 2): if $\nu \in \mathcal{M}_{top}(f)$ and $\mu \ll \nu$, then $\mu \in \mathcal{M}_{top}(f)$.
3. **Shadowing for finitely supported measures on closed manifolds** (Lemma 5): for any homeomorphism $f : M \to M$ of a closed topological manifold $M$ of dimension $d \ge 2$, $\mathcal{M}_{fs}(M) \cap \mathcal{M}_{top}(f) \subseteq \mathcal{M}_{sh}(f)$.
4. **Topological conjugacy invariance** (Lemma 6): for every homeomorphism $H : X \to Z$ of compact metric spaces, $\mathcal{M}_{top}(H \circ f \circ H^{-1}) = H_*(\mathcal{M}_{top}(f))$.
5. **Convexity under expansivity** (Lemma 7): if $f$ is positively expansive, $\mathcal{M}_{top}(f)$ is convex.
6. **Comparison with set-valued stability** (Lemma 8 & Example 2): $\mathcal{M}_{na}(X) \cap \mathcal{M}_{top}(f) \subseteq \mathcal{M}_{top*}(f)$ for nonatomic measures, whereas isolated fixed points yield $\mathcal{M}_{top}(f) \not\subseteq \mathcal{M}_{top*}(f)$.
7. **Sufficiency of expansivity and weak $\mu$-shadowing** (Lemma 9): if $f$ is positively expansive, $\mathcal{M}_{wsh}(f) \subseteq \mathcal{M}_{top}(f)$.

As applications to circle dynamics on $S^1 = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`), Examples 3 and 4 show that $\mathcal{M}_{top}(f) = \emptyset$ for every circle homeomorphism with irrational rotation number, every topologically transitive circle homeomorphism, and every rigid rotation $R_\alpha$.

## Section-to-Module Mapping

| Source section / item | Lean module | Key declarations (`Papers.arxiv_2510_22246`) |
| :--- | :--- | :--- |
| §1.1, Definition 1 & shadowing background | `Defs.lean` | `c0Dist`, `inclusionMap`, `IsTopologicallyStable`, `HasClosedShadowing`, `hasClosedShadowing_iff_hasShadowing` |
| §1.1, Definition 2 & $\mathcal{M}_{top*}, \mathcal{M}_{exp}, \mathcal{M}_{sh}, \mathcal{M}_{wsh}$ | `Defs.lean` | `setValuedDom`, `IsMuSetValuedStable`, `setValuedStableMeasures`, `IsMuExpansive`, `expansiveMeasures`, `HasMuShadowing`, `shadowingMeasures`, `HasWeakMuShadowing`, `weakShadowingMeasures`, `shadowingMeasures_subset_weakShadowingMeasures` |
| §1.1, Definition 3 (measurable factor) | `Defs.lean` | `IsMeasurableFactor` |
| §1.2, Definition 4 & Example 1 | `Defs.lean` | `IsMuTopologicallyStable`, `topologicallyStableMeasures`, `IsTopologicallyStable.isMuTopologicallyStable`, `topologicallyStableMeasures_eq_univ_of_isTopologicallyStable` |
| §1.3, Definition 5 & measure classes | `Defs.lean` | `IsTopologicallyStablePt`, `topologicallyStablePts`, `IsShadowablePt`, `shadowablePts`, `measureAtoms`, `IsAtomicProbMeasure`, `IsNonatomicProbMeasure`, `nonatomicMeasures`, `IsFinitelySupportedProbMeasure`, `finitelySupportedMeasures`, `IsACInvariant`, `probConvexComb`, `IsMeasureConvex` |
| §1.3, Main Theorem (Items 1–7) | `MainTheorem.lean` | `main_theorem_general`, `main_theorem_closed_manifold`, `exists_closed_manifold_joint_witness` |
| §1.3, Example 2 | `MeasureProperties.lean` | `diracProba_mem_topologicallyStableMeasures_diff_setValuedStableMeasures_of_isolated_fixedPt`, `exists_topologicallyStableMeasures_not_subset_setValuedStableMeasures` |
| §1.3, Example 3 | `WeakShadowingAndCircle.lean` | `topologicallyStableMeasures_eq_empty_of_irrational_circleRotationNumber`, `topologicallyStableMeasures_eq_empty_of_isTopologicallyTransitive_circle` |
| §1.3, Example 4 ($R_\alpha$ on $S^1$) | `WeakShadowingAndCircle.lean` | `circleRotationMap`, `circleRotationHomeomorph`, `topologicallyStableMeasures_circleRotationMap_eq_empty` |
| §2, Lemmas 1–4 (`depp`, `convidado`, `ross`, `avo`) | `MeasureProperties.lean` | `topologicallyStablePts_eq_diracProba`, `IsMuTopologicallyStable.of_absolutelyContinuous`, `isACInvariant_topologicallyStableMeasures`, `measureAtoms_eq_diracProba_absolutelyContinuous`, `measureAtoms_subset_topologicallyStablePts` |
| §2, Lemma 5 (`louis`) | `ManifoldShadowing.lean` | `support_eq_measureAtoms_of_isFinitelySupportedProbMeasure`, `hasMuShadowing_of_isFinitelySupportedProbMeasure_of_subset_shadowablePts`, `topologicallyStablePts_subset_shadowablePts`, `hasMuShadowing_of_isFinitelySupportedProbMeasure_of_isMuTopologicallyStable`, `finitelySupportedMeasures_inter_topologicallyStableMeasures_subset_shadowingMeasures` |
| §2, Lemmas 6–8 (`invariance`, `mama`, `pai`) | `MeasureProperties.lean` | `conjContinuousMap`, `mapHomeomorphProb`, `IsMuTopologicallyStable.map_homeomorph`, `topologicallyStableMeasures_conjContinuousMap`, `IsMuTopologicallyStable.probConvexComb`, `isMeasureConvex_topologicallyStableMeasures`, `IsMuTopologicallyStable.isMuSetValuedStable_of_isNonatomicProbMeasure`, `nonatomicMeasures_inter_topologicallyStableMeasures_subset` |
| §2, Lemma 9 (`wally`) | `WeakShadowingAndCircle.lean` | `exists_nat_forall_dist_iterate_le_imp_dist_lt`, `IsMuTopologicallyStable.of_isPositivelyExpansive_of_hasWeakMuShadowing`, `weakShadowingMeasures_subset_topologicallyStableMeasures` |

## Formalization Notes

### Source Statement Notes (`arXiv:2510.22246v1`)

This file records two minor statement discrepancies in the compiled preprint `arXiv:2510.22246v1` (`topological_stability_from_a_measurable_viewpoint_arxiv1.tex`), together with machine-checked counterexamples on genuine compact metric spaces and the repaired formulations proved in Lean.

---

### 1. §1.1, Lines 176–177: Upper Semicontinuity Neighborhood Base-Point Typo

- **Compiled source (`arXiv:2510.22246v1`, lines 176–177)**:
  > *"We say that $H$ is upper semicontinuous if for every $x \in \mathrm{Dom}(H)$ and every neighborhood $O$ of $x$ there exists $\eta > 0$ such that $H(y) \subset O$ for every $y \in X$ with $d(x, y) \le \eta$."*
- **Discrepancy**:
  Standard upper semicontinuity (upper hemicontinuity) of a correspondence $H : X \to 2^X$ quantifies over every open neighborhood $O$ of the image set $H(x)$ (as in Lee–Morales, *J. Differential Equations* **262** (2017), 3467–3487, §2), rather than every neighborhood $O$ of the base point $x$. In any $T_1$ metric space $X$, requiring $H(y) \subseteq O$ for every neighborhood $O$ of $x$ (evaluated at $y = x$ with $O = X \setminus \{z\}$ for $z \neq x$) forces $H(x) = \{x\}$ for all $x \in \mathrm{Dom}(H)$. Under $f(H(x)) = H(g(x))$, any perturbation $g$ satisfying $g(x) \neq f(x)$ everywhere (such as $g(z) = f(z) + \eta$ on $S^1 = \mathbb{R}/\mathbb{Z}$ for small $\eta > 0$) then forces $\mathrm{Dom}(H) = \emptyset$, contradicting $\mu(\mathrm{Dom}(H)) \ge 1 - \varepsilon$ for $\varepsilon = 1/2$ even for the expanding doubling map $E_2(z) = 2z$ with nonatomic Haar probability measure (violating Lemma 8 / Main Theorem Item (6)).
- **Lean counterexample**:
  - `Papers.arxiv_2510_22246.IsLiteralPointUSC.eq_singleton` (`MeasureProperties.lean`): proves `H x = {x}` for every `x ∈ setValuedDom H`.
  - `Papers.arxiv_2510_22246.not_isMuLiteralSetValuedStable_unitAddCircle_haar` and `Papers.arxiv_2510_22246.not_literal_prose_usc_circleMulMap_two` (`MeasureProperties.lean`): prove that no continuous map on `UnitAddCircle` (and in particular not `Dynamics.circleMulMap 2`) satisfies the literal base-point neighborhood version of Definition 2 with respect to the nonatomic Haar probability measure `unitAddCircleHaarProba`, whereas `isTopologicallyStable_circleMulMap_two` and `unitAddCircleHaarProba_mem_setValuedStableMeasures_circleMulMap_two` (`WeakShadowingAndCircle.lean`) establish that `Dynamics.circleMulMap 2` is topologically stable and Haar-set-valued stable under the repaired definition.
- **Repaired formulation**:
  `Papers.arxiv_2510_22246.IsMuSetValuedStable` (`Defs.lean`) uses Mathlib's standard `UpperHemicontinuous H` (quantifying over neighborhoods of $H(x)$).

---

### 2. §1.1 Definition 2 (Line 184) & §2 Lemma 8 (`\label{pai}`, Lines 798–812): Set-Valued Semiconjugacy on $\mathrm{Dom}(H)$ and Piecewise Branch Order

- **Compiled source (`arXiv:2510.22246v1`, lines 184 and 798–812)**:
  Definition 2 writes $f \circ H = H \circ g$ without restricting to $\mathrm{Dom}(H)$, and the proof of Lemma 8 defines
  $$H(x) = \begin{cases} \emptyset, & \text{if } x \in Y, \\ \{h(x)\}, & \text{if } x \notin Y, \end{cases}$$
  followed immediately by *"Then, $\mathrm{Dom}(H) = Y$"* (line 805) and *"From $f \circ h = h \circ g$ we get $f \circ H = H \circ g$"* (line 812), where $Y \subseteq X$ is merely compact and forward $g$-invariant ($g(Y) \subseteq Y$).
- **Discrepancy**:
  1. In lines 800–801, the conditions $x \in Y$ and $x \notin Y$ are transposed (`h : Y → X` is only defined on $Y$, and line 805 explicitly states $\mathrm{Dom}(H) = Y$).
  2. Even after restoring $H(x) = \{h(x)\}$ for $x \in Y$ and $H(x) = \emptyset$ for $x \notin Y$ (`setValuedOfClosed Y h`), a compact forward $g$-invariant subset $Y$ need not be backward $g$-invariant ($g^{-1}(Y) \subseteq Y$). Whenever $x \notin Y$ satisfies $g(x) \in Y$, one has $f(H(x)) = f(\emptyset) = \emptyset$ whereas $H(g(x)) = \{h(g(x))\} \neq \emptyset$, so $f(H(x)) = H(g(x))$ holds on $\mathrm{Dom}(H) = Y$ (and $f(H(x)) \subseteq H(g(x))$ holds on all of $X$), rather than as an unrestricted equality on $X \setminus \mathrm{Dom}(H)$ (matching Lee–Morales 2017, Definition 2.2, where $f(H(x)) = H(g(x))$ is required on $\mathrm{Dom}(H)$ or as $f(H(x)) \subseteq H(g(x))$).
- **Lean counterexample**:
  - `Papers.arxiv_2510_22246.not_forall_image_setValuedOfClosed_eq_of_not_preimage_subset` and `Papers.arxiv_2510_22246.not_forall_image_setValuedOfClosed_circleMulMap_two` (`MeasureProperties.lean`): prove on `UnitAddCircle` with $f = g = E_2$, forward $g$-invariant compact $Y = \{0\}$, and $x = 1/2 \notin Y$ ($g(1/2) = 0 \in Y$) that `setValuedOfClosed Y h` fails unrestricted `∀ z, f '' H z = H (g z)`.
- **Repaired formulation**:
  `Papers.arxiv_2510_22246.IsMuSetValuedStable` (`Defs.lean`) requires `∀ x ∈ setValuedDom H, (⇑f) '' H x = H (g x)` (which automatically implies `(⇑f) '' H x ⊆ H (g x)` for all `x : X`), and `IsMuTopologicallyStable.isMuSetValuedStable_of_isNonatomicProbMeasure` (`MeasureProperties.lean`) proves Lemma 8 / Main Theorem Item (6) using `setValuedOfClosed Y h`.
