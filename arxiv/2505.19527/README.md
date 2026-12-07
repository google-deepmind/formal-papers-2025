# Rolling Ball Optimizer: Learning by Ironing Out Loss Landscape Wrinkles

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, optimization dynamics, geometric smoothing
("ironing") theorems, strong-ironing conjecture predicate, and unreachability results of
`arXiv:2505.19527v3`.

## Formalization Notes

The notes below record compiled mathematical discrepancies observed while formalizing
`arXiv:2505.19527v3` (*Rolling Ball Optimizer: Learning by ironing out loss landscape wrinkles* by
Mohammed Djameleddine Belgoumri, Mohamed Reda Bouadjenek, Hakim Hacid, Imran Razzak, and Sunil
Aryal), together with their compiling Lean 4 counterexamples and amended theorems under standard
Lean axioms.

### 1. Proposition 2 (`prop:linear-ironing`) — Constant Offset Shift and Typographical Notes

- **Compiled source location (`arXiv:2505.19527v3`)**: `analysis.tex`, lines 152–171
  (`prop:linear-ironing`), and `proofs.tex`, lines 49–68 and 104–128.
- **Statement in source**: For an affine function $f(\theta) = \langle a, \theta \rangle + b$ (with
  $a, b \in \mathbb{R}^d$ in the text), a bounded continuous function
  $\phi : \mathbb{R}^d \to \mathbb{R}$, graphs $\Gamma = \mathrm{graph}(f)$ and
  $\Gamma' = \mathrm{graph}(f + \phi)$, and any compact $K \subset \Gamma$, Proposition 2 states
  $$d_H\bigl(S(\Gamma, \rho) \cap K^\perp,\, S(\Gamma', \rho) \cap K^\perp\bigr) \to 0 \quad (\rho \to +\infty),$$
  where $K^\perp = K + \nu \mathbb{R}$ and $\nu = (a, -1)$, and concludes that for every
  $\epsilon > 0$ and $\rho > \rho_0$,
  $S(\Gamma, \rho) \cap K^\perp \subset B(S(\Gamma, \rho) \cap K^\perp, \epsilon)$.
- **Mathematical note**: In the appendix proof (`proofs.tex`, lines 110–116), after applying a
  rigid transformation $T$ sending $\Gamma$ to $\mathbb{R}^d \times \{0\}$, the proof writes
  $S(T(\Gamma), \rho) \cap (K \times \mathbb{R}) = K \times \{\rho + M\}$, where
  $M = \sup_{\theta \in \mathbb{R}^d} \phi(\theta) / \sqrt{1 + \|a\|^2}$. Because
  $T(\Gamma) = \mathbb{R}^d \times \{0\}$, one has
  $S(T(\Gamma), \rho) \cap (K \times \mathbb{R}) = K \times \{\rho\}$, which differs from
  $K \times \{\rho + M\}$ by the normal offset $M = \sup \phi / \sqrt{1 + \|a\|^2}$. Consequently,
  for nonempty compact $K \subset \Gamma$, the un-shifted Hausdorff distance converges to
  $|\sup \phi| / \sqrt{1 + \|a\|^2}$ rather than $0$ whenever $\sup \phi \ne 0$. In addition,
  $b \in \mathbb{R}$ is a scalar intercept in $\langle a, \theta \rangle + b$, and the final
  inclusion omits the prime on $\Gamma'$ in $B(S(\Gamma', \rho) \cap K^\perp, \epsilon)$.
- **Compiling counterexamples**: In `Papers/arxiv_2505_19527/LinearIroning.lean`,
  `Papers.arxiv_2505_19527.linear_ironing_counterexample` instantiates $d = 1$, $f = 0$
  ($a = 0, b = 0$), constant $\phi = 1$ (continuous and bounded), and
  $K = \{(0, 0)\} \subset \Gamma$, proving that for every $\rho > 0$,
  $$d_H\bigl(S(\Gamma, \rho) \cap K^\perp,\, S(\Gamma', \rho) \cap K^\perp\bigr) = 1;$$
  and `Papers.arxiv_2505_19527.linear_ironing_oscillatory_witness_twoD` instantiates $d = 2$,
  non-zero slope $a = (1, 2)$, $b = -1$, oscillatory $\phi(\theta) = \sin(\theta_0)\cos(\theta_1)$
  ($\sup \phi = 1$), and a compact closed-ball slice $K \subset \Gamma$, proving that the
  un-shifted Hausdorff distance converges to $1 / \sqrt{6} > 0$.
- **Amended statements**: In `Papers/arxiv_2505_19527/LinearIroning.lean`:
  - `linear_ironing_repaired` proves that
    $d_H\bigl(S(\mathrm{graph}(f + \sup \phi), \rho) \cap K^\perp,\, S(\Gamma', \rho) \cap K^\perp\bigr) \to 0$
    as $\rho \to +\infty$;
  - `linear_ironing_of_sSup_eq_zero` recovers the un-shifted limit $0$ under $\sup \phi = 0$;
  - `linear_ironing_subset_thickening_repaired` proves the repaired $\epsilon$-thickening inclusion
    $S(\mathrm{graph}(f + \sup \phi), \rho) \cap K^\perp \subseteq B(S(\Gamma', \rho) \cap K^\perp, \epsilon)$
    for all $\rho > \rho_0$;
  - `linear_ironing_hausdorff_limit` proves the exact un-shifted limit
    $|\sup \phi| / \sqrt{1 + \|a\|^2}$ for every nonempty compact $K \subseteq \Gamma$.

### 2. Appendix Proof of Lemma 5 (`lemma:open-unreachables`) — Epigraph Restriction on Spheres

- **Compiled source location (`arXiv:2505.19527v3`)**: `proofs.tex`, lines 219–220 (proof of
  Lemma 5 `lemma:open-unreachables` stated at `analysis.tex`, lines 245–250, and restated
  unlabelled as Lemma 6 at `proofs.tex`, lines 211–216, using Definition 1 at `analysis.tex`,
  lines 224–229).
- **Proof step in source**: Definition 1 (`def:unreachable`) defines $p \in \Gamma$ to be
  $\rho$-unreachable if for all centers $c \in \mathrm{epi}(f)$ with $\|c - p\| = \rho$, there
  exists $q \in \Gamma$ with $\|c - q\| < \rho$. The appendix proof begins by asserting that $p$ is
  $\rho$-unreachable if and only if the full sphere $S(p, \rho)$ is contained in $B(\Gamma, \rho)$.
- **Mathematical note**: While Lemma 5 itself holds as stated, the intermediate characterization
  $S(p, \rho) \subset B(\Gamma, \rho)$ omits the restriction $c \in \mathrm{epi}(f)$: at a global
  minimum $p = (\theta_0, f(\theta_0))$, the lower center
  $c = (\theta_0, f(\theta_0) - \rho) \in S(p, \rho) \setminus \mathrm{epi}(f)$ satisfies
  $\|c - q\| \ge \rho$ for every $q \in \Gamma$. Replacing $\mathbb{R}^{d+1} \setminus B(\Gamma, \rho)$
  by the closed set $E = \mathrm{epi}(f) \setminus B(\Gamma, \rho)$ yields the exact equivalence
  $S(p, \rho) \cap E = \emptyset$ and preserves the compactness-separation proof of Lemma 5.
- **Compiling counterexample**: `Papers.arxiv_2505_19527.not_sphere_subset_thickening_parabola`
  in `Papers/arxiv_2505_19527/Unreachable.lean` proves that for $d = 1$, $f(\theta) = \|\theta\|^2$,
  $\rho = 1$, and $p = (0, 0) \in \Gamma$, the point $p$ is $1$-unreachable under Definition 1, yet
  $(0, -1) \in S(0, 1)$ lies outside $B(\Gamma, 1)$.
- **Amended characterization and theorem**: `isUnreachable_iff_disjoint_sphere_epigraph_diff_thickening`
  establishes the exact equivalence with
  $\mathrm{Disjoint}\bigl(S(p, \rho),\, \mathrm{epi}(f) \setminus B(\Gamma, \rho)\bigr)$, from
  which `isOpen_unreachable`, `isOpen_unreachable_graph`, and `open_unreachables` prove Lemma 5 in
  full generality.

### 3. Appendix Proof of Lemma 1 (`lemma:weak-ironing`) — Quantifier Order

- **Compiled source location (`arXiv:2505.19527v3`)**: `proofs.tex` (proof of Lemma 1
  `lemma:weak-ironing`).
- **Mathematical note**: The appendix proof fixes $\theta \in \mathbb{R}^d$ before choosing
  $\theta'$, and later introduces a compact set $K \subset \mathbb{R}^d$ using the same
  $\theta'$. Because $\theta'$ can be chosen once for $\epsilon / 2$ independently of $\theta$
  before bounding $\|\theta' - \theta\|$ over $K$, the locally uniform convergence statement
  (`weak_ironing` and `weak_ironing_uniformOn_compact` in
  `Papers/arxiv_2505_19527/SurfaceIroning.lean`) holds as stated, and in fact requires only
  boundedness above rather than continuity of $\phi$.

## Source & Attribution

- **Title**: *Rolling Ball Optimizer: Learning by ironing out loss landscape wrinkles*
- **Author(s)**: Mohammed Djameleddine Belgoumri, Mohamed Reda Bouadjenek, Hakim Hacid, Imran Razzak, Sunil Aryal
- **Copyright**: Copyright © 2025 Mohammed Djameleddine Belgoumri, Mohamed Reda Bouadjenek, Hakim Hacid, Imran Razzak, Sunil Aryal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19527 (`arXiv:2505.19527v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Formalized version**: `arXiv:2505.19527v3` (latest version).
- **Axioms**: Every theorem and lemma in `Papers/arxiv_2505_19527/` is proved under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
  conditional conjecture assumptions.
- **Open conjecture**: Conjecture 3 (`conj:strong-ironing` in `analysis.tex:194–200`,
  restated as Conjecture 4 in `proofs.tex:151–157`) is formalized as the predicate
  `Papers.arxiv_2505_19527.StrongIroningConjecture` using canonical `(1, ε)`-quasi-isometries
  (`Metric.IsQuasiIsometry 1 (ε ρ)`), paired with constant-shift isometry witnesses
  (`strongIroning_const_shift`, `strongIroning_zero_one_witness`), and is not assumed as an axiom.
- **Empirical sections**: Section 4 (`sec:experiments`) reports empirical training and
  validation benchmarks on MNIST, CIFAR-10, and CIFAR-100 and contains no mathematical statements.
- **Statement and proof notes**: Proposition 2 (`prop:linear-ironing`) omits the vertical
  shift $\sup \phi$ when comparing $S(\Gamma, \rho) \cap K^\perp$ and
  $S(\Gamma', \rho) \cap K^\perp$, and the appendix proof of Lemma 5
  (`lemma:open-unreachables`, restated as Lemma 6 in Appendix A) states an intermediate
  full-sphere characterization without intersecting with $\mathrm{epi}(f)$; see
  `## Formalization Notes` for full details, compiling counterexamples, and sharp repaired
  theorems.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2505_19527` and are re-exported by
`Papers/arxiv_2505_19527.lean`.

| Compiled Source (`arXiv:2505.19527v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`sec:rbo`) & Section 3.1 (`sub:notation`): Euclidean ambient space $\mathbb{R}^{d+1}$, graphs $\Gamma$, epigraphs $\mathrm{epi}(f)$, tubular neighborhoods $B(X, \rho)$, Hausdorff distance $d_H$ | `Papers/arxiv_2505_19527/Basic.lean` | `euclidProdEquiv`, `graphPt`, `paramProj`, `heightProj`, `graph`, `epigraph`, `graphHomeomorph`, `hausdorffDist_le_iff_subset_thickening`, `hausdorffEDist_graph_lt_top_iff` |
| Section 2 (`eq:distance-invariant`, `eq:descent-step`, `eq:projection-step`, `algo:rolling-ball`, `eq:projection-loop`): RBO step, distance invariant, $\rho \to 0$ GD limit, inner projection GD loop | `Papers/arxiv_2505_19527/Algorithm.lean` | `HasDistanceInvariant`, `upwardUnitNormal`, `steepestAscentVec`, `rboProject`, `rboCandidate`, `rboStep`, `rboIterate`, `rboOutput`, `tendsto_rboCandidate_zero`, `dist_paramProj_rboStep_gd_le`, `halfDistSqToGraph`, `hasGradientAt_halfDistSqToGraph`, `projLoopStep`, `projLoopIterate`, `quadLoss_hasDistanceInvariant`, `quadLoss_witness_twoD` |
| Section 3.2 (`eq:upper-offset-function`) & Appendix A (`eq:upper-offset-function-2`): upper offset function $\phi_\rho$ and hemisphere supremum representations | `Papers/arxiv_2505_19527/UpperOffset.lean` | `upperOffset`, `upperOffset_eq_sSup_sqrt`, `upperOffset_eq_sSup_add_sqrt`, `add_sqrt_le_upperOffset`, `upperOffset_le_add_radius`, `add_radius_le_upperOffset`, `upperOffset_const`, `upperOffset_add_const` |
| Section 3.1–3.2 (`sub:notation`, `sub:ironing`): upper offset manifold $S(X, \rho)$, equality $S(\Gamma, \rho) = \mathrm{graph}(\phi_\rho)$, continuity, and connected-component characterization | `Papers/arxiv_2505_19527/OffsetManifold.lean` | `upperOffsetSet`, `setUpperOffset`, `upperOffsetSet_graph_eq`, `isContinuous_upperOffset`, `upperOffsetSet_eq_connectedComponent` |
| Section 3 (`fig:smoothing`), Lemma 1 (`lemma:weak-ironing`), Appendix Corollary 3 (`lemma:ironing`), Conjecture 3 (`conj:strong-ironing`) | `Papers/arxiv_2505_19527/SurfaceIroning.lean` | `weak_ironing`, `weak_ironing_uniformOn_compact`, `weak_ironing_upperOffsetSet`, `riemannFunction`, `weak_ironing_riemannFunction`, `upperOffsetSet_range_eq_graph_of_large`, `ironing_corollary`, `StrongIroningConjecture`, `strongIroning_const_shift` |
| Proposition 2 (`prop:linear-ironing`) & tubular-neighborhood remark (`analysis.tex:179–186`) | `Papers/arxiv_2505_19527/LinearIroning.lean` | `perpTube`, `affineHyperplaneIso`, `linear_ironing_counterexample`, `linear_ironing_repaired`, `linear_ironing_of_sSup_eq_zero`, `linear_ironing_subset_thickening_repaired`, `linear_ironing_hausdorff_limit`, `linear_ironing_thickening_remark`, `linear_ironing_thickening_remark_limit`, `linear_ironing_oscillatory_witness_twoD` |
| Section 3.3 (Definition 1 `def:unreachable`, Proposition 4 `prop:unreachable-minima`, Lemma 5 `lemma:open-unreachables`) & Appendix A: unreachable points, Hessian sharpness threshold $1 / \sigma$, openness in $\Gamma$ | `Papers/arxiv_2505_19527/Unreachable.lean` | `IsUnreachable`, `isUnreachable_iff_disjoint_sphere_epigraph_diff_thickening`, `not_sphere_subset_thickening_parabola`, `unreachable_sharp_minima_at`, `unreachable_sharp_minima`, `sharpness_quadratic_witness`, `sharpness_quadratic_witness_twoD`, `isOpen_unreachable_graph`, `open_unreachables`, `parabola_unreachable_open_nhd_witness` |
