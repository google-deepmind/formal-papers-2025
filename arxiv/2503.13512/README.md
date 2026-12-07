# Positivity Sets of Hinge Functions (`arXiv:2503.13512v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Josef Schicho, Ayush Kumar Tewari, and Audie Warren, *Positivity sets of hinge functions*, `arXiv:2503.13512v1` (`hinges.tex`).

## Source & Attribution

- **Title**: *Positivity sets of hinge functions*
- **Author(s)**: Josef Schicho, Ayush Kumar Tewari, Audie Warren
- **Copyright**: Copyright © 2025 Josef Schicho, Ayush Kumar Tewari, Audie Warren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13512 (`arXiv:2503.13512v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, examples, and counterexamples from `hinges.tex` (`arXiv:2503.13512v1`) are formalized and proved in `namespace Papers.arxiv_2503_13512` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Uncompiled comments and un-`\input`ed auxiliary source files are outside compiled scope. Five local formula and typographical divergences in `hinges.tex` are documented collegially with explicit counterexamples and repaired proofs under [Formalization Notes](#formalization-notes).

## Formalization Notes

All references below are to the compiled LaTeX source `hinges.tex` (`arXiv:2503.13512v1`).

1. **Min-to-absolute-value identity (§1, `hinges.tex:93`, `arXiv:2503.13512v1`)**:
   - *Source text*: Writes $\min(x, 0) = \frac{|x| + x}{2}$ when explaining the equivalence of the min-form definition (Equations (1)–(2)) and the absolute-value definition (Equation (3)) in §1.
   - *Note*: The expression $\frac{|x| + x}{2}$ equals $\max(x, 0)$ and fails for negative $x$ (e.g., at $x = -1$, $\min(-1, 0) = -1 \neq 0 = \frac{|-1| + (-1)}{2}$). The intended identity is $\min(x, 0) = \frac{x - |x|}{2}$.
   - *Formalization*: Disproved in `Papers.arxiv_2503_13512.not_forall_min_zero_eq_add_abs_div_two` and proved in repaired form in `Papers.arxiv_2503_13512.min_zero_eq_sub_abs_div_two` (`Defs.lean`), using which `Papers.arxiv_2503_13512.isHingeFunction_iff_isMinHingeFunction` holds unconditionally.

2. **Triangle vertices typography (§3, `hinges.tex:184`, `arXiv:2503.13512v1`)**:
   - *Source text*: States "Assume that the vertices of the triangle are $(0,0)$, $(2,0)$, and $(2,0)$" before defining $L_1,\dots,L_5$ and $h(x, y)$ (`hinges.tex:187`).
   - *Note*: The third vertex $(0, 2)$ is misprinted as $(2, 0)$; the convex hull of $\{(0, 0), (2, 0), (2, 0)\}$ is a line segment, whereas $h(x, y)$ (`hinges.tex:187`, matching `examplep7.maple` and `trianglefromhinge.pdf`) has positivity set equal to the open triangle with vertices $(0, 0)$, $(2, 0)$, and $(0, 2)$.
   - *Formalization*: Disproved for the repeated vertex list in `Papers.arxiv_2503_13512.not_positivitySet_triangleHinge_subset_convexHull_00_20` (witnessed by $(1/2, 1/2)$) and proved for the intended triangle in `Papers.arxiv_2503_13512.positivitySet_triangleHinge` (`Examples.lean`).

3. **Factor of $2$ in homogeneous difference identity (§4, proof of Theorem 2, `hinges.tex:223`, `arXiv:2503.13512v1`)**:
   - *Source text*: Writes $h(p) - h(-p) = 2\boldsymbol{\gamma}\cdot p$, where $\boldsymbol{\gamma} = \nabla h(q) + \nabla h(-q)$ is the local gradient sum at $0$.
   - *Note*: By Euler's relation $h(p) = \nabla h(p) \cdot p$ and $h(-p) = \nabla h(-p) \cdot (-p)$, subtracting gives $h(p) - h(-p) = (\nabla h(p) + \nabla h(-p)) \cdot p = \boldsymbol{\gamma} \cdot p$ without the factor of $2$ (for example, $h(x) = x$ on $\mathbb{R}$ gives $\gamma = 2$ and $h(1) - h(-1) = 2 \neq 4 = 2(\gamma \cdot 1)$).
   - *Formalization*: Disproved in `Papers.arxiv_2503_13512.not_forall_sub_neg_eq_two_inner_localGradient` and proved in repaired form in `Papers.arxiv_2503_13512.HingeRepr.sub_neg_eq_inner_localGradient` (`LocalGradient.lean`), which suffices for the inequality $\boldsymbol{\gamma} \cdot v_i > 0$.

4. **Sign in boundary vanishing identity (§4, proof of Theorem 2, `hinges.tex:228`, `arXiv:2503.13512v1`)**:
   - *Source text*: Deduces $\boldsymbol{\gamma} \cdot g_i = \frac{h(g_i) + h(-g_i)}{2} = 0$ for $g_i \in G_C$.
   - *Note*: The formula $\boldsymbol{\gamma} \cdot p = \frac{h(p) + h(-p)}{2}$ fails in general (for example, $h(x) = |x|$ on $\mathbb{R}$ gives $\gamma = 0$ and $\gamma \cdot 1 = 0 \neq 1 = \frac{h(1) + h(-1)}{2}$). The intended formula is $\boldsymbol{\gamma} \cdot g_i = h(g_i) - h(-g_i) = 0$, which vanishes because $h(g_i) = h(-g_i) = 0$ on $\partial C$.
   - *Formalization*: Disproved in `Papers.arxiv_2503_13512.not_forall_inner_localGradient_eq_add_div_two` and proved cleanly in `Papers.arxiv_2503_13512.inner_localGradient_eq_zero_of_mem_symBoundary` (`LocalGradient.lean`).

5. **Sign slip in Case 2 inequality (§5.1.2, `hinges.tex:349`, `arXiv:2503.13512v1`)**:
   - *Source text*: States the Case 2 condition on $\pi$ ($\boldsymbol{e} \cdot \boldsymbol{p} \ge 0$) as $s(\boldsymbol{p}) \le |\boldsymbol{e} \cdot \boldsymbol{p}| = -\boldsymbol{e} \cdot \boldsymbol{p}$.
   - *Note*: On $\pi$, $|\boldsymbol{e} \cdot \boldsymbol{p}| = \boldsymbol{e} \cdot \boldsymbol{p}$ rather than $-\boldsymbol{e} \cdot \boldsymbol{p}$ (failing whenever $\boldsymbol{e} \cdot \boldsymbol{p} > 0$, e.g. $e = p = (1, 0)$). The intended condition is $s(\boldsymbol{p}) \le -|\boldsymbol{e} \cdot \boldsymbol{p}| = -\boldsymbol{e} \cdot \boldsymbol{p}$.
   - *Formalization*: Disproved in `Papers.arxiv_2503_13512.not_forall_abs_inner_eq_neg_inner`, while the signed condition $s(\boldsymbol{p}) < -\boldsymbol{e} \cdot \boldsymbol{p} \le 0$ is verified directly in `Papers.arxiv_2503_13512.exists_hinge_positivitySet_eq_of_span_symBoundary_inter_convexHull_eq_empty` (`Converse2D.lean`).

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2503_13512/Defs.lean) | Hinge representations (§1, Equations (1)–(3)), one-hidden-layer ReLU skip-connection equivalence (`TauCeti.Neuromanifold.reluActivation`), piecewise affineness (`TauCeti.IsPiecewiseAffineOn`), polytopal sets and cones (`positivitySet` is polytopal, `MeasureTheory.IsPositivelyHomogeneous`), asymmetric part $R_C$ (`asymSet`), symmetric boundary $G_C$ (`symBoundary`), and local cones $C_q$ (`localCone`). |
| [LocalGradient.lean](Papers/arxiv_2503_13512/LocalGradient.lean) | Local gradient symmetry (Lemma 1 and global remark), local cone reduction, and necessary condition in $\mathbb{R}^d$ (Theorem 2) together with the cone necessity direction of Theorem 1. |
| [SectorFan.lean](Papers/arxiv_2503_13512/SectorFan.lean) | Planar orientation geometry (`det2`, `closedSector`, `openSector`), linear interpolation (`sectorLinear`), quarter-turn rotation (`perpLeft`), ray-slope ordering, half-plane sector decomposition, and symmetric pasting on ray fans (`TauCeti.IsPiecewiseAffineOn`, `Function.Even`, `MeasureTheory.IsPositivelyHomogeneous`). |
| [Classification.lean](Papers/arxiv_2503_13512/Classification.lean) | Characterization of 2D positively homogeneous hinge functions as $s(x) + \langle e, x \rangle$ with $s$ even (`Function.Even`), degree-`1` positively homogeneous (`MeasureTheory.IsPositivelyHomogeneous`), and piecewise affine (`TauCeti.IsPiecewiseAffineOn`) (Lemma 2). |
| [Converse2D.lean](Papers/arxiv_2503_13512/Converse2D.lean) | Half-plane avoidance when $G_C \subseteq \{0\}$ (Lemma 3), sector subdivision and interpolation converse (Proposition 1, §5.1–§5.4), full 2D polytopal-cone characterization (Theorem 1), and symmetric polytopal cone corollary. |
| [Examples.lean](Papers/arxiv_2503_13512/Examples.lean) | Concrete planar and 3D examples: introductory hinge function (Figure 1), open square `1 - |x| - |y|`, five-hinge triangle (Figure 4), 4-component fan (Figure 5) with `ConnectedComponents ≃ Fin 4`, non-realisable 3-fan (Figure 6), asymmetric open quadrant witness (Lemma 3 / Theorem 1), and 3D symmetric non-hinge function (Figure 7). |
| [FanExamples.lean](Papers/arxiv_2503_13512/FanExamples.lean) | Symmetric $2m$-fan cones (Example 1) via both Theorem 1 and an explicit hinge sum, plus bounded box-truncated fan hinges with `2 * m` bounded connected components. |

## Main Theorems

- `Papers.arxiv_2503_13512.isHingeFunction_iff_isMinHingeFunction` & `isHingeFunction_iff_exists_relu_skip` (`Defs.lean`): equivalence of absolute-value hinge functions, min/max-form hinge functions, and one-hidden-layer ReLU networks with skip connections.
- `Papers.arxiv_2503_13512.HingeRepr.localGradient` (`LocalGradient.lean`): local gradient symmetry $\nabla h(q) + \nabla h(2p - q) = \gamma$ near $p$.
- `Papers.arxiv_2503_13512.not_isPositivitySet_of_span_symBoundary_inter_convexHull_nonempty` (`LocalGradient.lean`): local necessary condition $\langle G_{C_q} \rangle \cap \mathrm{conv}(R_{C_q}) = \emptyset$ in $\mathbb{R}^d$.
- `Papers.arxiv_2503_13512.isHingeFunction_iff_exists_centSymm_posHomog_add_inner` (`Classification.lean`): 2D positively homogeneous hinge classification.
- `Papers.arxiv_2503_13512.exists_halfPlane_avoiding_frontier_of_symBoundary_subset_zero` (`Converse2D.lean`): open half-plane selection avoiding $\partial C$ when $G_C \subseteq \{0\}$.
- `Papers.arxiv_2503_13512.isPositivitySet_iff_span_symBoundary_inter_convexHull_eq_empty` (`Converse2D.lean`): full 2D characterization $C$ is a positivity set $\iff \langle G_C \rangle \cap \mathrm{conv}(R_C) = \emptyset$.
- `Papers.arxiv_2503_13512.fourFanHinge_connectedComponents`, `not_isPositivitySet_threeFanCone`, & `not_isHingeFunction_symMax3` (`Examples.lean`): concrete 4-component, non-realisable 3-fan, and 3D non-hinge results.
- `Papers.arxiv_2503_13512.exists_hinge_positivitySet_two_mul_bounded_components` (`FanExamples.lean`): bounded positivity sets with $2m$ bounded connected components for every $m \in \mathbb{N}$.
