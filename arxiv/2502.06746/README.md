# Medial Axis in Pseudo-Euclidean Spaces (`arXiv:2502.06746v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adam Białożyt, *Medial Axis in Pseudo-Euclidean Spaces* (`arXiv:2502.06746v1`, `main.tex`).

## Source & Attribution

- **Title**: *Medial Axis in Pseudo-Euclidean Spaces*
- **Author(s)**: Adam Białożyt
- **Copyright**: Copyright © 2025 Adam Białożyt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06746 (`arXiv:2502.06746v1`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, proposition, lemma, corollary, example, remark, and counterexample in `Papers/arxiv_2502_06746/` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.
- **Canonical spaces and carriers**: The normalized pseudo-Euclidean space $\mathbb{R}_{(l,p)}$ is modeled on `PseudoEuclid l p := EuclideanSpace ℝ (Fin (l + p))`, bridged directly to existing quadratic-form, o-minimality, tangent-cone, Clarke-subdifferential, embedded-submanifold, invariance-of-domain, punctured-sphere homotopy, and Kuratowski-convergence libraries.
- **Open questions**: The three open problems posed in the paper (Questions 3.11, 4.2, and 5.2) are formalized as explicit `Prop` definitions (`halfspaceMedialAxisNonemptyQuestion`, `centralSetGermBallEquivQuestion`, `skeletonReachComparisonQuestion`).
- **Explicit non-degeneracy assumptions and repairs**: Where the preprint relies tacitly on non-degeneracy or omits necessary hypotheses, the formalization states the sharp hypotheses explicitly—including `X.Nonempty` (Theorems 3.5, 4.1, 6.3 and Lemma 3.12), `X₀.Nonempty` (Lemma 5.3), `k < l + p` ($\dim X \ge 1$, Theorem 6.2), `a ∉ X` (Remark 6.4), finite positive ray parameters in `centralSet` (`Section 4`), and the mathematical repairs documented with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

All declarations live in `namespace Papers.arxiv_2502_06746` and are re-exported by [`Papers/arxiv_2502_06746.lean`](Papers/arxiv_2502_06746/).

| Module | Sections / Items | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2502_06746/Defs.lean) | Sec. 1–2, Thm 3.1 | `PseudoEuclid`, `sigOp`, `pseudoInner`, `pseudoQuad`, `exists_orthonormalBasis_diagonal_quadraticForm`, `nonempty_isometryEquiv_pseudoQuad`, `pseudoDistSqEReal`, `pseudoDistSq`, `closestPoints`, `medialAxis`, `vacantAxis`, `IsAcausal`, `IsPseudoLipschitz`, `closestPoints_eq_singleton_of_mem`, `disjoint_medialAxis_of_isAcausal` |
| [`NormalSets.lean`](Papers/arxiv_2502_06746/NormalSets.lean) | Sec. 3 (`normalSet`, Props 3.2–3.3, Thms 3.4–3.5, Ex 3.6) | `normalSet`, `strictNormalSet`, `pseudoNormalCone`, `IsDefinableSet`, `properties_of_normalSet`, `closure_strictNormalSet_eq_normalSet`, `medialAxis_eq_compl_biUnion_union_vacantAxis`, `closestPoint`, `continuity_of_closestPoints`, `example1_pseudoLipschitz_curve` |
| [`DistanceCalculus.lean`](Papers/arxiv_2502_06746/DistanceCalculus.lean) | Sec. 3 (Cor 3.7, Thm 3.8, Cor 3.9, Thm 3.10, Que 3.11, Lem 3.12) | `continuous_pseudoDistSq`, `hasFDerivAt_pseudoDistSq_of_notMem_medialAxis`, `contDiffOn_pseudoDistSq_compl_closure_medialAxis`, `closestPoint_eq_sub_half_sigOp_gradient`, `clarkeSubdiff_pseudoDistSq_eq`, `mem_medialAxis_iff_nontrivial_clarkeSubdiff`, `halfspaceMedialAxisNonemptyQuestion`, `pseudoDistSq_eq_inf_pieces_near` |
| [`CentralSet.lean`](Papers/arxiv_2502_06746/CentralSet.lean) | Sec. 4 (`centralSet`, Thm 4.1, Que 4.2) | `centralRaySet`, `centralRayRadius`, `centralSet`, `centralSet_subset_compl`, `medialAxis_subset_centralSet`, `centralSet_subset_closure_medialAxis`, `IsGermMaximalBall`, `centralSetGermBallEquivQuestion` |
| [`RegularityAndNash.lean`](Papers/arxiv_2502_06746/RegularityAndNash.lean) | Sec. 5 (Thm 5.1, Que 5.2, Lem 5.3) | `regSet`, `sngSet`, `sngSet_two_eq_union`, `quad_pos_of_mem_tangentConeAt`, `disjoint_closure_medialAxis_regSet_two`, `skeletonReachComparisonQuestion`, `tendsto_pseudoDistSq_kuratowski`, `seqSetLimsup_closestPoints_subset`, `tendsto_pseudoDistSq_kuratowski_nhdsWithin`, `limsup_closestPoints_subset_nhdsWithin` |
| [`KuratowskiLimits.lean`](Papers/arxiv_2502_06746/KuratowskiLimits.lean) | Sec. 5 (Thm 5.4) | `medialAxis_subset_seqSetLiminf`, `medialAxis_subset_filterLiminf` |
| [`Hypersurfaces.lean`](Papers/arxiv_2502_06746/Hypersurfaces.lean) | Sec. 6 (Signature bound, Thms 6.1–6.3, Rem 6.4, joint witness) | `negSignature_le_one_of_mem_regSet_hypersurface`, `mem_sngSet_of_linearIndependent_closestPoints`, `mem_sngSet_of_mem_closestPoints_nhds`, `injOn_closestPoint_nhds_Γ`, `homeomorph_closestPoint_of_hypersurface`, `remark_sphere_transversal_hypersurface`, `exists_hypersurface_joint_witness` |
| [`Errata.lean`](Papers/arxiv_2502_06746/Errata.lean) | Counterexamples 1–4 & sharpness checks | `erratum_quadratic_triangle_euclidean`, `erratum_quadratic_triangle_pseudoEuclidean`, `erratum_medialAxis_vacantAxis_parentheses`, `erratum_example1_rho_nonzero`, `erratum_example1_closestPoints_wrong_point`, `erratum_localization_L_eq_one`, `sharpness_codim_full_space`, `sharpness_kuratowski_empty_limit` |
| [`GeometricErrata.lean`](Papers/arxiv_2502_06746/GeometricErrata.lean) | Counterexamples 5 & 6 (Thms 4.1 and 6.3) | `erratum_centralSet_without_acausality`, `erratum_centralSet_L_eq_one`, `dipFn`, `erratum_hypersurface_not_in_closure_medialAxis`, `erratum_hypersurface_L_eq_one` |

## Verification

- All modules build cleanly with `lake build`, pass `lake exe runLinter --no-build` and scoped `lake exe module-system`, and depend exclusively on standard Lean axioms (`lake exe axioms --module Papers.arxiv_2502_06746`).

## Formalization Notes

Statement discrepancies identified while formalizing Adam Białożyt, *Medial Axis in Pseudo-Euclidean Spaces* (`arXiv:2502.06746v1`, `main.tex`), each verified by compiling counterexamples in [`Errata.lean`](Papers/arxiv_2502_06746/Errata.lean) or [`GeometricErrata.lean`](Papers/arxiv_2502_06746/GeometricErrata.lean) and accompanied by the repaired formulation in `Papers/arxiv_2502_06746/`.

1. **Quadratic triangle inequalities (`main.tex:73–75`, Section 1)**:
   - *Source statement*: $|Q(x + y)| \le |Q(x)| + |Q(y)|$ whenever $x, y$ span a Euclidean subspace of $\mathbb{R}_{(l,p)}$, and $|Q(x + y)| \ge |Q(x)| + |Q(y)|$ whenever $x, y$ span a pseudo-Euclidean subspace of $\mathbb{R}_{(l,p)}$.
   - *Discrepancy and counterexamples*: Both inequalities omit the cross term $2\langle\langle x, y\rangle\rangle$:
     - In $\mathbb{R}_{(2,0)}$, $x = (1, 0)$ and $y = (1, 1)$ span a 2-dimensional Euclidean subspace, yet $|Q(x + y)| = 5 > 3 = |Q(x)| + |Q(y)|$ (`erratum_quadratic_triangle_euclidean` in `Errata.lean`). (With the Cauchy–Schwarz cross-term bound, $|Q(x + y)| \le 2(|Q(x)| + |Q(y)|)$ holds on Euclidean subspaces.)
     - In $\mathbb{R}_{(1,1)}$, $x = (1, 0)$ and $y = (0, 1)$ span a 2-dimensional pseudo-Euclidean subspace, yet $|Q(x + y)| = 0 < 2 = |Q(x)| + |Q(y)|$ (`erratum_quadratic_triangle_pseudoEuclidean` in `Errata.lean`).

2. **Missing parentheses in the `M_X` decomposition (`main.tex:160–162`, Theorem 3.4)**:
   - *Source statement*: $M_X = \mathbb{R}_{(l,p)} \setminus \bigcup \mathcal{N}'(a) \cup W_X$.
   - *Discrepancy and counterexample*: Under standard operator precedence, $(\mathbb{R}_{(l,p)} \setminus \bigcup_{a \in X} \mathcal{N}'(a)) \cup W_X$ includes the vacant axis $W_X$, whereas $M_X \cap W_X = \emptyset$ by definition. For the nonempty closed half-diagonal ray $X = \{(t, t) \in \mathbb{R}_{(1,1)} \mid t \ge 0\}$, the point $p = (0, -1)$ lies in $W_X \setminus M_X$, falsifying the unparenthesized identity (`erratum_medialAxis_vacantAxis_parentheses` in `Errata.lean`).
   - *Repaired statement*: $M_X = \mathbb{R}_{(l,p)} \setminus ((\bigcup_{a \in X} \mathcal{N}'(a)) \cup W_X)$ (`medialAxis_eq_compl_biUnion_union_vacantAxis` in `NormalSets.lean`).

3. **Squared distance and closest-point values on `V` in Example 3.6 (`main.tex:194–196`)**:
   - *Source statement*: For $X = \{(t, t^2/(1 + t^2), t) \in \mathbb{R}_{(2,1)} \mid t \in \mathbb{R}\}$ and $\boldsymbol{v} = (v, w, v) \in V = \{(v, w, v) \mid v, w \in \mathbb{R}\}$, $\rho(\boldsymbol{v}) = 0$ and $m(\boldsymbol{v}) = (v, v^2/(1 + v^2), v)$.
   - *Discrepancy and counterexamples*: For $(t, t^2/(1+t^2), t) \in X$ and $\boldsymbol{v} = (v, w, v) \in V$, $Q(x(t) - \boldsymbol{v}) = (t^2/(1 + t^2) - w)^2$, which depends only on $w$ (not $v$). Consequently, $\rho(\boldsymbol{v}) = 0$ holds only for $w \in [0, 1]$ and $m(\boldsymbol{v})$ is attained only for $w \in [0, 1)$ (at $t^2 = w/(1 - w)$):
     - At $a = (0, 2, 0) \in V$, $\rho(a, X) = 1 \neq 0$ and $m(a) = \emptyset$ (`erratum_example1_rho_nonzero` in `Errata.lean`).
     - At $v = (1, 0, 1) \in V$, $Q((1, 1/2, 1) - v) = 1/4 > 0 = Q((0, 0, 0) - v)$, so $(1, 1/2, 1) \notin m(v)$ while $(0, 0, 0) \in m(v)$ (`erratum_example1_closestPoints_wrong_point` in `Errata.lean`).
   - The valid part of Example 3.6—that $X$ is closed, $1$-pseudo-Lipschitz, and has $\rho(a, X) = -\infty$ and $m(a) = \emptyset$ for every $a \notin V$—is formalized in `example1_pseudoLipschitz_curve` (`NormalSets.lean`).

4. **Omission of `L < 1` in the localization lemma (`main.tex:262–265`, Lemma 3.12)**:
   - *Source statement*: Assumes only that $X$ is closed and $L$-pseudo-Lipschitz (without $L < 1$).
   - *Discrepancy and counterexample*: For $L = 1$, $X = \{(t, \max(1/2, t)) \in \mathbb{R}_{(1,1)} \mid t \in \mathbb{R}\}$ is closed, nonempty, and $1$-pseudo-Lipschitz with $x_0 = (0, 0) \notin X$ and $B(0, 0) \cap X = X_1$ nonempty, yet every Euclidean neighborhood of $0$ contains $x = (0, -\varepsilon)$ ($\varepsilon > 0$) with $\rho(x, X) = -\infty$ while $\rho(x, X_1) = -(1/2 + \varepsilon)^2$ (`erratum_localization_L_eq_one` in `Errata.lean`).
   - *Repaired statement*: Adding $L < 1$ (and $X \neq \emptyset$, $k \ge 1$; pairwise disjointness of the pieces $X_j$ is unnecessary) yields $\rho(x, X) = \min_{j=1}^k \rho(x, X_j)$ near $x_0$ (`pseudoDistSq_eq_inf_pieces_near` in `DistanceCalculus.lean`).

5. **Omission of acausality and `L < 1` in Theorem 4.1 (Section 4, `main.tex:279–282`)**:
   - *Source statement*: Claims $M_X \subseteq C_X \subseteq \overline{M_X}$ for any closed set $X$ in pseudo-Euclidean space.
   - *Discrepancy and counterexamples*: Both inclusions require stronger hypotheses (and `centralSet` requires finite positive ray radii `0 < r_v < \infty` so ray endpoints stay finite and outside $X$):
     - Without acausality, $M_X \subseteq C_X$ fails even for finite $1$-pseudo-Lipschitz sets: $X = \{(0, 0), (1, 1)\} \subset \mathbb{R}_{(1,1)}$ has $(0, 0) \in M_X$ while $C_X = \emptyset$ (`erratum_centralSet_without_acausality` in `GeometricErrata.lean`).
     - At $L = 1$, $C_X \subseteq \overline{M_X}$ fails even for closed, nonempty, definable, acausal $1$-pseudo-Lipschitz sets: $X = \{(t, \sqrt{t^2 + (1 + t^2)^{-1}}) \mid t \in \mathbb{R}\} \subset \mathbb{R}_{(1,1)}$ satisfies $0 \in C_X$ while $0 \notin \overline{M_X}$ (`erratum_centralSet_L_eq_one` in `GeometricErrata.lean`).
   - *Repaired statement*: $M_X \subseteq C_X$ holds for all acausal $X$, and $M_X \subseteq C_X \subseteq \overline{M_X}$ holds for all nonempty closed $L$-pseudo-Lipschitz $X$ with $L < 1$ (`medialAxis_subset_centralSet`, `centralSet_subset_closure_medialAxis`, and `medialAxis_subset_centralSet_subset_closure` in `CentralSet.lean`).

6. **Omission of `a ∉ \overline{M_X}`, `L < 1`, and `\dim_a \Gamma = n - 1` (and proof gap) in Theorem 6.3 (`main.tex:381–386`)**:
   - *Source statement*: Assumes $X$ is $1$-pseudo-Lipschitz and $a \notin M_X$ (with $\Gamma$ an unspecified $C^1$ submanifold, and argues injectivity by segment inclusion $[x_1, m(a)], [x_2, m(a)]$).
   - *Discrepancy and counterexamples*:
     - Replacing $a \notin \overline{M_X}$ by $a \notin M_X$ fails even in the Euclidean case ($L = 0 < 1$): for the $C^1$ hypersurface graph $X = \{(t, \mathrm{dipFn}(t))\} \subset \mathbb{R}_{(2,0)}$ with accumulating symmetric dips around $c_k = (1/4)^{k+1}$, the point $a = (0, 1) \in \overline{M_X} \setminus M_X$ has $m(a) = \{(0, 0)\} \subset Reg_1^1 X$ and is transversal to $\Gamma = \{x_1 = 1\}$, yet every neighborhood $S = B(a, r) \cap \Gamma$ intersects $M_X$, `closestPoint X` is discontinuous on $S$, $m(S)$ is not open in $X$ or $Reg_1^1 X$, and no homeomorphism $S \simeq_t m(S)$ exists (`erratum_hypersurface_not_in_closure_medialAxis` in `GeometricErrata.lean`).
     - Allowing $L = 1$ fails even when $a \notin \overline{M_X}$ and $X$ is smooth and acausal: for $X = \{(t, \sqrt{t^2 + (1 + t^2)^{-1}})\} \subset \mathbb{R}_{(1,1)}$, $a = (0, 0) \notin \overline{M_X}$ has $m(a) = (0, 1) \in Reg_1^1 X$ and $\Gamma = \{x_1 = 0\}$ transversal, yet $m(x) = \emptyset$ for every $x \in S \setminus \{0\}$ (`erratum_hypersurface_L_eq_one` in `GeometricErrata.lean`).
     - In addition, injectivity of $m|_S$ for small balls around $a$ uses collinearity of $x_1 - z$ and $x_2 - z$ in $(T_z X)^{\perp_Q}$ (where $z = m(x_1) = m(x_2)$) together with Rolle's theorem along $[x_1, x_2]$, rather than containment between $[x_1, m(a)]$ and $[x_2, m(a)]$, and domain invariance requires $\dim_a \Gamma = \dim_m X = l + p - 1$.
   - *Repaired statement*: Under $X$ nonempty closed $L$-pseudo-Lipschitz ($L < 1$), $a \notin \overline{M_X}$, $m(a) \in Reg_1^{l+p-1} X$, and $a \in Reg_1^{l+p-1} \Gamma$ with $a - m(a) \notin T_a \Gamma$, $m$ restricts on $S = B(a, r) \cap \Gamma$ to a homeomorphism onto an open subset of $X$ and $Reg_1^{l+p-1} X$ (`injOn_closestPoint_nhds_Γ` and `homeomorph_closestPoint_of_hypersurface` in `Hypersurfaces.lean`).
