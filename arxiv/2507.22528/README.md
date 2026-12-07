# Supersymmetric Schur Polynomials Have Saturated Newton Polytopes (`arXiv:2507.22528v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dang Tuan Hiep and Khai-Hoan Nguyen-Dang, *Supersymmetric Schur
polynomials have saturated Newton polytopes*, `arXiv:2507.22528v2`
(`SuperSchur.tex`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and all declarations placed inside
`namespace Papers.arxiv_2507_22528`.

## Source & Attribution

- **Title**: *Supersymmetric Schur polynomials have saturated Newton polytopes*
- **Author(s)**: Dang Tuan Hiep, Khai-Hoan Nguyen-Dang
- **Copyright**: Copyright © 2025 Dang Tuan Hiep, Khai-Hoan Nguyen-Dang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22528 (`arXiv:2507.22528v2`); arXiv math.CO (2025),
  publication date 2025-08-20
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an
  AI-generated mathematical formalization adapted from the source preprint. Mathematical statements
  in Section 2 and Section 3 that fail under the initial-segment or unbounded hypotheses (see
  `## Formalization Notes` below) are accompanied by explicit counterexamples on canonical carriers
  and sharp repairs using joint subset hook inequalities, nonnegative/box polyhedral constraints,
  the full $S_k$-orbit permutahedron, and Edmonds' polymatroid base-polyhedron integrality theorem.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, lemmas, theorems, corollaries, remarks, and worked examples
  (including Tableau Figures `SS_Tableau_Exp1.png`, `SS_Tableau_Exp2.png`, and Hexagon Figure 1,
  together with the Moens–Van der Jeugt determinantal formula and the full Stembridge linear-basis
  theorem for supersymmetric polynomials) in `arXiv:2507.22528v2` are formalized under standard
  Lean axioms without external axiomatic pillars.
- Seven categories of mathematical discrepancies in `SuperSchur.tex` are documented collegially in
  `## Formalization Notes`, refuted on concrete canonical carriers satisfying all standing paper
  assumptions in `Papers/arxiv_2507_22528/Errata.lean`, and repaired sharply to prove Theorem 3.5,
  Corollary 3.4, Rado's permutahedron theorem (Equation (2)), and LP optimization over
  $\operatorname{Newton}(S_\lambda)$ unconditionally.
- The informal closing algorithmic note in Remark 3.1 citing Tardos' (1986) strongly
  polynomial-time LP algorithm is a computational-complexity remark outside the static polyhedral
  model, whereas exact attainment of every linear objective at an integral extreme point of $H$ and
  at a monomial exponent of $\operatorname{Newton}(S_\lambda)$ is formalized completely.

## Formalization Notes

All references below refer to the compiled LaTeX source
`SuperSchur.tex` (`arXiv:2507.22528v2`). Every counterexample
respects all standing hypotheses of the paper (in particular $k, \ell \ge 1$ and
$\lambda \in H(k, \ell)$ for $S_\lambda$, and $k \ge \ell(\lambda)$ for classical Schur results),
and `Papers.arxiv_2507_22528.exists_hookPartition_and_tableau_witness` establishes joint
non-vacuity of the standing hypotheses.

1. **Initial-segment hook inequalities vs. joint subset hook inequalities**
   (Proposition 2.1 at `SuperSchur.tex:249-267`,
   Theorem 2.2 at `SuperSchur.tex:303-330`, `SuperSchur.tex:130-143`, and proof
   of Theorem 3.5 at `SuperSchur.tex:603-614`):
   - *Discrepancy*: The text characterizes realizable tableau contents $(\mathbf a, \mathbf b)$ and
     $\operatorname{Supp}(S_\lambda)$ using separate initial-segment prefix bounds
     $A_{\le r} \le \sum_{i \le r} \lambda_i$, $B_{\le s} \le \sum_{j \le s} \lambda'_j$, and
     $|\mathbf a| + |\mathbf b| = |\lambda|$ (`SatisfiesHookInequalities`). These allow a
     $(k, \ell)$-hook box to be double-counted across rows and columns and omit non-initial subset
     bounds. Moreover, at `SuperSchur.tex:265`, mixed RS insertion of
     $w = t_1^{a_1}\cdots t_k^{a_k} u_\ell^{b_\ell}\cdots u_1^{b_1}$ does not satisfy
     $\sum_{i \le r} \operatorname{shape}(P(w))_i = A_{\le r}$, because $u$-letters can sit in the
     first $r$ rows and bump/extend those rows. Consequently
     $\operatorname{Newton}(S_\lambda) \subseteq H$
     (`newtonPolytope_superSchurPoly_subset_hookPolyhedron`), whereas
     $\operatorname{Conv}(B_\lambda) = H$, $\operatorname{Newton}(S_\lambda) = H$, and
     $H \cap \mathbb{Z}^{k+\ell} = \operatorname{Supp}(S_\lambda)$ fail in general.
   - *Counterexamples (`Errata.lean`)*: `satisfiesHook_not_joint_twoTwo`,
     `not_propHookContent_literal`, `not_thmSupportHook_literal`,
     `mixedRSInsertion_twoTwo_shape_eq`, `mixedRSInsertion_uOne_rowLen_zero_eq`, and
     `hookPolyhedron_inter_intPoints_ne_support_twoOneOne`.
   - *Repairs*: Support and tableau realizability are characterized by the joint subset hook
     inequalities $\sum_{i \in I} a_i + \sum_{j \in J} b_j \le h_\lambda(|I|, |J|)$
     (`SatisfiesJointHookInequalities`) in
     `exists_superYoungTableau_iff_satisfiesJointHookInequalities` and
     `mem_support_superSchurPoly_iff_satisfiesJointHookInequalities` (`HookSupport.lean`).
     Theorem 3.5 (`hasSaturatedNewtonPolytope_superSchurPoly`,
     `hasSaturatedNewtonPolytope_superSchurPoly_all`) is proved unconditionally in `MainTheorem.lean`
     via submodularity of `jointHookCapacity` (`isSubmodular_jointHookCapacity`), base-polyhedron
     identification (`newtonPolytope_superSchurPoly_eq_basePolyhedron`), and Edmonds' extreme-point
     integrality theorem (`integerHull_basePolyhedron_eq`).

2. **Converse of Hoffman–Kruskal without nonnegativity or box bounds**
   (Theorem 3.2, `SuperSchur.tex:415-423`):
   - *Discrepancy*: For an integer matrix $M \in \mathbb{Z}^{p \times q}$, integrality of
     $\{x \in \mathbb{R}^q \mid M x \le b\}$ for every $b \in \mathbb{Z}^p$ does not imply that $M$
     is totally unimodular without additional nonnegativity ($x \ge 0$) or box/two-sided
     constraints.
   - *Counterexamples (`Errata.lean`)*: `not_isTotallyUnimodular_hkCounterMatrix`,
     `integerHull_halfspacePolyhedron_hkCounterMatrix_eq` ($M = \begin{pmatrix} 1 & 2 \end{pmatrix}$),
     and `not_thmHK_literal`.
   - *Repairs (`PolyhedralModel.lean`)*: `integerHull_halfspacePolyhedron_eq_of_isTotallyUnimodular`
     and `integerHull_twoSided_eq_of_isTotallyUnimodular` prove the forward unbounded and two-sided
     Hoffman–Kruskal directions, while
     `isTotallyUnimodular_iff_forall_integerHull_nonneg_halfspacePolyhedron` and
     `isTotallyUnimodular_iff_forall_integerHull_box_twoSided` prove the exact `0 ≤ x` and
     box-constrained equivalences.

3. **Initial-segment formulation of Rado's support theorem and permutahedron**
   (Equation (2) at `SuperSchur.tex:97-108` and Corollary 2.3 at
   `SuperSchur.tex:342-355`):
   - *Discrepancy*: Defining $\Pi(\mu)$ via initial-segment prefix bounds
     $\sum_{i \le r} \alpha_i \le \sum_{i \le r} \mu_i$ and $|\alpha| = |\mu|$ omits non-initial
     subset inequalities needed when $\alpha$ is not weakly decreasing.
   - *Counterexamples (`Errata.lean`)*: `radoCounter_satisfies_initial_not_mem_support`,
     `not_corSupportSchur_literal`, `paperPermutahedron_ne_newtonPolytope_diagOneOne`, and
     `not_eqSnpSchur_literal` (on $\lambda = (1, 1)$, $k = 2$, $\alpha = (0, 2)$).
   - *Repairs (`HookSupport.lean`, `MainTheorem.lean`)*:
     `mem_support_diagramSchurPoly_iff_forall_subset`, `mem_support_diagramSchurPoly_iff_of_antitone`,
     `mem_paperPermutahedron_iff_mem_basePolyhedron_of_antitone`,
     `newtonPolytope_diagramSchurPoly_eq_basePolyhedron`,
     `basePolyhedron_schurCapacity_eq_convexHull_permOrbit`, and
     `newtonPolytope_diagramSchurPoly_eq_convexHull_permOrbit` (the $S_k$-orbit convex hull).

4. **Linear optimization over $H$ vs. $\operatorname{Newton}(S_\lambda)$**
   (Remark 3.1, `SuperSchur.tex:619-626`):
   - *Discrepancy*: Because $H$ strictly contains $\operatorname{Newton}(S_\lambda)$ in general,
     maximizing a linear functional $c \cdot u$ over $H$ need not return an exponent vector in
     $\operatorname{Supp}(S_\lambda)$.
   - *Counterexample (`Errata.lean`)*: `remarkTwoOne_hookPolyhedron_max_not_mem_support` (on
     $\lambda = (2, 1, 1)$, $k = 2, \ell = 1$, $c = (0, 1, 0)$, where $H$ maximizes at $(0, 3, 1)$
     while $\operatorname{Newton}(S_{(2,1,1)})$ satisfies $c \cdot u \le 2$).
   - *Repairs*: `exists_mem_intPoints_isMaxOn_hookPolyhedron` (`PolyhedralModel.lean`) establishes
     integer-vertex LP attainment over $H$, while
     `exists_mem_support_isMaxOn_newtonPolytope_superSchurPoly` and
     `exists_mem_extremePoints_support_isMaxOn_newtonPolytope_superSchurPoly` (`MainTheorem.lean`)
     prove LP attainment at an extreme point in $\operatorname{Supp}(S_\lambda)$ over
     $\operatorname{Newton}(S_\lambda)$.

5. **Odd-letter column-confinement observation**
   (Observation, `SuperSchur.tex:213`):
   - *Discrepancy*: While $t_1, \dots, t_r$ are strictly column-increasing and confined to the first
     $r$ rows (`row_lt_of_superYoungTableau_lt`), odd $u$-letters $u_1, \dots, u_s$ are only weakly
     column-increasing and strictly row-increasing, so $u_j$ need not lie in the first $s$ columns
     (only the total count bound $\sum_{j=1}^s b_j(T) \le \sum_{j=1}^s \lambda'_j$ holds).
   - *Counterexample (`Errata.lean`)*: `exampleTableauOne_zero_two_eq` (in Example 2.1, cell
     $(0, 2)$ holds $u_1$ in column $2 \ge 1$).

6. **Inclusion order $\mu \subseteq \lambda$ in Equation (1)**
   (`SuperSchur.tex:96`):
   - *Discrepancy*: The text glosses $\mu \subseteq \lambda$ as partial-sum dominance
     $\sum_{i=1}^n \mu_i \le \sum_{i=1}^n \lambda_i$ ($\forall n \ge 1$) rather than Young-diagram
     inclusion $\mu \le \lambda$ ($\forall i, \mu_i \le \lambda_i$).
   - *Counterexample (`Errata.lean`)*: `diagOneOne_partial_sum_le_diagTwo_not_le` ($\mu = (1, 1)$ vs.
     $\lambda = (2)$).
   - *Repair (`Defs.lean`)*: `superSchurPoly_eq_sum_schur_mul_skewSchur` sums over `lam.subdiagrams`.

7. **Product polytopes $P_\mu = \Pi(\mu) \times \Pi((\lambda/\mu)')$**
   (Equations (3), (4), RHS of (5), and (6), `SuperSchur.tex:109-125`):
   - *Discrepancies*: (a) $(\lambda/\mu)'$ is in general a skew diagram whose row counts need not be
     weakly decreasing; (b) even when $(\lambda/\mu)'$ is a partition, $s_\mu(x) s_{(\lambda/\mu)'}(y)$
     vanishes when $(\lambda/\mu)'$ has more than $\ell$ rows while the permutahedron box remains
     nonempty; (c) even when $s_{(\lambda/\mu)'}(y) \ne 0$, its support and Newton polytope are
     governed by the skew polymatroid capacity `skewCapacity` rather than $\Pi((\lambda/\mu)')$.
   - *Counterexamples (`Errata.lean`)*: `skew_transpose_not_partition_twoTwo`,
     `perm_box_zero_three_mem_paper_not_mem_support`, and `skew_perm_counter_twoOne_one`.
   - *Repairs*: `SchurProductSNP.lean` proves L109 (`hasSaturatedNewtonPolytope_skewSchurPoly`,
     `hasSaturatedNewtonPolytope_schur_mul_skewSchur`), and `MainTheorem.lean` proves the valid
     Schur-product decompositions `support_superSchurPoly_eq_iUnion_subdiagrams` and
     `newtonPolytope_superSchurPoly_eq_convexHull_iUnion`.

Standing-hypothesis non-vacuity is witnessed by
`Papers.arxiv_2507_22528.exists_hookPartition_and_tableau_witness`. Downstream theorems
(Theorem 3.5, Corollary 3.4, Rado's permutahedron theorem, and
Remark 3.1 LP attainment over $\operatorname{Newton}(S_\lambda)$) remain true and are proved
unconditionally under standard Lean axioms via the repaired joint-hook and polymatroid
characterizations above (no conditional wrappers are used).

**Summary of source statement disproofs and non-vacuity (`Errata.lean`):**

- Proposition 2.1 (`SuperSchur.tex:249`, `arXiv:2507.22528v2`):
  `Papers.arxiv_2507_22528.not_propHookContent_literal`,
  `Papers.arxiv_2507_22528.satisfiesHook_not_joint_twoTwo`,
  `Papers.arxiv_2507_22528.mixedRSInsertion_twoTwo_shape_eq`,
  `Papers.arxiv_2507_22528.mixedRSInsertion_uOne_rowLen_zero_eq`.
- Theorem 2.2 (`SuperSchur.tex:303`, `arXiv:2507.22528v2`):
  `Papers.arxiv_2507_22528.not_thmSupportHook_literal`,
  `Papers.arxiv_2507_22528.hookPolyhedron_inter_intPoints_ne_support_twoOneOne`.
- Theorem 3.2 converse without nonnegativity or box bounds (`SuperSchur.tex:415`,
  `arXiv:2507.22528v2`): `Papers.arxiv_2507_22528.not_thmHK_literal`,
  `Papers.arxiv_2507_22528.not_isTotallyUnimodular_hkCounterMatrix`,
  `Papers.arxiv_2507_22528.integerHull_halfspacePolyhedron_hkCounterMatrix_eq`.
- Corollary 2.3 (`SuperSchur.tex:342`, `arXiv:2507.22528v2`) and initial-segment
  Equation (2) (`SuperSchur.tex:104`, `arXiv:2507.22528v2`):
  `Papers.arxiv_2507_22528.not_corSupportSchur_literal`,
  `Papers.arxiv_2507_22528.radoCounter_satisfies_initial_not_mem_support`,
  `Papers.arxiv_2507_22528.not_eqSnpSchur_literal`,
  `Papers.arxiv_2507_22528.paperPermutahedron_ne_newtonPolytope_diagOneOne`.
- Remark 3.1 optimization over $H$ (`SuperSchur.tex:619`, `arXiv:2507.22528v2`):
  `Papers.arxiv_2507_22528.remarkTwoOne_hookPolyhedron_max_not_mem_support`.
- Observation on odd-letter column confinement (`SuperSchur.tex:213`, `arXiv:2507.22528v2`):
  `Papers.arxiv_2507_22528.exampleTableauOne_zero_two_eq`.
- Partial-sum dominance gloss in Equation (1) (`SuperSchur.tex:96`, `arXiv:2507.22528v2`):
  `Papers.arxiv_2507_22528.diagOneOne_partial_sum_le_diagTwo_not_le`.
- Product-polytope formulas Equations (3), (4), RHS of (5), and (6) (`SuperSchur.tex:110`,
  `arXiv:2507.22528v2`): `Papers.arxiv_2507_22528.skew_transpose_not_partition_twoTwo`,
  `Papers.arxiv_2507_22528.perm_box_zero_three_mem_paper_not_mem_support`,
  `Papers.arxiv_2507_22528.skew_perm_counter_twoOne_one`.

## Module Architecture

### Reusable Shared Prerequisites (`PaperLib`)

- `PaperLib.Optimization.IntegerProgramming.IntervalMatrix`: row consecutive-ones matrices
  (`Matrix.HasRowConsecutiveOnes`), permutable interval matrices (`Matrix.IsIntervalMatrix`),
  Heller–Tompkins–Fulkerson–Gross total unimodularity (`Matrix.IsIntervalMatrix.isTotallyUnimodular`),
  and integer-hull exactness (`Matrix.IsIntervalMatrix.integerHull_halfspacePolyhedron_eq`,
  `Matrix.IsIntervalMatrix.integerHull_box_inter_eq`).
- `PaperLib.Optimization.Combinatorial.PolymatroidIntegrality`: compactness and tight-set
  extreme-point characterization (`Optimization.mem_extremePoints_basePolyhedron_iff`), Edmonds'
  (1970) extreme-point integrality theorem (`Optimization.extremePoints_basePolyhedron_subset_intPoints`),
  integer-hull exactness (`Optimization.integerHull_basePolyhedron_eq`), and integer LP attainment
  (`Optimization.exists_mem_intPoints_isMaxOn_basePolyhedron`) for submodular base polyhedra.

### Paper Modules (`Papers/arxiv_2507_22528/`)

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Tableau weights (`tCount`, `uCount`, `superWeight`), alphabet-splitting equivalence `superYoungTableauSplitEquiv`, `superSchurPoly`, Schur expansion (Equation (1)), `ℓ = 0` specializations (`superYoungTableauZeroRightEquiv`, `superSchurPoly_zero_right`, `aeval_zero_right_superSchurPoly`), `SatisfiesHookInequalities`, `hookCap`, `SatisfiesJointHookInequalities`, `HasSaturatedNewtonPolytope`. |
| `Supersymmetry.lean` | Integer-hull characterization of SNP (`newtonPolytope_eq_integerHull_exponentSupport`), supersymmetric complete homogeneous polynomials `H_r(x, y)` (`superHsymm`), supersymmetry & cancellation property (`IsSupersymmetric`, `IsSupersymmetric.aeval_cancel_at`, `isSupersymmetric_superHsymm`, `isSupersymmetric_superSchurPoly`, `exists_nontrivial_isSupersymmetric`), Moens–Van der Jeugt determinantal formula (`superSchurPoly_eq_det_superHsymm`), and Stembridge linear independence (`linearIndependent_superSchurPoly_of_isHookPartition`). |
| `SuperDivisibility.lean` | Linear-factor divisibility (`prod_X_inl_add_X_inr_dvd_of_isSupersymmetric`) and `(S_k × S_ℓ)`-invariant Schur-product expansion (`mem_span_rename_schur_mul_schur_of_biSymmetric`). |
| `HookFactorization.lean` | Hook-gluing (`hookGlue`, `isHookPartition_hookGlue`) and Berele–Regev rectangle factorization (`superSchurPoly_hookGlue_eq`). |
| `StembridgeBasis.lean` | Supersymmetric subalgebra/submodule (`supersymmetricSubalgebra`, `supersymmetricSubmodule`), spanning theorem (`submodule_span_superSchurPoly_eq_isSupersymmetric`), and the full Stembridge `R`-linear basis (`supersymmetricBasis`). |
| `SuperWordRSK.lean` | Partition dominance lemma (`YoungDiagram.eq_of_dominates_of_transpose_dominates_of_card_eq`), super-alphabet stamping into `ℕ ×ₗ ℤ`, and RSK row-index transport. |
| `MixedRSInsertion.lean` | Genuine Berele–Regev `(k, ℓ)`-mixed RS row-for-`t` / column-for-`u` insertion (`mixedStep`, `mixedRSInsertion`, `mixedRSRecording`), multiplicity preservation, and shape cardinality. |
| `BereleRegevRS.lean` | Reverse mixed extraction (`mixedRevStep`), full two-sided Berele–Regev mixed RS bijection (`mixedRSEquiv`), and step-by-step cell addition recording dynamics. |
| `HookSupport.lean` | Forward joint hook inequalities, submodular corner peeling, repaired hook-content and support characterizations (`exists_superYoungTableau_iff_satisfiesJointHookInequalities`, `mem_support_superSchurPoly_iff_satisfiesJointHookInequalities`), and Rado's support theorem (`mem_support_diagramSchurPoly_iff_forall_subset`). |
| `PolyhedralModel.lean` | Row-sign invariance (`isTotallyUnimodular_diagonal_mul_iff`), interval-matrix TU, Hoffman–Kruskal integrality theorems (including `0 ≤ x` and box-constrained equivalences), hook constraint/extended matrices, `hookPolyhedron`, TU proof (`isTotallyUnimodular_hookExtendedMatrix`), `integerHull_hookPolyhedron_eq`, and LP attainment over $H$. |
| `MainTheorem.lean` | Polymatroid rank function `jointHookCapacity`, exact identification `newtonPolytope_superSchurPoly_eq_basePolyhedron`, Theorem 3.5 (`hasSaturatedNewtonPolytope_superSchurPoly`, `hasSaturatedNewtonPolytope_superSchurPoly_all`), repaired Remark 3.1 LP optimization over $\operatorname{Newton}(S_\lambda)$, Rado's permutahedron theorem (`newtonPolytope_diagramSchurPoly_eq_basePolyhedron`, `newtonPolytope_diagramSchurPoly_eq_convexHull_permOrbit`), and valid Schur-product union/convex-hull decompositions. |
| `SchurProductSNP.lean` | Skew-Schur polymatroid rank function `skewCapacity`, support characterization `mem_support_skewSchurPoly_iff_forall_subset`, `newtonPolytope_skewSchurPoly_eq_basePolyhedron`, and L109 SNP for skew Schur polynomials and every Equation (1) summand (`hasSaturatedNewtonPolytope_skewSchurPoly`, `hasSaturatedNewtonPolytope_schur_mul_skewSchur`). |
| `Examples.lean` | Concrete tableaux for Examples 2.1 and 2.2 (`exampleTableauOne`, `exampleTableauTwo`), Example 3.1 polynomial expansion, support, extreme points of Figure 1 hexagon, and L126 Schur-product non-inclusion. |
| `Errata.lean` | Compiling counterexamples on canonical carriers, literal statement refutations, and standing-hypothesis non-vacuity witness for all source discrepancies documented under `## Formalization Notes`. |
| `Papers/arxiv_2507_22528.lean` | Umbrella re-exporting all fourteen modules. |
