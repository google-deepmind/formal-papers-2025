# Determinants of Steiner Distance Hypermatrices (`arXiv:2505.10501v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joshua Cooper and Zhibin Du, *"Determinants of Steiner Distance
Hypermatrices"* (`arXiv:2505.10501v1`, 15 May 2025), inside `namespace Papers.arxiv_2505_10501`.

## Formalization Notes

The notes below record the mathematical statement discrepancies and minor clarifications observed
while formalizing Joshua Cooper and Zhibin Du, *"Determinants of Steiner Distance Hypermatrices"*
(`arXiv:2505.10501v1`, 15 May 2025, `main.tex`), together with the corresponding Lean 4
machine-checked counterexamples and amended theorems.

---

### 1. Waring Rank Bound in Corollary 2.2 (`main.tex:99–105`)

- **Source text (`arXiv:2505.10501v1`, `main.tex:100–104`)**: For a tree $T$ on $n \geq 2$
  vertices, even $k \geq 2$, and $\mathbf{c} \in \mathcal{H}_n$,
  $$
  M(\underbrace{\mathbf{c}, \ldots, \mathbf{c}}_k) = -2 \sum_{e \in E(T)} \alpha_e^{\prime k},
  $$
  *"so the left-hand side is a diagonal form of Waring rank at most $k - 1$."*
- **Observation**: The summation is indexed by the edge set $E(T)$, which has cardinality
  $\lvert E(T)\rvert = n - 1$ rather than $k - 1$. Consequently, the diagonal sum exhibits Waring
  rank at most $n - 1$. When $n - 1 > k - 1$ (for instance $n = 3$ and $k = 2$), the bound $k - 1$
  does not hold.
- **Formalized repair and machine-checked counterexample**:
  - `Papers.arxiv_2505_10501.hasWaringRankAtMost_steinerZeroSumForm` and
    `Papers.arxiv_2505_10501.waringRank_steinerZeroSumForm_le` establish that the diagonal
    degree-$k$ polynomial `steinerZeroSumForm T k` has Waring rank at most
    $\lvert E(T)\rvert = \lvert V\rvert - 1$.
  - On the $3$-vertex path tree $T = P_3$ (`SimpleGraph.pathGraph 3`, satisfying $n = 3 \geq 2$) at
    even order $k = 2$, `Papers.arxiv_2505_10501.eval_steinerHypermatrix_pathThreeZeroSumParam`
    identifies the restriction of $M$ to $\mathcal{H}_3$ with the nondegenerate binary quadratic
    form $-2(y_0^2 + y_1^2)$ (`pathThreeQuadForm`).
  - `Papers.arxiv_2505_10501.not_hasWaringRankAtMost_one_pathThree_quadForm` and
    `Papers.arxiv_2505_10501.waringRank_pathThree_quadForm_eq_two` prove over every field of
    characteristic zero (in particular over both $\mathbb{R}$ and $\mathbb{C}$) that this form does
    not have Waring rank $\leq k - 1 = 1$, and in fact has exact Waring rank $2 = n - 1$
    (`Papers.arxiv_2505_10501.waringRank_steinerZeroSumForm_pathGraph_three`).

---

### 2. Uncentered vs. Centered Cut Coordinates on the Affine Slice $\sum_i c_i = 1$ (`main.tex:197–201`)

- **Source text (`arXiv:2505.10501v1`, `main.tex:197–201`)**: For $\mathbf{c} \notin \mathcal{H}_n$
  normalized so that $\sum_i c_i = 1$, the remark writes that $M(\mathbf{c}, \ldots, \mathbf{c})
  \geq 0$ iff $\|P_T \mathbf{c}\|_k^k + \|\mathbb{J} - P_T \mathbf{c}\|_k^k \leq n - 1$, citing
  Theorem 2.1.
- **Observation**: The rows of $P_T$ are the centered cut vectors
  $\mathbf{a}'_e = \mathbf{a}_e - (\lvert A(e)\rvert / n)\mathbb{J}$ (`main.tex:67, 165`). While
  $\mathbf{c}^T \mathbf{a}'_e = \mathbf{c}^T \mathbf{a}_e = \alpha_e$ holds for
  $\mathbf{c} \in \mathcal{H}_n$, on the affine hyperplane $\mathbf{c}^T \mathbb{J} = 1$ one has
  $(P_T \mathbf{c})_e = \alpha_e - \lvert A(e)\rvert / n$
  (`Papers.arxiv_2505_10501.dotProduct_centeredCutVec`). Substituting $C = 1$ into Theorem 2.1
  gives $M(\mathbf{c}, \ldots, \mathbf{c}) = \sum_{e \in E(T)} (1 - \alpha_e^k - (1 - \alpha_e)^k)$
  in terms of the uncentered cut sums $\alpha_e = \mathbf{c}^T \mathbf{a}_e$.
  For example, at $\mathbf{c} = (4/3, 0, -1/3)$ on $P_3$ ($n = 3$, $k = 2$, root $r = 2$), one has
  $\sum_i c_i = 1$ and $M(\mathbf{c}, \mathbf{c}) = 2 \cdot (4/3)(-1/3) \cdot 2 = -16/9 < 0$,
  whereas the centered coordinates $(P_T \mathbf{c})_{e_1} = 1$ and $(P_T \mathbf{c})_{e_2} = 2/3$
  evaluate to $(1^2 + 0^2) + ((2/3)^2 + (1/3)^2) = 14/9 \leq 2 = n - 1$.
- **Formalized statement and machine-checked counterexample**:
  - `Papers.arxiv_2505_10501.eval_steinerHypermatrix_nonneg_iff_of_sum_eq_one` formalizes the
    exact Theorem 2.1 equivalence on `c ⬝ᵥ allOnesVec V = 1` in terms of the uncentered cut inner
    products `c ⬝ᵥ cutIndicator hT r e`.
  - `Papers.arxiv_2505_10501.centeredCut_sum_eq_one_counterexample_pathGraph_three` verifies the
    above $P_3$ counterexample (`![4 / 3, 0, -1 / 3]`) to the centered-coordinate inequality.

---

### 3. Minor Notational and Non-Degeneracy Clarifications

- **Argument count in Theorem 3.1 (`main.tex:211–218`)**: The displayed multilinear identities in
  Theorem 3.1 write $M(\mathbf{c}_1, \ldots, \mathbf{c}_n)$ where the order-$k$ multilinear form
  takes $k$ arguments $\mathbf{c}_1, \ldots, \mathbf{c}_k \in \mathbb{R}^V$. The formalization
  uses `Fin k → V → ℝ` throughout.
- **Congruence scaling exponent in Corollary 3.2 (`main.tex:269`)**: The proof of Corollary 3.2
  writes $\det(Z)^{(k-1)^n}$ when citing Proposition 4.4 of Hu, Huang, Ling, and Qi (2013), whereas
  the exact congruence scaling factor for an order-$k$, dimension-$n$ hypermatrix is
  $\det(Z)^{k(k-1)^{n-1}}$ (`Hypermatrix.hyperdet_congruenceTransform`). Because $\det(Z) = 1$
  (`SimpleGraph.IsTree.det_treeZetaMatrix`), the resulting determinant identity is unaffected.
- **Implicit non-degeneracy hypothesis $\lvert V\rvert \geq 2$ in Section 4 (`main.tex:328–401`)**:
  For a $1$-vertex tree ($\lvert V\rvert = 1$), the Steiner distance hypermatrix $M$ is identically
  zero, so $D = M A + A M$, $C = M A$, and $C_1 + C_3$ vanish and are not strictly positive
  definite. The formalization makes the implicit hypothesis `2 ≤ Fintype.card V` explicit in
  Lemmas 4.3 and 4.4 and Proposition 4.5, while the $k = 2$ sign theorem
  `steinerHypermatrixSignAt_two` holds unconditionally for all finite trees (including
  $\lvert V\rvert = 1$).

## Source & Attribution

- **Title**: *Determinants of Steiner Distance Hypermatrices*
- **Author(s)**: Joshua Cooper, Zhibin Du
- **Copyright**: Copyright © 2025 Joshua Cooper, Zhibin Du (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.10501 (`arXiv:2505.10501v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Every definition, lemma, proposition, theorem, and corollary in this formalization — across
    Sections 2, 3, and 4 as well as all supporting `PaperLib` libraries — depends only on
    standard Lean axioms, with zero custom axioms.
  - **Section 2 (`Papers/arxiv_2505_10501/ActionOnHyperplane.lean`)**:
    centered cut basis `centeredCutBasis` of `zeroSumSubmodule V`, edge-cut $k$-form identity
    (Theorem 2.1), even and odd zero-sum corollaries (Corollaries 2.2 and 2.3), Waring rank bound
    $\leq n - 1$ (`waringRank_steinerZeroSumForm_le`) together with the $P_3$ ($n = 3$, $k = 2$)
    counterexample refuting $k - 1$ over $\mathbb{R}$ and $\mathbb{C}$ (see `## Formalization Notes`),
    conditional strict negative definiteness (Theorem 2.4), Thomas's polarization identity
    (Theorem 2.5), explicit incidence inverse of $P'_T$ (Lemma 2.6), multilinear diagonalization on
    $\mathcal{H}_n$ (Corollary 2.7), and normalized affine positivity locus (`main.tex:197–201`).
  - **Section 3 (`Papers/arxiv_2505_10501/NearDiagonalization.lean`)**:
    rooted tree zeta/Möbius action on $\mathcal{H}_n$, symmetry and closed-form homogeneous
    evaluation of $U$ and $\mathbb{I}_{n-1}^k \oplus [0]$, Theorem 3.1 for
    even and odd $k$, Figure 1 (`n = 5`, `k = 4`) concrete entry verification, and Corollary 3.2
    (`steinerHyperdet_eq_hyperdet_nearDiagModel`, `steinerHyperdet_eq_hyperdet_even`,
    `steinerHyperdet_eq_hyperdet_odd`, and `steinerHyperdet_eq_of_card_eq`), deduced constructively
    from `Hypermatrix.hyperdet_congruenceTransform` (Hu, Huang, Ling, and Qi,
    *J. Symbolic Comput.* **50** (2013), 508–531, Proposition 4.4, cited on line 267 of the paper)
    via the Macaulay–Jouanolou resultant composition formula
    `MvPolynomial.multivariateResultant_comp` and `MvPolynomial.multivariateResultant_one_eq_det`.
  - **Section 4 (`Papers/arxiv_2505_10501/SignAndDefiniteness.lean`)**:
    Proposition 4.1 on $K_2$ and arbitrary $2$-vertex trees for all $k \geq 2$ (via direct
    bivariate Macaulay–Sylvester resultant evaluation at roots of unity), Lemma 4.2 on the all-ones
    reflection matrix $A = \frac{2}{n} J_n - I_n$, Lemma 4.3 on positive definiteness of
    $D = M A + A M$, Lemma 4.4 and $\det(C) > 0$ on $C = M A$ together with the $k = 2$ sign
    theorem (`steinerHypermatrixSignAt_two`), and Proposition 4.5 on strict positive definiteness
    of the order-$4$ twisted hypermatrix $C_1 + C_3$.
- **Open conjecture**:
  - Conjecture 1 (Section 4, `main.tex:286–288`) is formalized as the universe-polymorphic predicate
    `SimpleGraph.SteinerHypermatrixSignConjecture.{u} : Prop` (never assumed as an axiom), and proved
    unconditionally in the special cases $n = 1$, $n = 2$ ($K_2$, all $k \geq 2$), and $k = 2$ (all
    finite trees).

## Module Structure

- `Papers/arxiv_2505_10501.lean` — Root re-export module for `Papers.arxiv_2505_10501`.
- `Papers/arxiv_2505_10501/Defs.lean` — Zero-sum hyperplane, conditional negative definiteness,
  tree cut vectors and coordinate matrices, near-diagonal model hypermatrices, and reflection /
  twisted distance operators.
- `Papers/arxiv_2505_10501/ActionOnHyperplane.lean` — Section 2 (Action on $\mathbb{J}^\perp$).
- `Papers/arxiv_2505_10501/NearDiagonalization.lean` — Section 3 (Near-diagonalization).
- `Papers/arxiv_2505_10501/SignAndDefiniteness.lean` — Section 4 (Conclusion: hyperdeterminant sign
  cases and twisted positive definiteness).
- `## Formalization Notes` — Statement discrepancies and formalization notes on
  `arXiv:2505.10501v1`.

## Index of Formalized Results

| Paper Reference (`main.tex`) | Lean Declaration(s) | Mathematical Summary |
|:--- |:--- |:--- |
| Sec. 1 defs (`main.tex:51–61`): Steiner distance $S(U)$, Steiner tree $T_U$, hypermatrix $M_{\mathbf{i}}$, hyperdeterminant $\det(M)$ | `SimpleGraph.steinerDist`, `SimpleGraph.IsTree.isSteinerTree_subtreeHull`, `SimpleGraph.IsTree.eq_subtreeHull_of_connected_of_card_eq`, `SimpleGraph.steinerHypermatrix`, `Hypermatrix.toMultilinearMap`, `Hypermatrix.hyperdet`, `SimpleGraph.steinerHyperdet`, `Hypermatrix.hyperdet_eq_zero_iff` | Defines minimum connected-subgraph edge count, proves uniqueness of `T.subtreeHull U`, builds symmetric order-$k$ Steiner distance hypermatrices, and defines $\det(M)$ via `MvPolynomial.multivariateResultant` of contraction polynomials (matching the nontrivial-kernel criterion over algebraically closed fields). |
| Sec. 2 setup (`main.tex:67`): $\mathbb{J}$, $\mathcal{H}_n$, cut vectors $\mathbf{a}_e$, centered cut basis $\mathcal{C}(T)$ | `allOnesVec`, `zeroSumSubmodule`, `cutIndicator`, `centeredCutVec`, `centeredCutBasis`, `finrank_zeroSumSubmodule` | Defines the zero-sum hyperplane $\mathcal{H}_V = \mathbb{J}^\perp$, proves each centered cut vector $\mathbf{a}'_e$ lies in $\mathcal{H}_V$, constructs an $\mathbb{R}$-basis indexed by `T.edgeFinset`, and proves $\dim_{\mathbb{R}} \mathcal{H}_V = \lvert V\rvert - 1$. |
| Theorem 2.1 (`main.tex:70–95`) | `eval_steinerHypermatrix_eq_sum_cut`, `SimpleGraph.IsTree.eval_steinerHypermatrix_eq_sum` | Proves $M(\mathbf{c},\dots,\mathbf{c}) = \sum_{e \in E(T)} (C^k - \alpha_e^k - (C - \alpha_e)^k)$ for all finite trees (including $n = 1$) and $k \geq 1$, as well as over general commutative rings. |
| Corollary 2.2 (`main.tex:99–111`) | `eval_steinerHypermatrix_zeroSum_even`, `steinerZeroSumForm`, `waringRank_steinerZeroSumForm_le`, `not_hasWaringRankAtMost_one_pathThree_quadForm`, `waringRank_steinerZeroSumForm_pathGraph_three` | Proves $M(\mathbf{c},\dots,\mathbf{c}) = -2\sum_{e \in E(T)} \alpha_e^{\prime k}$ on $\mathcal{H}_V$ for even $k \geq 2$ and all finite trees; proves the sharp Waring rank bound $\leq \lvert E(T)\rvert = n - 1$ and constructs the $P_3$ ($n = 3$, $k = 2$) counterexample refuting rank $\leq k - 1$ over $\mathbb{R}$ and $\mathbb{C}$ (see `## Formalization Notes` §1). |
| Corollary 2.3 (`main.tex:113–124`) | `eval_steinerHypermatrix_zeroSum_odd` | Proves $M(\mathbf{c},\dots,\mathbf{c}) = 0$ on $\mathcal{H}_V$ for all finite trees and all odd $k \geq 1$. |
| Definition 1 (`main.tex:126–132`) | `IsConditionallyNegDef`, `IsConditionallyStrictNegDef` | Defines conditional negative definiteness and conditional strict negative definiteness for order-$k$ hypermatrices on $\mathcal{H}_V$. |
| Theorem 2.4 (`main.tex:134–146`) | `sum_univ_eq_add_sum_neighborFinset_edgeSide`, `isConditionallyStrictNegDef_steinerHypermatrix`, `isConditionallyNegDef_steinerHypermatrix`, `exists_mem_zeroSumSubmodule_eval_steinerHypermatrix_lt_zero`, `isConditionallyStrictNegDef_steinerHypermatrix_of_three_le_card` | Proves that $M$ is conditionally strictly negative definite for even $k \geq 2$ on every finite tree (non-vacuously whenever $\lvert V\rvert \geq 2$, with $\dim \mathcal{H}_V \geq 2$ when $\lvert V\rvert \geq 3$). |
| Theorem 2.5 (`main.tex:148–163`) | `MultilinearMap.thomas_polarization_smul`, `MultilinearMap.thomas_polarization`, `MultilinearMap.eq_of_diag_eq`, `toMultilinearMap_steinerHypermatrix_eq_fwdDiffList` | Formalizes Thomas's forward-difference polarization identity over `[Field K] [CharZero K]` via `TauCeti.fwdDiffList` and applies it to `G.steinerHypermatrix k`. |
| Lemma 2.6 (`main.tex:169–174`) | `augCutCoordMatrix`, `augIncidenceMatrix`, `augCutCoordMatrix_mul_augIncidenceMatrix`, `augIncidenceMatrix_mul_augCutCoordMatrix`, `isUnit_augCutCoordMatrix` | Proves explicit two-sided inverses for the augmented basis-change matrix $P'_T$ via oriented tree-edge incidence columns and $\mathbb{J}/n$. |
| Corollary 2.7 (`main.tex:179–191`) | `toMultilinearMap_steinerHypermatrix_zeroSum_even` | Deduces multilinear diagonalization $M(\mathbf{c}_1,\dots,\mathbf{c}_k) = (-2\mathbb{I}_{E(T)}^k)(P_T\mathbf{c}_1,\dots,P_T\mathbf{c}_k)$ on $\mathcal{H}_V$ for even $k \geq 2$. |
| Affine slice remark (`main.tex:197–201`) | `eval_steinerHypermatrix_nonneg_iff_of_sum_eq_one`, `centeredCut_sum_eq_one_counterexample_pathGraph_three` | Establishes the exact nonnegativity characterization on $\sum_i c_i = 1$ in terms of uncentered cut sums $\alpha_e = \mathbf{c} \cdot \mathbf{a}_e$ and provides the $P_3$ counterexample showing why centered coordinates $P_T\mathbf{c}$ fail there (see `## Formalization Notes` §2). |
| Sec. 3 zeta/Möbius setup (`main.tex:205–208`) | `SimpleGraph.IsTree.treeZetaMatrix`, `SimpleGraph.IsTree.treeMobiusMatrix`, `treeMobiusMatrix_col_ne_root_eq_augIncidenceMatrix`, `rootedCompCutCoordMatrix_mulVec_eq_neg_treeZetaMatrix`, `toMultilinearMap_steinerHypermatrix_zeroSumSubmodule` | Proves $Z$ and the rooted Möbius matrix $Z^{-1}$ are mutual inverses, reconciles off-root incidence columns and root-containing cut orientation ($P'_T\mathbf{c} = -Z\mathbf{c}$ on $\mathcal{H}_V$), and rewrites Corollary 2.7 via $\mathbb{I}_{n-1}^k \oplus [0]$. |
| Theorem 3.1 (`main.tex:211–258`) | `nearDiagOffHypermatrix`, `nearDiagIdentityHypermatrix`, `nearDiagModelHypermatrix`, `toMultilinearMap_steinerHypermatrix_nearDiagModel`, `steinerHypermatrix_eq_congruenceTransform_nearDiagModel`, `toMultilinearMap_steinerHypermatrix_even`, `steinerHypermatrix_eq_congruenceTransform_even`, `toMultilinearMap_steinerHypermatrix_odd`, `steinerHypermatrix_eq_congruenceTransform_odd` | Proves Graham–Lovász near-diagonalization across all of $\mathbb{R}^V$, both as multilinear forms and as hypermatrix congruences by $Z$, for even $k \geq 2$ and odd $k \geq 1$. |
| Corollary 3.2 (`main.tex:260–272`) & Figure 1 (`main.tex:274–280`) | `SimpleGraph.IsTree.det_treeZetaMatrix`, `Hypermatrix.hyperdet_congruenceTransform`, `steinerHyperdet_eq_hyperdet_nearDiagModel`, `steinerHyperdet_eq_hyperdet_even`, `steinerHyperdet_eq_hyperdet_odd`, `steinerHyperdet_eq_of_card_eq`, `figure_one_nearDiagModel_fin_five_witness` | Proves $\det(Z) = 1$ via linear extension (without assuming $Z$ is upper-triangular), proves hyperdeterminant congruence scaling $(\det Z)^{k(k-1)^{n-1}} \det(A)$, deduces $\det(M)$ depends only on $\lvert V\rvert$ and $k$ for all $k \geq 2$, and checks the concrete entries `-2, 0, 1, -1, 1, 0` of `nearDiagModelHypermatrix 4 (4 : Fin 5)` ($n = 5$, $k = 4$) described in `main.tex:274–280` (`order4-dimension5.png` referenced in `main.tex:278` is absent from the source archive). |
| Conjecture 1 (`main.tex:286–288`) | `SimpleGraph.SteinerHypermatrixSignAt`, `SimpleGraph.SteinerHypermatrixSignConjecture` | Formalizes Conjecture 1 as a `Prop` predicate (`Real.sign (T.steinerHyperdet k) = (-1)^(card V - 1)` when nonzero), without assuming it as an axiom. |
| Proposition 4.1 (`main.tex:292–300`) | `SimpleGraph.hyperdet_steinerHypermatrix_completeGraph_fin_two_eq_prod`, `steinerHypermatrixSignAt_completeGraph_fin_two_paper`, `steinerHyperdet_of_card_eq_two`, `steinerHypermatrixSignAt_of_card_eq_two` | Proves Conjecture 1 for $K_2$ and every $2$-vertex tree across all $k \geq 2$ via explicit bivariate resultant evaluation at roots of unity. |
| Lemma 4.2 (`main.tex:304–315, 363`) | `reflectionAllOnesMatrix_mulVec_decomp`, `reflectionAllOnesMatrix_mem_orthogonalGroup`, `inv_reflectionAllOnesMatrix`, `det_reflectionAllOnesMatrix` | Decomposes $\mathbf{v} = \mathbf{v}_0 + \mathbf{v}_1$ across $\mathcal{H}_V \oplus \mathbb{R}\mathbb{J}$ and proves $A = \frac{2}{n}J_n - I_n$ satisfies $A^{-1} = A$, $A \in O(V, \mathbb{R})$, and $\det(A) = (-1)^{\lvert V\rvert - 1}$ for `[Nonempty V]`. |
| Lemma 4.3 (`main.tex:328–344`) | `posDef_symTwistedDistMatrix`, `dotProduct_symTwistedDistMatrix_mulVec_decomp` | Proves $D = MA + AM$ is positive definite for $\lvert V\rvert \geq 2$. |
| Lemma 4.4 (`main.tex:346–366`) & $k = 2$ sign | `dotProduct_twistedDistMatrix_pos`, `exists_tree_not_isSymm_twistedDistMatrix`, `det_twistedDistMatrix_pos`, `steinerHyperdet_two_eq_det_steinerDistMatrix`, `det_steinerDistMatrix_sign`, `steinerHypermatrixSignAt_two` | Shows $C = MA$ satisfies $\mathbf{x}^T C \mathbf{x} > 0$ and $\det(C) > 0$ for $\lvert V\rvert \geq 2$ despite non-symmetry on `pathGraph 3`, and deduces Conjecture 1 for $k = 2$ on all finite trees. |
| Eq. (2) (`main.tex:397–399`) | `quarticTwistC1`, `quarticTwistC3`, `eval_quarticTwistC1_decomp`, `eval_quarticTwistC3_decomp`, `eval_quarticTwistC1_add_C3_decomp` | Decomposes $(C_1 + C_3)(\mathbf{w},\mathbf{w},\mathbf{w},\mathbf{w}) = 2M(\mathbf{x},\mathbf{x},\mathbf{x},\mathbf{x}) - 2M(\mathbf{y},\mathbf{y},\mathbf{y},\mathbf{y})$ across $\mathbf{w} = \mathbf{x} + \mathbf{y} \in \mathrm{span}(\mathbb{J}) \oplus \mathcal{H}_V$. |
| Proposition 4.5 (`main.tex:368–401`) | `eval_quarticTwistC1_add_C3_pos`, `pathGraph_three_joint_witness` | Proves strict positivity of $C_1 + C_3$ for nonzero $\mathbf{w}$ when $\lvert V\rvert \geq 2$, and illustrates the Section 2 and Section 4 properties on `pathGraph 3`. |

## Supporting `PaperLib` Modules

- `PaperLib.Combinatorics.SimpleGraph.RootedTreePoset` — Rooted tree ancestor partial order, zeta and Möbius matrices, $\det(Z) = 1$ via linear extension, and parent-edge incidence bijections.
- `PaperLib.Combinatorics.SimpleGraph.SteinerTree` — Existence and uniqueness of Steiner subtrees in finite trees and edge-cut characterization of `T.subtreeHull`.
- `PaperLib.Combinatorics.SimpleGraph.SteinerHypermatrix` — Order-$k$ Steiner distance hypermatrices, symmetry, nonnegativity, diagonal vanishing, tree edge-cut evaluation, and $K_2$ contraction formulas.
- `PaperLib.Combinatorics.SimpleGraph.SteinerHypermatrixSign` — `SimpleGraph.steinerHyperdet`, `SimpleGraph.SteinerHypermatrixSignAt`, `SimpleGraph.SteinerHypermatrixSignConjecture`, and the $K_2$ root-of-unity resultant formula.
- `PaperLib.LinearAlgebra.Multilinear.HypermatrixMultilinear` — Thomas's forward-difference polarization over `TauCeti.fwdDiffList`, subspace diagonal rigidity, and right congruence action on hypermatrices.
- `PaperLib.LinearAlgebra.Multilinear.Hyperdeterminant` — Contraction polynomials and symmetric hyperdeterminants via `MvPolynomial.multivariateResultant`, with $k = 2$, $n = 1$, and $n = 2$ specializations.
- `PaperLib.LinearAlgebra.Multilinear.HyperdeterminantCongruence` — Hyperdeterminant congruence scaling law (`Z.det ^ (k * (k - 1) ^ (n - 1)) * A.hyperdet`), permutation invariance, and nontrivial-kernel characterization over algebraically closed fields.
