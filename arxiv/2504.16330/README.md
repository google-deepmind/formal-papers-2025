# Rank-One Convexification for Quadratic Optimization Problems with Step Function Penalties

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **`arXiv:2504.16330v1`** inside
`namespace Papers.arxiv_2504_16330`.

## Formalization Notes

The notes below record three minor statement clarifications encountered while formalizing
*Rank-one convexification for quadratic optimization problems with step function penalties*
(`arXiv:2504.16330v1`, `main.tex`). Each item pairs the repaired
theorem proved in `namespace Papers.arxiv_2504_16330` with a compiling `Fin 2` counterexample to
the literal unadjusted phrasing.

---

### 1. Sign Swap for $\bm{d} \le \bm{0}$ in Proposition 4(a) and Proposition 13

- **Source location**: `arXiv:2504.16330v1`, Section 4, Proposition 4(a) (`main.tex` lines 498–501),
  repeated in Appendix A, Proposition 13 (`main.tex` lines 1321–1325).
- **Note**: Part (a) writes that if $\bm{d} \ge \bm{0}$ "(equivalently, if $\bm{d} \le \bm{0}$)",
  then $\mathrm{cl\,conv}(\mathcal{X}_{\bm{d}}^-)$ is given by
  $$t \ge \frac{(\bm{d}^\top \bm{x})_+^2}{\min\{1, \sum_{i \in \mathrm{supp}(\bm{d})} z_i\}} + (\bm{d}^\top \bm{x})_-^2, \qquad \bm{z} \in [0, 1]^n.$$
  Because $\mathcal{X}_{\bm{d}}^- = \mathcal{X}_{-\bm{d}}^-$ while
  $((-\bm{d})^\top \bm{x})_+ = -(\bm{d}^\top \bm{x})_-$ and
  $((-\bm{d})^\top \bm{x})_- = -(\bm{d}^\top \bm{x})_+$, passing from $\bm{d} \ge \bm{0}$ to
  $\bm{d} \le \bm{0}$ swaps the roles of $(\bm{d}^\top \bm{x})_+$ and $(\bm{d}^\top \bm{x})_-$:
  when $\bm{d} \le \bm{0}$, the perspective denominator
  $\min\{1, \sum_{i \in \mathrm{supp}(\bm{d})} z_i\}$ divides $(\bm{d}^\top \bm{x})_-^2$ rather than
  $(\bm{d}^\top \bm{x})_+^2$.
- **Lean formalization (`Papers/arxiv_2504_16330/OneSidedHull.lean`)**:
  - Repaired characterization for $\bm{d} \le \bm{0}$:
    `Papers.arxiv_2504_16330.closure_convexHull_oneSidedRankOneSet_of_nonpos`.
  - Counterexamples on `Fin 2` with strictly negative $\bm{d} = (-1, -1)$:
    `Papers.arxiv_2504_16330.oneSidedRankOneSet_nonpos_counterexample` (binary point in
    $\mathcal{X}_{\bm{d}}^-$ outside the unswapped formula) and
    `Papers.arxiv_2504_16330.oneSidedRankOneHullSet_nonpos_interior_counterexample` (strictly
    interior fractional point $\bm{z} = (1/4, 1/4)$ with positive support sum $1/2$ satisfying the
    unswapped inequality yet lying outside $\mathrm{cl\,conv}(\mathcal{X}_{\bm{d}}^-)$).

---

### 2. Explicit Symmetry of $\bm{X}$ in Proposition 5(b)

- **Source location**: `arXiv:2504.16330v1`, Section 5, Proposition 5(b) (`main.tex` line 597).
- **Note**: Part (b) quantifies over $(\bm{x}, \bm{X}, \bm{z}) \in \mathbb{R}^{2n + n^2}$ and states
  that $(\bm{x}, \bm{X}, \bm{z}) \in \mathrm{cl\,conv}(\bar{\mathcal{X}})$ if and only if
  $(\bm{x}, \bm{z}, \langle \bm{Q}, \bm{X} \rangle) \in \mathrm{cl\,conv}(\mathcal{X}_{\bm{Q}})$
  for every $\bm{Q} \in \mathcal{S}_+^n$. Every $(\bm{x}, \bm{X}, \bm{z}) \in \bar{\mathcal{X}}$
  satisfies $\bm{X} - \bm{x}\bm{x}^\top \in \mathcal{S}_+^n$ (`main.tex` lines 152, 180), so $\bm{X}$
  is symmetric throughout $\mathrm{cl\,conv}(\bar{\mathcal{X}})$. On the full matrix space
  $\mathbb{R}^{n \times n}$, however, any nonzero skew-symmetric matrix $\bm{X}$ satisfies
  $\langle \bm{Q}, \bm{X} \rangle = 0$ for all symmetric $\bm{Q} \in \mathcal{S}_+^n$, so
  $(\bm{0}, \bm{0}, \langle \bm{Q}, \bm{X} \rangle) = (\bm{0}, \bm{0}, 0) \in \mathcal{X}_{\bm{Q}}$
  even though $(\bm{0}, \bm{X}, \bm{0}) \notin \mathrm{cl\,conv}(\bar{\mathcal{X}})$.
- **Lean formalization (`Papers/arxiv_2504_16330/ExtendedFormulation.lean`)**:
  - Repaired characterization with `X.IsSymm`:
    `Papers.arxiv_2504_16330.mem_closure_convexHull_extendedSet_iff`.
  - Skew-symmetric `Fin 2` counterexample:
    `Papers.arxiv_2504_16330.connection_part_b_nonsymm_counterexample`.

---

### 3. Ambient $\bm{X} \succeq \bm{x}\bm{x}^\top$ Condition in Corollary 2

- **Source location**: `arXiv:2504.16330v1`, Section 5, Corollary 2 (`main.tex` lines 707–720).
- **Note**: Following Proposition 7 (`main.tex` lines 664–678), which pairs
  the copositive inequalities with $\bm{X} \succeq \bm{x}\bm{x}^\top$, the final sentence of
  Corollary 2 states: "Moreover, constraints (12) are equivalent to imposing the
  copositive inequalities for all sets $S \subseteq [n]$." This equivalence requires retaining the
  ambient constraint $\bm{X} \succeq \bm{x}\bm{x}^\top$: in Proposition 7's proof (`main.tex`
  line 698), the unit-corner condition
  $\begin{pmatrix} 1 & -\bm{x}_S^\top \\ -\bm{x}_S & \bm{X}_S \end{pmatrix} \in \mathcal{C}_+^{|S|+1}$
  is omitted from the copositive system specifically because it is implied by
  $\bm{X} \succeq \bm{x}\bm{x}^\top$. When $\sum_{i \in S} z_i > 1$, the principal-submatrix
  copositive constraints alone do not enforce $\langle \bm{d}\bm{d}^\top, \bm{X} \rangle \ge (\bm{d}^\top \bm{x})^2$.
- **Lean formalization (`Papers/arxiv_2504_16330/ExtendedFormulation.lean`)**:
  - Equivalence under `(X - Matrix.vecMulVec x x).PosSemidef`:
    `Papers.arxiv_2504_16330.forall_nonneg_mem_closure_convexHull_rankOneSet_iff_submatrix_copositive`.
  - Counterexample on `Fin 2` (`x = z = d = (1, 1)`, `X = I_2 \succ 0`):
    `Papers.arxiv_2504_16330.validXSupport_without_psd_counterexample`.

## Source & Attribution

- **Title**: *Rank-one convexification for quadratic optimization problems with step function penalties*
- **Author(s)**: Soobin Choi, Valentina Cepeda, Andres Gomez, Shaoning Han
- **Copyright**: Copyright © 2025 Soobin Choi, Valentina Cepeda, Andres Gomez, Shaoning Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16330 (`arXiv:2504.16330v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, theorems, corollaries, and analytical remarks in
Sections 1–6 and Appendices A–B of `arXiv:2504.16330v1` (`main.tex`)
are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external megatheorem axioms.

Section 7 (*Computational Results*) reports empirical Gurobi and Mosek solver benchmarks on
synthetic and UCI datasets and contains no mathematical propositions or theorems; Section 8
(*Conclusion*) is concluding prose. Three minor statement clarifications (each paired with a
compiling `Fin 2` counterexample and amended statement) are documented in
`## Formalization Notes`.

## Shared Mathematical Carriers

To ensure interoperability across optimization and linear-algebra formalizations, the paper's
results are stated on canonical shared carriers:

- **Frobenius inner product and norm on real matrices**: `TauCeti.Analysis.Matrix.Frobenius`
  (`⟪Q, X⟫_ℝ`) and `PaperLib.Optimization.Conic.SymmFrobenius` (`Matrix.SymmFrobenius`, Fejér
  trace duality).
- **Proper cones, PSD cones, copositive/completely positive cones, and Ping–Yuan Schur complements**:
  `PaperLib.Optimization.Conic.ProperCone`,
  `PaperLib.Optimization.Conic.SemidefiniteCone`,
  `PaperLib.Optimization.StandardQuadratic.Basic` (`Matrix.IsCopositive`),
  `PaperLib.Optimization.Conic.CopositiveCone` (`Matrix.IsSymmCopositive`,
  `ProperCone.copositiveCone`, `ProperCone.completelyPositiveCone`), and
  `PaperLib.Optimization.Conic.CopositiveSchur` (`Matrix.borderBlock`,
  `Matrix.isSymmCopositive_borderBlock_iff`, `Matrix.isSymmCopositive_borderBlock_min_one_iff`).
- **Euclidean feature spaces and Moore–Penrose pseudoinverses**: `EuclideanSpace ℝ p`
  (`WithLp 2 (p → ℝ)`) and `TauCeti.Analysis.InnerProductSpace.MoorePenrose`
  (`LinearMap.moorePenroseInverse`).

## Section-to-Module Mapping

| Source (`arXiv:2504.16330v1`) | Lean Module | Key Declarations (`Papers.arxiv_2504_16330`) |
|:--- |:--- |:--- |
| Section 1 (Problem (1), Equations (2)–(5)) | `Defs.lean`, `ExtendedFormulation.lean` | `SignIndicator`, `OneSidedSignIndicator`, `epigraphSet`, `oneSidedEpigraphSet`, `extendedSet`, `signIndicator_iff_bigM`, `isLeast_twoSidedObj_stepPenalty`, `iInf_epigraphHull_eq_iInf_twoSided`, `iInf_extendedHull_eq_iInf_twoSided`, `exists_mem_closure_convexHull_extendedSet_of_quad_constraints` |
| Section 2.1 (Equations (7)–(11)) | `SVMFormulation.lean` | `svmZeroOneObj`, `svmHingeObj`, `SvmBigMFeasible`, `SvmBigMRelaxFeasible`, `SvmBigMCardFeasible`, `isLeast_svmBigM_z_eq_zeroOne`, `iInf_svmBigM_eq_iInf_svmZeroOne`, `svmBigMRelax_zero_weight_feasible`, `tendsto_svmBigMRelax_zero_weight_obj`, `isLeast_svmBigMRelax_z_eq_hinge` |
| Section 2.2 (Equations (12)–(13)) | `SVMFormulation.lean` | `svmDesignMatrix`, `svmDesignLin`, `svmPseudoInv`, `svmPseudoGram`, `norm_sq_svmPseudoInv_svmDesignLin_le`, `SvmExtendedZeroOneFeasible`, `svmExtendedZeroOneObj`, `iInf_svmExtendedZeroOne_eq_iInf_svmZeroOne` |
| Section 3 (Proposition 1, extended reformulation, pure sign-indicator hull) | `Defs.lean`, `IndicatorHull.lean` | `mem_epigraphSet_iff_extendedReformulation`, `closure_convexHull_indicatorOneSet`, `closure_convexHull_indicatorRankOneSet`, `closure_convexHull_signIndicatorSet` |
| Section 4, Propositions 2–3, Theorem 1, Remarks 1–2 | `Defs.lean`, `RankOneHull.lean` | `rankOneSet`, `rankOneRelaxPos`, `rankOneHullSet`, `rankOneSet_subset_rankOneRelaxPos`, `mem_rankOneRelaxPos_iff_socp`, `closure_convexHull_rankOneSet_of_pos`, `closure_convexHull_rankOneSet`, `closure_convexHull_rankOneSet_dim_one`, `mem_rankOneSet_iff_extendedReformulation` |
| Section 4, Proposition 4 & Appendix A, Proposition 13 | `OneSidedHull.lean` | `oneSidedRankOneSet`, `oneSidedRankOneHullSet`, `oneSidedRankOneTrivialHullSet`, `closure_convexHull_oneSidedRankOneSet_of_nonneg`, `closure_convexHull_oneSidedRankOneSet_of_nonpos`, `oneSidedRankOneSet_nonpos_counterexample`, `oneSidedRankOneHullSet_nonpos_interior_counterexample`, `closure_convexHull_oneSidedRankOneSet_of_mixed_sign` |
| Section 5, Proposition 5, Corollary 1, Propositions 6–7, Corollary 2 | `ExtendedFormulation.lean` | `mem_convexHull_epigraphSet_iff`, `mem_closure_convexHull_extendedSet_iff`, `connection_part_b_nonsymm_counterexample`, `mem_closure_convexHull_rankOneSet_of_mem_extendedSet`, `valid_conic_quadratic_of_nonneg`, `posSemidef_and_forall_nonneg_rankOne_iff_copositive`, `valid_submatrix_copositive_of_mem_extendedSet`, `forall_nonneg_mem_closure_convexHull_rankOneSet_iff_submatrix_copositive`, `validXSupport_without_psd_counterexample` |
| Appendix B, Proposition 14 | `SdpExactness.lean` | `psdSubmatrixCone`, `nonnegBorderCone`, `copositivePsdSubmatrixCone`, `psdAddNonnegBorderCone`, `copositivePsdSubmatrixCone_eq_psdAddNonnegBorderCone`, `sdp_exactness`, `isCopositive_borderBlock_neg_iff_exists_ge_posSemidef` |
| Section 5, Propositions 8–9, Remark 3 | `ExtendedFormulation.lean` | `copositive_constraints_iff_sdp_system`, `valid_sdp_system_of_mem_extendedSet`, `valid_sdp_system_of_mem_closure_convexHull_extendedSet`, `oneSided_submatrix_copositive_iff_sdp`, `valid_oneSided_submatrix_copositive`, `valid_oneSided_submatrix_sdp`, `posSemidef_borderBlock_neg_iff`, `indicatorExtendedSet_submatrix_psd` |
| Section 6.1–6.2, Propositions 10–11 | `SVMFormulation.lean` | `svmResidualMatrix`, `SvmConicRelaxFeasible`, `SvmConicCardRelaxFeasible`, `convex_svmConicRelaxFeasible`, `svmBigM_to_svmConicRelax`, `iInf_svmConicRelax_le_iInf_svmBigM`, `convex_svmConicCardRelaxFeasible`, `svmBigMCard_to_svmConicCardRelax`, `svmDecompObj`, `valid_svmDecomp_bound`, `svmDecompObj_le_svmConicRelaxObj`, `iInf_svmConicRelax_ge_iInf_svmDecomp` |
| Section 6.3, Proposition 12 | `LossFunction.lean`, `SVMFormulation.lean` | `svmLossObj`, `svmLoss`, `svmLossFormula`, `svmLossMinimizer`, `exists_minimizer_svmLoss`, `isLeast_svmLossObj_image`, `svmLoss_eq_svmLossFormula`, `continuous_svmLossFormula`, `svmLossFormula_monotone`, `not_convexOn_svmLossFormula`, `iInf_singleton_svmDecompObj_eq_sum_svmLossFormula`, `svm_nonvacuity_witness` |
