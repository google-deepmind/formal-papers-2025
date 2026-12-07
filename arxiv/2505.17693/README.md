# Formalization of *The Levi $q$-core and Property ($P_q$)* (`arXiv:2505.17693v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *The Levi $q$-core and Property ($P_q$)* by Gian Maria Dall'Ara, Samuele Mongodi, and John N. Treuer (`arXiv:2505.17693v1`).

## Source & Attribution

- **Title**: *The Levi $q$-core and Property ($P_q$)*
- **Author(s)**: Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer
- **Copyright**: Copyright © 2025 Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.17693 (`arXiv:2505.17693v1`); arXiv math.CV
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Reusable `PaperLib` Infrastructure

General definitions and theorems reusable across several complex variables, matrix analysis, differential geometry, and fiber-bundle topology live in `PaperLib`:

- `PaperLib.Analysis.Matrix.KyFanSum`: ascending eigenbases, sums of the $q$ smallest and $q$ largest eigenvalues of Hermitian matrices, and Ky Fan's variational minimum principle.
- `PaperLib.Analysis.SeveralComplexVariables.QSubharmonic`: continuous $q$-subharmonic functions $P_q(U)$ on open subsets of complex inner product spaces, gluing lemma, $C^2$ Levi-form and Ky Fan eigenvalue-sum criteria, and smooth radial mollification.
- `PaperLib.Analysis.SeveralComplexVariables.CompactQSubharmonic`: continuous $q$-subharmonic functions $P_q(X)$ on compact sets, closure under maxima and uniform limits, and smooth neighborhood approximation.
- `PaperLib.Analysis.SeveralComplexVariables.PropertyPq`: Catlin–Sibony Property ($P_q$), subset/degree monotonicity, $q$-subharmonic and Ky Fan eigenvalue-sum characterizations, spherical boundary witnesses, and embedded analytic-disc / bidisc obstructions.
- `PaperLib.Analysis.SeveralComplexVariables.WeakCompoundHormander` & `DbarNeumannOperator`: unweighted $L^2$ distributional $\overline{\partial}$-solvability on bounded pseudoconvex domains and the Riesz construction of the $L^2$ $\overline{\partial}$-Neumann operator $N_q$.
- `PaperLib.Analysis.SeveralComplexVariables.DbarNeumannCompactness`: the Catlin–Fu–Straube compactness criterion alongside standard-axiom base cases and non-compactness of $N_1$ on the unit bidisc in $\mathbb{C}^2$.
- `PaperLib.Geometry.Manifold.SmoothZariskiTangent`: smooth Zariski tangent spaces $T_x^{\mathrm{Zar}} S$, closedness in $TM$, agreement on embedded submanifolds, and Dall'Ara–Mongodi local submanifold envelopes.
- `PaperLib.Topology.Grassmannian.SubspaceBundle`: locally trivial $q$-Grassmannian fiber bundles $\mathrm{Gr}_q(E)$, closedness of base projection and support, induced Grassmannian loci $\mathrm{Gr}_q(\mathcal{D})$, and countable-ordinal stabilization on second-countable spaces.

## Module Architecture (`Papers/arxiv_2505_17693/`)

| Module | Contents |
| :--- | :--- |
| `GrassmannianCore.lean` | Real Grassmannian derived sets $\mathcal{F}'$, transfinite iterations $\mathcal{F}^\alpha$, Grassmannian $q$-core $\mathfrak{C}_q(\mathcal{D})$, Remark 2.1, Lemma 2.2, Remark 2.3, Lemma 2.4, Remark 2.5, decomposition `(2.1)`, and Proposition 2.6 |
| `ComplexGrassmannianCore.lean` | Complex-distribution Grassmannian $q$-core on embedded real submanifolds $M \subseteq V$, Remark 2.7, complex decomposition `(2.1)`, and complex Proposition 2.6 (`(2.2)`) |
| `CountableRegularity.lean` | Intrinsic complexified tangent bundle formulation on $\mathbb{C}TM$, Definition 3.1 (`IsCountablyQRegular`), and Theorem 3.2 |
| `CRDistributionLift.lean` | Canonical $(1,0)$-lift `liftCRDistribution` bridging ambient CR distributions on $M \subseteq V$ with complex distributions in $\mathbb{C}TM$ |
| `LeviQCore.lean` | Smooth boundary defining functions, $T^{1,0}(\partial\Omega)$, Levi null distribution $\mathcal{N}$, Levi core $\mathfrak{C}(\mathcal{N})$, Definition 2.8 (`leviQCore`), $q=1$ support identity, and ball vanishing |
| `HolomorphicDimensionPq.lean` | Proposition 2.9: compact subsets of boundary submanifolds with $\dim_{\mathbb{C}}(\mathcal{N}_p \cap \mathbb{C}T_p S) < q$ satisfy Property ($P_q$) |
| `EdwardsJensenBoundary.lean` | Appendix A Choquet envelope $\tilde{f}$, $q$-Jensen measures, Edwards' Theorem `(A.1)`, $q$-Jensen boundary $J_q(X)$ characterization of Property ($P_q$), Lemma A.7, and Lemma A.8 |
| `CountableUnionPq.lean` | Appendix A strictly $q$-subharmonic functions `(A.2)`, Sibony's Lemma A.9, distance-function Lemmas A.10–A.11, density Lemma A.12, measure restriction Proposition A.13, Straube's ball-localization lemma, and Theorem 1.4 |
| `MainTheorem.lean` | Ambient supports `leviCoreSupport` and `leviQCoreSupport`, **Theorem 1.3**, **Theorem 1.2**, **Corollary 3.3**, $\overline{\partial}$-Neumann compactness corollaries, and unit-ball witnesses in $\mathbb{C}^2$ |

## Theorem-by-Theorem Correspondence with `q_core.tex`

| Paper Item (`q_core.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1.1 (Property ($P_q$)) | `Complex.HasPropertyPq`, `Complex.hasPropertyPq_iff_sumSmallestEigenvalues` | `PropertyPq.lean` |
| Section 1 ($b\Omega$ has ($P_q$) $\Rightarrow N_q$ compact) | `Complex.isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_frontier` | `DbarNeumannCompactness.lean` |
| **Theorem 1.2** (Treuer's theorem, $q = 1$) | `Papers.arxiv_2505_17693.hasPropertyPq_one_leviCoreSupport_iff_frontier` | `MainTheorem.lean` |
| Corollary to Theorem 1.2 ($N_q$ compact for $1 \le q \le n$) | `Papers.arxiv_2505_17693.isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_one_leviCoreSupport` | `MainTheorem.lean` |
| **Theorem 1.3** (Main theorem) & $N_q$ compactness | `Papers.arxiv_2505_17693.hasPropertyPq_leviQCoreSupport_iff_frontier`, `isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_leviQCoreSupport` | `MainTheorem.lean` |
| **Theorem 1.4** (Countable union of Property ($P_q$) sets) | `Papers.arxiv_2505_17693.hasPropertyPq_of_countable_iUnion` | `CountableUnionPq.lean` |
| Remark 2.1 (Closedness of support) | `Papers.arxiv_2505_17693.isClosed_grassmannianSupport`, `Grassmannian.SubspaceBundle.isClosed_support` | `GrassmannianCore.lean`, `SubspaceBundle.lean` |
| Lemma 2.2 ($\mathrm{Gr}_q(\mathcal{D})$ closed in $\mathrm{Gr}_q(TM)$) | `Papers.arxiv_2505_17693.isClosed_tangentInducedGrassmannian`, `Grassmannian.isClosed_inducedGrassmannian` | `GrassmannianCore.lean`, `SubspaceBundle.lean` |
| Remark 2.3 (Complement of support and dimension bound) | `Papers.arxiv_2505_17693.notMem_support_tangentInducedGrassmannian_iff` | `GrassmannianCore.lean` |
| Lemma 2.4 (Transfinite derived iterations) | `Papers.arxiv_2505_17693.grassmannianDerivedIter_succ_eq_inter`, `grassmannianDerivedIter_limit_eq_iInter_inter` | `GrassmannianCore.lean` |
| Section 2 (Grassmannian $q$-core & countable-ordinal stabilization) | `Papers.arxiv_2505_17693.exists_countable_ordinal_grassmannianCore`, `grassmannianCore`, `grassmannianQCore` | `GrassmannianCore.lean` |
| Remark 2.5 ($q = 1$ comparison with distribution core) | `Papers.arxiv_2505_17693.grassmannianQCore_one_eq_inducedGrassmannian`, `support_grassmannianQCore_one_eq_distributionSupport`, `support_leviQCore_one_eq_leviCoreSupport` | `GrassmannianCore.lean`, `LeviQCore.lean` |
| Equation `(2.1)` (Transfinite support decomposition) | `Papers.arxiv_2505_17693.univ_eq_union_supportDiff_union_support_grassmannianQCore`, `complex_univ_eq_union_supportDiff_union_support_grassmannianQCore` | `GrassmannianCore.lean`, `ComplexGrassmannianCore.lean` |
| **Proposition 2.6** & Equation `(2.2)` (Local submanifold envelope) | `Papers.arxiv_2505_17693.exists_local_submanifold_finrank_inter_lt_zero`, `exists_local_submanifold_finrank_inter_lt` | `GrassmannianCore.lean` |
| Remark 2.7 (Extension to complex distributions on $\mathbb{C}TM$) | `Papers.arxiv_2505_17693.complex_exists_local_submanifold_finrank_inter_lt`, `manifoldComplex_exists_local_submanifold_finrank_inter_lt`, `support_manifoldComplexGrassmannianQCore_liftCRDistribution` | `ComplexGrassmannianCore.lean`, `CountableRegularity.lean`, `CRDistributionLift.lean` |
| Definition 2.8 (Levi $q$-core $\mathfrak{C}_q(\mathcal{N})$) | `Papers.arxiv_2505_17693.leviNullDist`, `leviQCore`, `leviQCoreSupport` | `LeviQCore.lean`, `MainTheorem.lean` |
| **Proposition 2.9** (Holomorphic dimension $< q$ implies Property ($P_q$)) | `Papers.arxiv_2505_17693.hasPropertyPq_of_isCompact_subset_submanifold_finrank_inter_lt`, `hasPropertyPq_of_isCompact_subset_embeddedSubmanifold_frontier` | `HolomorphicDimensionPq.lean` |
| Definition 3.1 (Countable $q$-regularity) | `Papers.arxiv_2505_17693.IsCountablyQRegular` | `CountableRegularity.lean` |
| **Theorem 3.2** (Countable $q$-regularity iff empty $q$-core) | `Papers.arxiv_2505_17693.isCountablyQRegular_iff_manifoldComplexGrassmannianQCore_eq_empty`, `isCountablyQRegular_liftCRDistribution_iff_complexQCore_eq_empty` | `CountableRegularity.lean`, `CRDistributionLift.lean` |
| **Corollary 3.3** (Countable $q$-regularity implies ($P_q$) and compact $N_q$) | `Papers.arxiv_2505_17693.hasPropertyPq_frontier_of_isCountablyQRegular_leviNullDist`, `hasPropertyPq_and_isCompactOperator_of_isCountablyQRegular_leviNullDist` | `MainTheorem.lean` |
| Definition A.1 ($P_q(U)$ and $P_q(X)$) | `Complex.IsQSubharmonicOn`, `Complex.IsCompactQSubharmonic` | `QSubharmonic.lean`, `CompactQSubharmonic.lean` |
| Lemma A.2 (Closure of $P_q(U)$ under maxima) | `Complex.IsQSubharmonicOn.max` | `QSubharmonic.lean` |
| Lemma A.3 (Closure of $P_q(X)$ under maxima) | `Complex.IsCompactQSubharmonic.max` | `CompactQSubharmonic.lean` |
| Lemma A.4 (Uniform closure of $P_q(X)$) | `Complex.IsCompactQSubharmonic.of_uniform_limit` | `CompactQSubharmonic.lean` |
| Lemma A.5 (Gluing Lemma) | `Complex.IsQSubharmonicOn.gluing` | `QSubharmonic.lean` |
| Lemma A.6 (Smooth approximation in $P_q(X)$) | `Complex.IsCompactQSubharmonic.exists_smooth_approx` | `CompactQSubharmonic.lean` |
| Edwards' Theorem `(A.1)` & $X = J_q(X)$ criterion | `Papers.arxiv_2505_17693.jensenEnvelope_eq_sInf_integral`, `hasPropertyPq_iff_subset_qJensenBoundary` | `EdwardsJensenBoundary.lean` |
| Lemma A.7 (Continuous Choquet envelope belongs to $P_q(X)$) | `Papers.arxiv_2505_17693.isCompactQSubharmonic_jensenEnvelope_of_continuousOn` | `EdwardsJensenBoundary.lean` |
| Lemma A.8 (Smooth $P_q$ approximation near $\mathrm{int}\, J_q(X)$) | `Papers.arxiv_2505_17693.exists_smooth_isQSubharmonicOn_near_closedBall_of_subset_interior_qJensenBoundary` | `EdwardsJensenBoundary.lean` |
| Equation `(A.2)` (Strictly $q$-subharmonic functions $SP_q(U)$) | `Papers.arxiv_2505_17693.IsStrictlyQSubharmonicOn` | `CountableUnionPq.lean` |
| Lemma A.9 (Sibony's vanishing of $q$-Jensen measures on $\mathrm{int}\, J_q(X)$) | `Papers.arxiv_2505_17693.measure_interior_qJensenBoundary_eq_zero` | `CountableUnionPq.lean` |
| Lemma A.10 (Distance to $F = X \setminus \mathrm{int}\, J_q(X)$ belongs to $P_q(X)$) | `Papers.arxiv_2505_17693.isCompactQSubharmonic_infDist`, `exists_isQSubharmonicOn_approx_infDist` | `CountableUnionPq.lean` |
| Lemma A.11 (Extension of positive $P_q$ functions from a neighborhood of $F$) | `Papers.arxiv_2505_17693.exists_isQSubharmonicOn_eqOn_nhd_of_pos` | `CountableUnionPq.lean` |
| Lemma A.12 (Density of $P_q(X)|_F$ in $P_q(F)$) | `Papers.arxiv_2505_17693.exists_isCompactQSubharmonic_norm_sub_lt_on_diff` | `CountableUnionPq.lean` |
| **Proposition A.13** (Restriction of $q$-Jensen measures to $F$) | `Papers.arxiv_2505_17693.isQJensenMeasure_of_notMem_interior` | `CountableUnionPq.lean` |
| Straube's Ball Localization (Appendix A, Straube 2010 Lemma 4.12) | `Papers.arxiv_2505_17693.ball_inter_subset_qJensenBoundary_of_closedBall` | `CountableUnionPq.lean` |

## Formalization Notes

None. All compiled theorems, propositions, lemmas, and corollaries of `arXiv:2505.17693v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and hold under the paper's standing hypotheses. (For reference on two minor presentation details in Appendix A of `q_core.tex`: the proof of Lemma A.8 establishes the slightly stronger closed-ball bound on $\overline{\mathbb{B}(p, r)} \cap U_m$ used in Lemma A.9, formalized as `exists_smooth_isQSubharmonicOn_near_closedBall_of_subset_interior_qJensenBoundary`; and Lemma A.11 is formalized in `exists_isQSubharmonicOn_eqOn_nhd_of_pos` for every compact set $X$ without assuming $F = X \setminus \mathrm{int}\, J_q(X)$ is nonempty.)
