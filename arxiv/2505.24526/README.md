# Spaces with the Maximal Projection Constant Revisited (`arXiv:2505.24526v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Spaces with the maximal projection constant revisited*
- **Author(s)**: Tomasz Kobos
- **Copyright**: Copyright © 2026 Tomasz Kobos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.24526 (`arXiv:2505.24526v2`); arXiv math.FA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

This directory contains a complete, fully verified Lean 4 formalization of Tomasz Kobos, *Spaces with the maximal projection constant revisited* (`arXiv:2505.24526v2`, `MaxProjConstRevised.tex`). Every numbered definition, remark, lemma, theorem, and corollary in the compiled source—together with all required foundational theorems on Gerzon/Welch equiangular tight frame bounds, Chalmers–Metcalf nuclear operators, and Banach–Mazur distance—is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external assumptions.

The formalization works uniformly over any scalar field `𝕜` equipped with `[RCLike 𝕜]` ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$):
- `Matrix.gerzonBound 𝕜 n` represents the Gerzon bound $d_{\mathbb{K}}(n) = \binom{n+1}{2}$ in the real case (`(RCLike.I : 𝕜) = 0`) and $d_{\mathbb{K}}(n) = n^2$ in the complex case (`(RCLike.I : 𝕜) ≠ 0`).
- `Matrix.welchMaxCoherence 𝕜 n` represents the maximal Welch coherence $\varphi_{\mathbb{K}}(n) = \sqrt{\frac{d_{\mathbb{K}}(n) - n}{n(d_{\mathbb{K}}(n) - 1)}}$ ($1/\sqrt{n+2}$ over $\mathbb{R}$ and $1/\sqrt{n+1}$ over $\mathbb{C}$).
- `konigTomczakBound 𝕜 n` represents the König–Tomczak-Jaegermann upper bound $\delta_{\mathbb{K}}(n)$ on the absolute projection constant $\lambda(X)$ (`NormedSpace.projectionConstant 𝕜 X`) of $n$-dimensional normed spaces over $\mathbb{K}$.
- `scalarSign z` represents $\operatorname{sgn}(z)$ from Section 1 (`MaxProjConstRevised.tex:152`): `1` when `z = 0`, and `star z / ‖z‖` when `z ≠ 0`, satisfying `‖scalarSign z‖ = 1` and `z * scalarSign z = (‖z‖ : 𝕜)` for all `z : 𝕜`.

Note on inner-product convention: Kobos writes $\langle x, y \rangle = \sum_{r=1}^n x_r \overline{y_r}$ (linear in the first argument, conjugate-linear in the second), which corresponds to `⟪y, x⟫_𝕜` on `EuclideanSpace 𝕜 (Fin n)` in Mathlib's conjugate-first convention.

---

## Reusable `PaperLib` Foundations

General-purpose mathematical modules in `PaperLib` (and `TauCeti`) provide the shared foundations:

| Module | Main Contents |
|---|---|
| `PaperLib/Analysis/EquiangularTightFrame/GerzonBound.lean` | Real and complex Gerzon bounds (`IsEquiangular.card_le_gerzonBound_of_lt`, `IsETF.card_le_gerzonBound`), automatic tight-frame property at Gerzon cardinality (`IsEquiangular.isETF_of_card_eq_gerzonBound`, Foucart–Rauhut Theorem 5.10), planar equilateral `(2, 3)` real ETF, and tetrahedral SIC-POVM `(2, 4)` complex ETF |
| `PaperLib/Analysis/BanachLocalTheory/ProjectionConstant.lean` & `ChalmersMetcalf.lean` | Relative and absolute projection constants (`Submodule.relativeProjectionConstant`, `NormedSpace.projectionConstant`) and Kadec–Snobar bound $\lambda(X) \le \sqrt{\dim X}$ (`ProjectionConstant.lean`), plus quotient trace invariance (`LinearMap.trace_mapQ_eq_trace_of_le_ker`), isometric embedding into $\ell_\infty(\mathbb{N})$ (`NormedSpace.toLpNatTopLinearIsometry`), Chalmers–Metcalf operator trace characterization on $\ell_\infty^N$ (`Submodule.exists_chalmersMetcalf_piLp_top`, `Submodule.norm_trace_le_relativeProjectionConstant_piLp_top`, `Submodule.re_trace_le_relativeProjectionConstant_piLp_top`), and finite-support nuclear trace bound on $\ell_\infty(\mathbb{N})$ (`Submodule.norm_trace_le_relativeProjectionConstant_lp_top_of_finset`, `ChalmersMetcalf.lean`) |
| `TauCeti/Analysis/Normed/Module/BanachMazur.lean` & `Dual/Reflexive/Basic.lean` | Multiplicative Banach–Mazur distance (`TauCeti.banachMazurDist`), triangle inequality, isometric invariance, equality-to-1 characterization, and finite-dimensional double-dual surjectivity |

---

## Paper Module Architecture

Umbrella module: `Papers/arxiv_2505_24526.lean` (`namespace Papers.arxiv_2505_24526`).

| File | Role |
|---|---|
| `Defs.lean` | `scalarSign` ($\operatorname{sgn}(0) = 1$, $z \operatorname{sgn}(z) = |z|$), `konigTomczakBound` (closed forms and strict monotonicity), `HasTightFrameConstant` (Parseval and trace identities), `IsMaximalETF`, `ExistsMaximalETF`, explicit witnesses in $\mathbb{R}^2$ and $\mathbb{C}^2$ |
| `ProjectionConstants.lean` | `mem_convexHull_balancedHull_fintype_iff`, `balancedZonotope` ($Z(x_1, \dots, x_N)$), `maxProjectionConstant` ($\lambda_{\mathbb{K}}(n)$), `maxRelProjectionConstant` ($\lambda_{\mathbb{K}}(n, N)$), `quasimaxRelProjectionConstant` ($\mu_{\mathbb{K}}(n, N)$), real-scalar bridges to `NormedSpace.maxProjConst` / `NormedSpace.maxRelProjConst`, and 1-to-1 recalls of Lemma 3.4 and Lemma 3.6 |
| `ChalmersMetcalfRemark.lean` | Remark 3.5: Banach-limit functional `exists_banachLimit_lpTop` and infinite-dimensional $\ell_\infty$ counterexample `remark_3_5_chalmersMetcalf_lp_top_counterexample` |
| `FrameBound.lean` | Bukh–Cox Frobenius trace sandwich (`coherence_bukhCox_sandwich`) and tight-frame coherence bound $\sum_{i,j} t_i t_j |\langle u_i, u_j \rangle| \le \delta_{\mathbb{K}}(n)$ across general index types, `Fin N`, `ℕ`, and uniform weights |
| `FrameBoundEquality.lean` | Equality predicate `SatisfiesFrameBoundEquality`, Theorem 1.1 equality iff characterizations (`frame_coherence_tsum_eq_konigTomczakBound_iff`, `frame_coherence_sum_eq_konigTomczakBound_iff`), uniform-weight divisibility characterization for $\mu_{\mathbb{K}}(n, N)$, and Lemma 3.3 (`eq_smul_tsum_scalarSign_of_eq`, `eq_smul_sum_scalarSign_of_eq`) |
| `MeasureFrameBound.lean` | Measure-theoretic $L^2(\mu)$ tight-frame coherence bound (`integral_frame_coherence_le_konigTomczakBound`) and support-level equality rigidity (`integral_frame_coherence_eq_konigTomczakBound_imp`) |
| `ZonotopeInclusion.lean` | Lemma 3.1 (`IsMaximalETF.eq_smul_sum_scalarSign`) and Lemma 3.2 (`IsMaximalETF.convexHull_balancedHull_subset_scaled_balancedZonotope`, `IsMaximalETF.convexHull_balancedHull_eq_scaled_balancedZonotope_iff`) |
| `VariationalFormula.lean` | Finite-dimensional Chalmers–Metcalf tight-frame bound (`relativeProjectionConstant_piLp_top_le_frame_coherence`) and compactness attainment (`exists_isMax_frame_coherence`) |
| `ProjectionBound.lean` | Variational formula for $\lambda_{\mathbb{K}}(n, N)$ (`maxRelProjectionConstant_eq_sSup_frame_coherence`) and attainment iff $d_{\mathbb{K}}(n) \le N \wedge \mathrm{ExistsMaximalETF}$ |
| `ProjectionConvergence.lean` | Convergence $\lambda_{\mathbb{K}}(n, N) \to \lambda_{\mathbb{K}}(n)$ (`tendsto_maxRelProjectionConstant`), $\lambda_{\mathbb{K}}(n) \le \delta_{\mathbb{K}}(n)$ (`maxProjectionConstant_le_konigTomczakBound`), and Auerbach compactness attainment in $\ell_\infty(\mathbb{N})$ |
| `InfiniteVariationalFormula.lean` | Countable ($N = \infty$) variational tight-frame formula for $\lambda_{\mathbb{K}}(n)$ (`maxProjectionConstant_eq_sSup_natFrameCoherenceSet`, `projectionConstant_le_sSup_natFrameCoherenceSet`, `exists_submodule_lp_top_projectionConstant_eq_sSup_natFrameCoherenceSet`) |
| `FrameDefectStability.lean` | Quantitative Bukh–Cox defect dichotomy and stability bounds (`frame_defect_bound_of_coherence`, `exists_seq_frame_small_defect`) |
| `ProjectionEquality.lean` | Quotient sphere-net compactness proof of $\lambda_{\mathbb{K}}(n) = \delta_{\mathbb{K}}(n) \iff \mathrm{ExistsMaximalETF}\ \mathbb{K}\ n$ (`maxProjectionConstant_eq_konigTomczakBound_iff`) and $\mu_{\mathbb{K}}(n, N) = \lambda_{\mathbb{K}}(n) \iff d_{\mathbb{K}}(n) \mid N$ (`quasimaxRelProjectionConstant_eq_maxProjectionConstant_iff`) |
| `StabilityHelpers.lean` | Lemma 4.1 (`sum_abs_sub_mul_le`, `tendsto_sum_sub_mul_matrix_zero`), Lemma 4.4 (`sum_norm_mul_norm_scalarSign_sub_sq_le`, `sum_norm_mul_norm_scalarSign_sub_le`), Lemma 4.5 (`sum_sq_mul_sum_sq_mul_le_two_mul`), and projective distance formula (`ciInf_norm_sub_smul_unit`, `exists_norm_eq_one_norm_sub_eq_ciInf`) |
| `SphereFrameMeasure.lean` | Empirical sphere measure `sphereFrameMeasure`, `ℓ₂`-norm convergence `tendsto_sum_norm_sub_sqrt_mul_sq_zero`, and disjoint angular neighborhoods `disjoint_closed_etf_neighborhoods` supporting Theorem 4.2 |
| `FrameStability.lean` | Theorem 4.2 (`exists_subseq_partition_of_tendsto_konigTomczakBound`): sequence-stability extraction of a maximal ETF, subsequence, and index partitions satisfying conditions (1)–(4) |
| `SignSumStability.lean` | Lemma 4.3 (`exists_subseq_tendsto_sum_norm_sub_signSum_sq_zero`): `L²`-stability of the sign-sum identity along a subsequence |
| `DualBallSandwich.lean` | `euclideanDualBall`, equivalence of intrinsic `StrongDual`, coordinate `euclideanDualBall`, and explicit norm formulations, and sufficiency (`⟸`) of Theorem 1.2 (`projectionConstant_eq_konigTomczakBound_of_strongDual_sandwich`, `projectionConstant_eq_maxProjectionConstant_of_strongDual_sandwich`) |
| `MeasureQuotientHelpers.lean` | Discrete probability measures, weak-convergence integral helpers, continuous scalar-sign cutoff `cutoffScalarSign`, and $L^2(\mu)$ quotient orthonormal trace decomposition (`exists_l2_quotient_orthonormal_trace`) |
| `MaximalSpaces.lean` | Unconditional necessity (`⟹`) of Theorem 1.2 (`strongDual_sandwich_of_projectionConstant_eq_konigTomczakBound`) via finite-$N_m$ Chalmers–Metcalf operators and Prokhorov compactness, and all three unconditional iff formulations of Theorem 1.2 |
| `NormInterpolation.lean` | `VectorSpaceNorm`, `WithNorm`, Minkowski gauge constructor `ofCompactConvexBalanced`, continuity of Banach–Mazur distance (`continuous_banachMazurDist_interp`), Lemma 5.1 (`exists_continuum_pairwise_nonisometric_interpNorm`), and dual non-isometry (`isEmpty_strongDual_linearIsometryEquiv_of_isEmpty`) |
| `ContinuumNonUniqueness.lean` | Exposure of maximal ETF vertices in the rescaled zonotope and continuum non-uniqueness half of Corollary 5.2 (`exists_continuum_pairwise_nonisometric_maxProjectionConstant`, `exists_seq_pairwise_nonisometric_maxProjectionConstant`) |
| `HexagonGeometry.lean` | Dual-ball isometry characterization, `lp ∞` sandwich realization, canonical regular hexagon vertices (`regularHexagonVertices`, `convexHull_regularHexagonVertices_eq`), and linear equivalence of planar maximal ETFs |
| `Uniqueness.lean` | Planar uniqueness, regular-hexagon unit-ball characterization, and complete iff formulations of Corollary 5.2 (`exists_unique_isometry_maxProjectionConstant_iff`, `all_isometric_maxProjectionConstant_iff`, `projectionConstant_real_two_eq_max_iff_unitBall_linear_regularHexagon`) |

---

## Source-to-Lean Correspondence Table

| Source Item (`MaxProjConstRevised.tex`, `arXiv:2505.24526v2`) | Lean Declaration(s) | Module |
|---|---|---|
| König–Tomczak-Jaegermann constant $\delta_{\mathbb{K}}(n)$ (lines 79–81) | `konigTomczakBound`, `konigTomczakBound_eq_etf_formula`, `konigTomczakBound_eq_bukhCox_formula`, `konigTomczakBound_strictMono` | `Defs.lean` |
| Variational formula `\label{formula}` (lines 102–103) & `\label{formula2}` (lines 296–297) | `maxRelProjectionConstant_eq_sSup_frame_coherence`, `maxProjectionConstant_eq_sSup_natFrameCoherenceSet`, `projectionConstant_le_sSup_natFrameCoherenceSet`, `exists_submodule_lp_top_projectionConstant_eq_sSup_natFrameCoherenceSet` | `ProjectionBound.lean`, `InfiniteVariationalFormula.lean` |
| **Theorem 1.1** (`\label{twrbound}`, lines 115–129): Tight-frame coherence bound and equality conditions | `frame_coherence_tsum_le_konigTomczakBound`, `frame_coherence_sum_le_konigTomczakBound`, `frame_coherence_tsum_eq_konigTomczakBound_iff`, `frame_coherence_sum_eq_konigTomczakBound_iff`, `frame_coherence_nat_tsum_eq_konigTomczakBound_iff` | `FrameBound.lean`, `FrameBoundEquality.lean` |
| **Theorem 1.2** (`\label{twrchar}`, lines 135–139) & `\label{normateza}` (lines 500–503): Unconditional dual-ball sandwich characterization of $\lambda(X) = \delta_{\mathbb{K}}(n)$ (`2 ≤ n`) | `strongDual_sandwich_of_projectionConstant_eq_konigTomczakBound`, `projectionConstant_eq_konigTomczakBound_iff_strongDual_sandwich`, `projectionConstant_eq_konigTomczakBound_iff_euclideanDualBall`, `projectionConstant_eq_konigTomczakBound_iff_exists_norm_eq` | `MaximalSpaces.lean` (`DualBallSandwich.lean`) |
| Sign function $\operatorname{sgn}(z)$ (line 152), tight-frame trace `\label{eqtrace}` (line 155), and Parseval `\label{eqnorma}` (line 160) | `scalarSign`, `norm_scalarSign`, `mul_scalarSign`, `eq_scalarSign_iff`, `HasTightFrameConstant.hasSum_norm_sq`, `HasTightFrameConstant.hasSum_norm_inner_sq` | `Defs.lean` |
| **Remark 2.1** (`\label{remprojconst}`, lines 287–303): monotonicity, $\lambda_{\mathbb{K}}(n, N) \to \lambda_{\mathbb{K}}(n)$, $\lambda_{\mathbb{K}}(n) = \delta_{\mathbb{K}}(n) \iff \text{ETF}$, $\lambda_{\mathbb{K}}(n, N) = \delta_{\mathbb{K}}(n) \iff d \le N$, $\mu_{\mathbb{K}}(n, N) = \lambda_{\mathbb{K}}(n) \iff d \mid N$ | `maxRelProjectionConstant_mono`, `tendsto_maxRelProjectionConstant`, `maxProjectionConstant_eq_konigTomczakBound_iff`, `maxRelProjectionConstant_eq_konigTomczakBound_iff`, `quasimaxRelProjectionConstant_eq_konigTomczakBound_iff`, `quasimaxRelProjectionConstant_eq_maxProjectionConstant_iff` | `ProjectionConstants.lean`, `ProjectionConvergence.lean`, `ProjectionEquality.lean`, `ProjectionBound.lean`, `FrameBoundEquality.lean` |
| **Lemma 3.1** (`\label{lemwj}`, lines 310–315): Maximal ETF sign-sum identity | `IsMaximalETF.eq_smul_sum_scalarSign` | `ZonotopeInclusion.lean` |
| **Lemma 3.2** (`\label{lemincl}`, lines 331–336): Zonotope inclusion $\mathrm{absconv}(w) \subseteq \frac{n}{d\delta} Z(w)$ and equality iff $(n, \mathbb{K}) = (2, \mathbb{R})$ | `IsMaximalETF.convexHull_balancedHull_subset_scaled_balancedZonotope`, `IsMaximalETF.convexHull_balancedHull_eq_scaled_balancedZonotope_iff` | `ZonotopeInclusion.lean` |
| **Lemma 3.3** (`\label{lemtiui}`, lines 413–419): Sign-weighted frame identity at equality | `eq_smul_tsum_scalarSign_of_eq`, `eq_smul_sum_scalarSign_of_eq` | `FrameBoundEquality.lean` |
| **Lemma 3.4** (`\label{lemcm}`, lines 429–434): Chalmers–Metcalf operator trace characterization on $\ell_\infty^N$ | `exists_chalmersMetcalf_piLp_top`, `norm_trace_le_relativeProjectionConstant_piLp_top`, `re_trace_le_relativeProjectionConstant_piLp_top`, `norm_trace_le_relativeProjectionConstant_lp_top_of_finset` (recalling `PaperLib.Analysis.BanachLocalTheory.ChalmersMetcalf`) | `ProjectionConstants.lean` (`ChalmersMetcalf.lean`) |
| **Remark 3.5** (`\label{remarkcounterexample}`, lines 480–486): Counterexample to Lemma 3.4 on infinite-dimensional $\ell_\infty$ | `lpTopOnes`, `lpTopOnes_span_projectionConstants`, `exists_banachLimit_lpTop`, `remark_3_5_chalmersMetcalf_lp_top_counterexample` | `ChalmersMetcalfRemark.lean` |
| **Lemma 3.6** (`\label{lemtrace}`, lines 491–494): Quotient trace identity when $V \subseteq \ker E$ | `trace_mapQ_eq_trace_of_le_ker` (recalling `LinearMap.trace_mapQ_eq_trace_of_le_ker` from `PaperLib.Analysis.BanachLocalTheory.ChalmersMetcalf`) | `ProjectionConstants.lean` (`ChalmersMetcalf.lean`) |
| **Lemma 4.1** (`\label{operatornorm}`, lines 647–654): Bilinear perturbation convergence | `sum_abs_sub_mul_le`, `tendsto_sum_sub_mul_matrix_zero` | `StabilityHelpers.lean` |
| **Theorem 4.2** (`\label{twrboundstab}`, lines 679–691): Stability of nearly extremal tight-frame sequences | `exists_subseq_partition_of_tendsto_konigTomczakBound` | `FrameStability.lean` |
| **Lemma 4.3** (`\label{lemtiuistab}`, lines 788–795): `L²`-stability of the sign-sum representation | `exists_subseq_tendsto_sum_norm_sub_signSum_sq_zero` | `SignSumStability.lean` |
| **Lemma 4.4** (`\label{stabtriangle}`, lines 895–903): Stability of the scalar triangle inequality | `sum_norm_mul_norm_scalarSign_sub_sq_le`, `sum_norm_mul_norm_scalarSign_sub_le` | `StabilityHelpers.lean` |
| **Lemma 4.5** (`\label{lemasymptotics}`, lines 935–939): Quadratic-to-linear weighted bound for arrays in $[0, 2]$ | `sum_sq_mul_sum_sq_mul_le_two_mul` | `StabilityHelpers.lean` |
| **Lemma 5.1** (`\label{lemisometric}`, lines 1133–1138): Continuum many pairwise non-isometric linearly interpolated norms | `continuous_banachMazurDist_interp`, `exists_continuum_pairwise_nonisometric_interpNorm` | `NormInterpolation.lean` |
| **Corollary 5.2** (`\label{coruniq}`, lines 1181–1184): Uniqueness iff $(n, \mathbb{K}) = (2, \mathbb{R})$, regular hexagon in $\mathbb{R}^2$, and continuum many pairwise non-isometric spaces otherwise | `exists_unique_isometry_maxProjectionConstant_iff`, `all_isometric_maxProjectionConstant_iff`, `projectionConstant_real_two_eq_max_iff_unitBall_linear_regularHexagon`, `exists_continuum_pairwise_nonisometric_maxProjectionConstant`, `exists_seq_pairwise_nonisometric_maxProjectionConstant` | `Uniqueness.lean`, `ContinuumNonUniqueness.lean` |

---

## Formalization Notes

None. Every compiled theorem, lemma, remark, and corollary in `MaxProjConstRevised.tex` (`arXiv:2505.24526v2`) is formalized with its exact hypotheses and conclusions under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

*Proof-route notes (statement-preserving)*:
- In `FrameStability.lean` (Theorem 4.2) and `SignSumStability.lean` (Lemma 4.3), the assumption that a maximal ETF exists in $\mathbb{K}^n$ is omitted from the Lean hypotheses because it is derived automatically from the convergence $\delta_m \to \delta_{\mathbb{K}}(n)$; the Lean statements are therefore strictly more general.
- In `MaximalSpaces.lean`, the necessity direction of Theorem 1.2 (`strongDual_sandwich_of_projectionConstant_eq_konigTomczakBound`) is proved directly for general (not necessarily polyhedral) $n$-dimensional normed spaces via finite-$N_m$ near-isometric embeddings into $\ell_\infty^{N_m}$, finite-dimensional Chalmers–Metcalf operators, Prokhorov weak-convergence compactness on $B_{X^*}$, and the measure-theoretic tight-frame rigidity theorem (`MeasureFrameBound.lean`), while all five Section 4 stability lemmas and Theorem 4.2 are independently proved in `StabilityHelpers.lean`, `SphereFrameMeasure.lean`, `FrameStability.lean`, and `SignSumStability.lean`.
