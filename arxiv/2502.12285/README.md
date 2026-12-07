# Formalization of arXiv:2502.12285v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of:

> Thi Lan Dinh, G. S. Matthijs Jansen, and D. Russell Luke,
> *Cyclic Relaxed Douglas-Rachford Splitting for Inconsistent Nonconvex Feasibility*,
> `arXiv:2502.12285v1` (`main.tex`).

Umbrella module: `Papers.arxiv_2502_12285` (`Papers/arxiv_2502_12285.lean`).

---

## Formalization Notes

The following statement boundary and domain discrepancies in `main.tex`
(`arXiv:2502.12285v1`, *Cyclic Relaxed Douglas-Rachford Splitting for Inconsistent Nonconvex
Feasibility*, Thi Lan Dinh, G. S. Matthijs Jansen, and D. Russell Luke) are documented below with
(1) exact source location, (2) mathematical explanation, (3) compiling Lean 4 counterexample
satisfying all remaining hypotheses of the source statement, and (4) sharp amended theorem(s).

---

### 1. Division by $1 - \varepsilon_2$ at $\varepsilon_2 = 1$ in composite affine approximation formulas (`arXiv:2502.12285v1`, Section 3.2, Lemmas 5, 6, and 7, and Theorem 2, lines 924–1030, 1189–1241)

1. **Source location** (`arXiv:2502.12285v1`, `main.tex`, Section 3.2):
   - Lemma 5, displayed composite affine operator definition on line 929;
   - Lemma 6, recursive composite affine operator formula on line 965;
   - Lemma 7, recursive composite affine operator definition on line 1016;
   - Theorem 2, recursive composite affine projector formula on line 1234.
2. **Mathematical explanation**: Lemma 5 assumes only $\varepsilon_1 > 0$ and $\varepsilon_2 > 0$, and defines the composite affine operator
   $$\Phi_{1,2}(x) := (1 - \varepsilon_2)\,\Phi_1\!\left(\frac{1}{1 - \varepsilon_2}\Phi_2(x)\right)$$
   (line 929; the proof step on line 948 inserts $(1 - \varepsilon_2)\frac{1}{1 - \varepsilon_2} = 1$). At $\varepsilon_2 = 1 > 0$, $1 - \varepsilon_2 = 0$, so the quotient $\frac{1}{1 - \varepsilon_2}$ is undefined in $\mathbb{R}$, and for every real value $q \in \mathbb{R}$ substituted for that quotient the outer scalar factor $1 - \varepsilon_2 = 0$ forces $(1 - \varepsilon_2)\,\Phi_1(q\,\Phi_2(x)) = 0$. Explicitly, on $\mathbb{E} = \mathbb{R}$ (`EuclideanSpace ℝ (Fin 1)`) with $\Phi_1(x) = 2x$, $\Phi_2(x) = 5$, $T_1(x) = \{\Phi_1(x)\}$, $T_2(x) = \{\Phi_2(x)\}$, $U_1 = U_2 = \mathbb{E}$, $\varepsilon_1 = 1/2 > 0$, and $\varepsilon_2 = 1 > 0$, all hypotheses of Lemma 5 hold, yet $(T_1 \circ T_2)(0) = \{10\}$, $(1 - 1)\,\Phi_1(q\,\Phi_2(0)) = 0$ for every $q \in \mathbb{R}$, and $\varepsilon_{1,2} = \frac{1}{2} + 1 \cdot \sup_{|w| \le 1} |2w| = \frac{5}{2} < 10 = \|10 - 0\|$. Excluding $\varepsilon_2 = 1$ ($\varepsilon_i \neq 1$ for $i \ge 2$, where $\Phi_{1,2}(x) = \Phi_1(\Phi_2(x)) - \varepsilon_2 \Phi_1(0)$) repairs Lemma 5 and its inductive callers.
3. **Compiling Lean counterexample** (`Papers/arxiv_2502_12285/AffineApprox.lean`):
   - `Papers.arxiv_2502_12285.not_composition_affine_two_at_eps_two_eq_one`
4. **Sharp amended theorems** (`Papers/arxiv_2502_12285/AffineApprox.lean`, `Papers/arxiv_2502_12285/Shadows.lean`):
   - `Papers.arxiv_2502_12285.compAffineApprox_apply_of_ne_one`
   - `Papers.arxiv_2502_12285.isPointwiseApproximatedBy_setComp_affine`
   - `Papers.arxiv_2502_12285.isPointwiseApproximatedBy_chainAffineApprox`
   - `Papers.arxiv_2502_12285.isPointwiseApproximatedBy_prefixAffineApprox`
   - `Papers.arxiv_2502_12285.isPointwiseApproximatedBy_chainComp_affine`
   - `Papers.arxiv_2502_12285.image_metricProjSet_fixSet_subset_approxFixSet_extCyclicProjOp`
   - `Papers.arxiv_2502_12285.shadow_fixSet_subset_approxFixSet_of_linearTangentCone`
   - `Papers.arxiv_2502_12285.shadow_fixSet_subset_approxFixSet_of_ne_top`

---

### 2. Improper full-space tangent cone $\mathcal{T}_S(\bar x) = \mathbb{E}$ yielding $k = 0 \ngtr 0$ in Proposition 2 (`arXiv:2502.12285v1`, Section 3.2, Proposition 2, lines 1159–1183)

1. **Source location** (`arXiv:2502.12285v1`, `main.tex`, Section 3.2):
   - Proposition 2 and its Shapiro$^+$ matrix constant formula (lines 1159–1183), compared with the Shapiro$^+$ definition in Section 2 (lines 535–539).
2. **Mathematical explanation**: The Section 2 definition of the Shapiro$^+$ property (line 536) requires a strictly positive constant $k > 0$. Proposition 2 states that whenever $\mathcal{T}_S(\bar x)$ is a linear subspace of $\mathbb{E}$ (dimension $n$), writing $\mathcal{T}_S(\bar x) = \{x \in \mathbb{E} \mid \mathcal{A} x = 0\}$ for a full-row-rank $r \times n$ matrix $\mathcal{A}$ ($r \le n$) gives the Shapiro$^+$ property at $\bar x$ with constant $k = \|\mathcal{A}^\top (\mathcal{A}\mathcal{A}^\top)^{-1}\mathcal{A}\|$. When $S = \mathbb{E}$ (or $\bar x \in \mathrm{int}\, S$), $\mathcal{T}_S(\bar x) = \mathbb{E}$ has codimension $r = 0$, so every full-row-rank matrix $\mathcal{A}$ characterizing $\mathcal{T}_S(\bar x)$ is $0 \times n$, the orthogonal complement projector $\mathcal{A}^\top (\mathcal{A}\mathcal{A}^\top)^{-1}\mathcal{A}$ is the zero operator, and $k = 0 \ngtr 0$, violating `HasShapiroPlusAt`. For every proper linear subspace $K \neq \mathbb{E}$ ($1 \le r$), $\mathcal{A}^\top (\mathcal{A}\mathcal{A}^\top)^{-1}\mathcal{A}$ is the nonzero orthogonal projection onto $K^\perp$ and $k = 1 > 0$. (Note: Theorem 2 and Remark 6 hold unconditionally for all linear tangent subspaces $K_i$, including $K_i = \mathbb{E}$ where $k_i = 0$.)
3. **Compiling Lean counterexample** (`Papers/arxiv_2502_12285/AffineApprox.lean`):
   - `Papers.arxiv_2502_12285.not_hasShapiroPlusAt_shapiroMatrixConst_of_eq_top`
4. **Sharp amended theorems** (`Papers/arxiv_2502_12285/AffineApprox.lean`):
   - `Papers.arxiv_2502_12285.one_le_iff_ne_top_of_isFullRowRankMatrix`
   - `Papers.arxiv_2502_12285.shapiroMatrixConst_eq_one_of_ne_top`
   - `Papers.arxiv_2502_12285.hasShapiroPlusOn_univ_of_posTangentConeAt_eq_submodule`
   - `Papers.arxiv_2502_12285.hasShapiroPlusAt_of_posTangentConeAt_eq_submodule`

---

### 3. Omitted $\varepsilon_{U_j} \in [0, 1)$ bound in two-set and cyclic relaxed DR almost firm nonexpansiveness (`arXiv:2502.12285v1`, Section 4, Assumption 1 and Proposition 3, lines 1280–1321)

1. **Source location** (`arXiv:2502.12285v1`, `main.tex`, Section 4):
   - Assumption 1 (lines 1280–1292) and Proposition 3 (lines 1297–1321).
2. **Mathematical explanation**: Proposition 3 assumes $\lambda \in [0, 1]$ and Assumption 1 without bounding $\varepsilon_{U_j} \in [0, 1)$, whereas its proof (lines 1352–1369) invokes Lemma 3(ii), which explicitly requires $\varepsilon_{U_j} \in [0, 1)$. For any $\varepsilon_{U_j} \ge 1$ (for instance $\varepsilon_{U_j} = 2$), Cauchy–Schwarz gives $\langle v - (y' - y), y - x \rangle \le \|v - (y' - y)\|\|y - x\| \le 2\|v - (y' - y)\|\|y - x\|$ globally for *every* subset of $\mathbb{E}$. In particular, on $\mathbb{E} = \mathbb{R}$ (`EuclideanSpace ℝ (Fin 1)`) with $A_1 = \{0\}$, $A_2 = \{-1, 1\}$, $U_1 = U_2 = \mathbb{E}$ ($\Lambda_1 = \Lambda_2 = \mathbb{E}$), $\varepsilon_{U_1} = \varepsilon_{U_2} = 2$, and $\lambda = 0$, all clauses (a)–(d) of Assumption 1 hold, yet $T_{1,2}(0) = P_{A_2}(0) = \{-1, 1\}$ has two distinct values at $y = 0 \in \Lambda_2$, violating $\|x^+ - y^+\|^2 \le (1 + \varepsilon_{1,2})\|0 - 0\|^2 - \|x^+ - y^+\|^2$ for $x^+ = 1, y^+ = -1$ ($4 \le -4$). Requiring $\varepsilon_{U_j} \in [0, 1)$ for all $j$ restores Lemma 3(ii) and Proposition 3.
3. **Compiling Lean counterexample** (`Papers/arxiv_2502_12285/CyclicConvergence.lean`):
   - `Papers.arxiv_2502_12285.not_relaxedDROp_almostAlphaFNE_at_eps_two`
4. **Sharp amended theorems** (`Papers/arxiv_2502_12285/CyclicConvergence.lean`):
   - `Papers.arxiv_2502_12285.relaxedDROp_isPointwiseAlmostAlphaFNEWith`
   - `Papers.arxiv_2502_12285.cyclicRelaxedDROp_isPointwiseAlmostAlphaFNEWith`

---

### 4. Non-strict endpoint inequalities on $\kappa$ in the linear contraction gauge rate characterization (`arXiv:2502.12285v1`, Section 4, lines 1493–1496)

1. **Source location** (`arXiv:2502.12285v1`, `main.tex`, Section 4, linear contraction gauge rate characterization on lines 1493–1496).
2. **Mathematical explanation**: The linear contraction gauge rate characterization states
   $$0 < \gamma \equiv \sqrt{1 + \epsilon - \frac{1 - \alpha}{\alpha \kappa^2}} < 1 \quad\iff\quad \sqrt{\frac{1 - \alpha}{\alpha(1 + \epsilon)}} \le \kappa \le \sqrt{\frac{1 - \alpha}{\alpha \epsilon}}.$$
   For $\alpha \in (0, 1)$ and $\epsilon > 0$, substituting the lower endpoint $\kappa = \sqrt{\frac{1 - \alpha}{\alpha(1 + \epsilon)}}$ yields $\gamma = 0 \notin (0, 1)$, and substituting the upper endpoint $\kappa = \sqrt{\frac{1 - \alpha}{\alpha \epsilon}}$ yields $\gamma = 1 \notin (0, 1)$. Strict inequalities $\sqrt{\frac{1 - \alpha}{\alpha(1 + \epsilon)}} < \kappa < \sqrt{\frac{1 - \alpha}{\alpha \epsilon}}$ are both necessary and sufficient for $\gamma \in (0, 1)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2502_12285/GaugeConvergence.lean`):
   - `Papers.arxiv_2502_12285.not_theta_linear_rate_mem_Ioo_of_eq_endpoints`
4. **Sharp amended theorems** (`Papers/arxiv_2502_12285/GaugeConvergence.lean`):
   - `Papers.arxiv_2502_12285.thetaGauge_linear_rate_lt_one_iff`
   - `Papers.arxiv_2502_12285.thetaGauge_linear_rate_mem_Ioo_iff`

---

### 5. Closedness of $\mathrm{Fix}\, T \cap \Lambda$ in local gauge and R-linear convergence (`arXiv:2502.12285v1`, Section 4, Proposition 4, Corollary 2, and Theorem 3, lines 1507–1645)

1. **Source location** (`arXiv:2502.12285v1`, `main.tex`, Section 4):
   - Proposition 4 (lines 1507–1539);
   - Corollary 2 (lines 1557–1571);
   - Theorem 3 (lines 1592–1645).
2. **Mathematical explanation**: Proposition 4 assumes $\mathrm{Fix}\, T$ is nonempty and closed and $T : \Lambda \rightrightarrows \Lambda$ without assuming $\mathrm{Fix}\, T \cap \Lambda$ is closed, then asserts convergence to a limit $\bar x \in \mathrm{Fix}\, T \cap \Lambda$. On $\mathbb{E} = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $T(x_0, x_1) = \{(x_0, x_1 / 2)\}$ and $\Lambda = \{(x_0, 0) \mid x_0 > 0\} \cup \{(0, x_1) \mid x_1 > 0\}$, $T(\Lambda) \subseteq \Lambda$, $\mathrm{Fix}\, T = \{x \mid x_1 = 0\}$ is nonempty and closed, $\mathrm{Fix}\, T \cap \Lambda = \{(x_0, 0) \mid x_0 > 0\}$ is nonempty, $T$ is globally $(1/2)$-firmly nonexpansive ($\bar\epsilon = 0$), and $\mathrm{dist}(x, \mathrm{Fix}\, T \cap \Lambda) \le 2\,\mathrm{dist}(x, T(x))$ for all $x \in \Lambda$. Yet for every neighborhood $V$ of $\mathrm{Fix}\, T$ and every $\delta > 0$, the Fejér monotone orbit $x^{(k)} = (0, \eta 2^{-k}) \in V \cap \Lambda$ ($\eta = \min(r/2, \delta/2)$) satisfies $\mathrm{dist}(x^{(0)}, \mathrm{Fix}\, T \cap \Lambda) = \eta < \delta$ and converges to $(0, 0) \notin \mathrm{Fix}\, T \cap \Lambda$. Requiring `IsClosed (fixSet T ∩ Λ)` repairs Proposition 4, Corollary 2, and Theorem 3.
3. **Compiling Lean counterexample** (`Papers/arxiv_2502_12285/GaugeConvergence.lean`):
   - `Papers.arxiv_2502_12285.not_metric_subreg_convergence_of_not_isClosed_fixSet_inter`
4. **Sharp amended theorems** (`Papers/arxiv_2502_12285/GaugeConvergence.lean`, `Papers/arxiv_2502_12285/CyclicConvergence.lean`):
   - `Papers.arxiv_2502_12285.exists_nhdsSet_tendsto_of_sublinearTheta`
   - `Papers.arxiv_2502_12285.exists_nhdsSet_tendsto_of_hasSublinearThetaCond`
   - `Papers.arxiv_2502_12285.exists_nhdsSet_tendsto_of_summableTheta`
   - `Papers.arxiv_2502_12285.exists_nhdsSet_rLinear_convergence_of_eps`
   - `Papers.arxiv_2502_12285.exists_nhdsSet_rLinear_convergence`
   - `Papers.arxiv_2502_12285.exists_nhdsSet_fixSet_rLinear_convergence`
   - `Papers.arxiv_2502_12285.cyclicRelaxedDROp_tendsto_of_sublinearTheta`
   - `Papers.arxiv_2502_12285.cyclicRelaxedDROp_tendsto_of_summableTheta`
   - `Papers.arxiv_2502_12285.cyclicRelaxedDROp_rLinear_convergence`

## Source & Attribution

- **Title**: *Cyclic Relaxed Douglas-Rachford Splitting for Inconsistent Nonconvex Feasibility*
- **Author(s)**: Thi Lan Dinh, G. S. Matthijs Jansen, D. Russell Luke
- **Copyright**: Copyright © 2025 Thi Lan Dinh, G. S. Matthijs Jansen, D. Russell Luke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.12285 (`arXiv:2502.12285v1`, submitted 2025-02-17); DOI: https://doi.org/10.1007/s10957-026-02996-2; *Journal of Optimization Theory and Applications* (Springer)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2502.12285v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Prerequisites & Shared Carriers

All paper definitions and theorems live inside `namespace Papers.arxiv_2502_12285` and are stated directly on canonical `Mathlib` and `PaperLib` variational and metric carriers:

- **Mathlib**: real inner product spaces (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`), finite-dimensional Euclidean spaces (`EuclideanSpace ℝ (Fin n)`), orthogonal projections (`Submodule.starProjection`), affine subspaces and affine maps (`AffineSubspace ℝ E`, `E →ᵃ[ℝ] E`), Bouligand/contingent tangent cones (`posTangentConeAt`), metric distances (`Metric.infDist`), convex hulls (`convexHull ℝ`), and asymptotic `o`/`O` filters (`Asymptotics.IsBigO`, `Asymptotics.IsLittleO`).
- **PaperLib**: `NormedSpace.metricProjSet` (`PaperLib.Analysis.Normed.BestApproximation`), `SetValuedMap` (`PaperLib.Optimization.MetricRegularity.LinearOpenness`), `VariationalAnalysis` tangent-cone calculus (`PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus`), and `Metric.IsFejerMonotone` (`PaperLib.Analysis.FormalizedPaper.FejerMonotone`).

Whenever proofs do not require finite dimensionality, results are established at natural Hilbert / proper real inner product / metric space generality, alongside concrete `EuclideanSpace ℝ (Fin n)` / `[FiniteDimensional ℝ E]` specializations matching the paper's finite-dimensional Euclidean setting $\mathbb{E}$.

---

## Module Overview

| File | Lines | Scope |
|:--- | ---: |:--- |
| `Papers/arxiv_2502_12285.lean` | 136 | Umbrella module exporting all eight leaf modules |
| `Papers/arxiv_2502_12285/Defs.lean` | 1,370 | Set-valued mappings, metric projectors/reflectors, affine star-projections, proximal/limiting normal cones, contingent cone `liminf` identity, Shapiro$^+$, set/operator regularities, pointwise approximations, and relaxed/cyclic DR operators (Section 2 & Lemma 4) |
| `Papers/arxiv_2502_12285/Regularity.lean` | 905 | Convexity $\implies$ prox-regularity and super-regularity, firm nonexpansiveness equivalences, rescaled averaging characterization (Lemma 1), multi-operator composition rule (Lemma 2), and projector/reflector bounds (Lemma 3) |
| `Papers/arxiv_2502_12285/FixedPoints.lean` | 760 | Cyclic relaxed DR fixed-point representations $\mathcal{M}_1, \mathcal{M}_2$ (Theorem 1), convex-hull and intersection inclusions (Corollary 1, Remarks 3–4), extended cyclic projections (Remark 5), and affine shadow inclusions (Proposition 1) |
| `Papers/arxiv_2502_12285/AffineApprox.lean` | 1,018 | Binary and finite-chain affine approximation calculus (Lemmas 5–6), noisy shadow fixed-point inclusion (Lemma 7), linear tangent cones and Shapiro$^+$ (Proposition 2), plus formalization notes counterexamples |
| `Papers/arxiv_2502_12285/Shadows.lean` | 724 | Tangent-projector linearization under Shapiro$^+$ (Lemma 8), shadow almost-fixed-point theorem (Theorem 2), and hybrid CDR$\lambda$–CP cleanup (Remark 6) |
| `Papers/arxiv_2502_12285/GaugeConvergence.lean` | 950 | Gauge functions $\rho$, contraction gauges $\theta_{\alpha,\varepsilon}$, Assumption 2, linear gauge rate characterization, local metric-subregularity convergence (Proposition 4), R-linear convergence (Corollary 2), plus formalization notes counterexamples |
| `Papers/arxiv_2502_12285/CyclicConvergence.lean` | 999 | Standing cyclic super-regularity Assumption 1, almost $\alpha$-fne regularity of relaxed/cyclic DR (Proposition 3 + counterexample), local CDR$\lambda$ convergence (Theorem 3), convex global convergence, and shadow-gap inconsistency certification (Corollary 3 and its subsequent remark) |
| `Papers/arxiv_2502_12285/Witnesses.lean` | 1,343 | Three constructive non-degenerate planar (`EuclideanSpace ℝ (Fin 2)`, `m = 3`, `lam = 1 / 2`) inconsistent affine and nonconvex witnesses jointly inhabiting the main theorems |
| **Total** | **8,205** | `0` `sorry`, standard Lean axioms |

---

## Source-to-Lean Correspondence (`namespace Papers.arxiv_2502_12285`)

| Source item (`arXiv:2502.12285v1`, `main.tex`) | Module | Primary Lean declaration(s) in `Papers.arxiv_2502_12285` |
|:--- |:--- |:--- |
| Section 2 (Notation and definitions, lines 298–343): fixed points, compositions, projectors/reflectors, proximal & limiting normal cones | `Defs.lean` | `fixSet`, `setComp`, `chainComp`, `iterSetComp`, `metricReflSet`, `proximalNormalCone`, `mem_proximalNormalCone_iff_exists_sq`, `limitingProximalNormalCone` |
| Definition 1 (super-regularity at a distance, lines 345–382): $\varepsilon$-super-regularity at a distance, prox-regularity, convex hierarchy | `Defs.lean`, `Regularity.lean` | `IsEpsSuperRegularOn`, `IsEpsSuperRegularAt`, `IsSuperRegularAt`, `IsProxRegularSet`, `isProxRegularSet_of_convex`, `isEpsSuperRegularOn_zero_of_convex`, `isSuperRegularAt_of_convex` |
| Section 2 pointwise almost nonexpansive / a$\alpha$-fne definitions & Remark 1 (lines 387–432) | `Defs.lean`, `Regularity.lean` | `IsPointwiseAlmostNonexpansiveWith`, `IsPointwiseAlmostAlphaFNEWith`, `IsPointwiseAlmostNonexpansiveWith.isSingleValuedAt`, `isSetFirmlyNonexpansiveOn_iff_sq`, `isSetFirmlyNonexpansiveOn_iff_inner` |
| Lemma 1 (characterizations of $\alpha$-firmly nonexpansive operators, lines 435–447) | `Regularity.lean` | `relaxedRescaledOp`, `isPointwiseAlmostAlphaFNEWith_iff_relaxedRescaledOp`, `IsPointwiseAlmostAlphaFNEWith.to_almostNonexpansive` |
| Lemma 2 (chain rule for pointwise a$\alpha$-fne mappings, lines 451–478) | `Regularity.lean` | `IsPointwiseAlmostAlphaFNEWith.setComp`, `chainComp_isPointwiseAlmostAlphaFNEWith` |
| Lemma 3 (projectors/reflectors of $\varepsilon$-super-regular sets, lines 482–525) | `Regularity.lean` | `IsEpsSuperRegularOn.metricProjSet_and_metricReflSet`, `IsEpsSuperRegularOn.isPointwiseAlmostNonexpansive_and_alphaFNE_metricProjSet`, `IsEpsSuperRegularOn.isPointwiseAlmostNonexpansive_metricReflSet`, `IsEpsSuperRegularOn.fiber_metricProjSet_and_metricReflSet` |
| Contingent cone `liminf` & Shapiro$^+$ definition (Section 2, lines 529–542) | `Defs.lean` | `mem_posTangentConeAt_iff_liminf_infDist_div_eq_zero`, `HasShapiroPlusOn`, `HasShapiroPlusAt` |
| Lemma 4 (explicit representation of relaxed DR operators, lines 557–574) | `Defs.lean` | `relaxedDROp`, `relaxedDROp_eq_linear_comb`, `relaxedDROp_eq_linear_comb_of_eq_singleton` |
| Theorem 1 (characterization of fixed points, lines 578–734) | `FixedPoints.lean` | `fixPointSetM1`, `fixPointSetM2`, `sum_cyclicRelaxedDR_weights`, `fixSet_cyclicRelaxedDROp_eq_fixPointSetM1`, `cyclicRelaxedDR_weights_nonneg`, `fixSet_cyclicRelaxedDROp_one_eq_fixPointSetM2` |
| Corollary 1 (fixed points in the convex hull, lines 742–749) | `FixedPoints.lean` | `fixSet_cyclicRelaxedDROp_subset_convexHull_iUnion` |
| Remarks 3–4 (intersection inclusion and convex-hull sandwich, lines 750–792) | `FixedPoints.lean` | `iInter_subset_fixSet_cyclicRelaxedDROp`, `iInter_subset_fixSet_subset_convexHull_iUnion` |
| Proposition 1 (affine shadows of CDR$\lambda$ fixed points, lines 823–888) | `FixedPoints.lean` | `shadow_fixSet_cyclicRelaxedDROp_subset_fixSet_extCyclicProjOp`, `fixSet_extCyclicProjOp_nonempty_of_fixSet_cyclicRelaxedDROp_nonempty`, `image_extCyclicProjOp_fixSet_cyclicRelaxedDROp_subset`, `image_setComp_metricProjSet_cyclicRelaxedDROp_zero_fixSet_subset`, `shadow_fixSet_cyclicRelaxedDROp_subset_of_finiteDimensional` |
| Remark 5 (fixed points of extended vs. standard cyclic projections, lines 890–894) | `FixedPoints.lean` | `fixSet_extCyclicProjOp_eq_fixSet_cyclicProjOp` |
| Lemma 5 (binary affine composition, lines 924–956) | `AffineApprox.lean` | `compAffineApprox`, `compAffineErr`, `isPointwiseApproximatedBy_setComp_affine`, `not_composition_affine_two_at_eps_two_eq_one` |
| Lemma 6 (multi-operator affine composition, lines 959–981) | `AffineApprox.lean` | `chainAffineApprox`, `chainAffineErr`, `isPointwiseApproximatedBy_chainComp_affine` |
| Lemma 7 (noisy shadow fixed-point inclusion, lines 991–1091) | `AffineApprox.lean` | `image_metricProjSet_fixSet_subset_approxFixSet_extCyclicProjOp`, `tendsto_four_mul_sum_prefixAffineErr_zero` |
| Lemma 8 (tangent-projector approximation under Shapiro$^+$, lines 1096–1157) | `Shadows.lean` | `tangentApproxRadius`, `isPointwiseApproximatedBy_tangent_cone_of_shapiroPlus`, `isPointwiseApproximatedBy_translateStarProjection_of_shapiroPlus` |
| Proposition 2 (linear tangent cones and Shapiro$^+$ constant, lines 1159–1183) | `AffineApprox.lean` | `IsFullRowRankMatrix`, `shapiroMatrixConst`, `shapiroMatrixConst_eq_one_of_ne_top`, `hasShapiroPlusAt_of_posTangentConeAt_eq_submodule`, `exists_fullRowRankMatrix_characterizing_submodule`, `not_hasShapiroPlusAt_shapiroMatrixConst_of_eq_top` |
| Theorem 2 (shadows of CDR$\lambda$ fixed points under linear tangent cones, lines 1189–1246) | `Shadows.lean` | `shadow_fixSet_subset_approxFixSet_of_linearTangentCone`, `shadow_fixSet_subset_approxFixSet_of_ne_top`, `tendsto_four_mul_sum_prefixAffineErr_translateStarProjection_zero` |
| Remark 6 (hybrid CDR$\lambda$–CP cleanup, lines 1247–1273) | `Shadows.lean` | `hybrid_extCyclicProjOp_fixSet_eq_and_subset`, `hybrid_iterSetComp_extCyclicProjOp_subset_and_fixSet_eq` |
| Assumption 1 (cyclic super-regularity at a distance, lines 1280–1292) | `CyclicConvergence.lean` | `superRegRelSet`, `HasCyclicSuperRegBase`, `HasCyclicSuperRegFull` |
| Proposition 3 (almost $\alpha$-fne regularity of relaxed/cyclic DR, lines 1297–1387) | `CyclicConvergence.lean` | `twoSetDRViolation`, `cyclicDRViolation`, `relaxedDROp_isPointwiseAlmostAlphaFNEWith`, `cyclicRelaxedDROp_isPointwiseAlmostAlphaFNEWith`, `not_relaxedDROp_almostAlphaFNE_at_eps_two` |
| Gauges, Assumption 2 & linear contraction gauge rate characterization (Section 4, lines 1436–1500) | `GaugeConvergence.lean` | `IsGaugeFun`, `gaugeInv`, `thetaGauge`, `apply_sqrt_eq_and_sq_le_iff_eq_thetaGauge`, `IsContractionGaugeOn`, `HasSublinearThetaCond`, `HasSummableThetaCond`, `thetaGauge_linear_rate_mem_Ioo_iff`, `not_theta_linear_rate_mem_Ioo_of_eq_endpoints` |
| Proposition 4 (local convergence under metric subregularity, lines 1507–1539) | `GaugeConvergence.lean` | `infDist_le_thetaGauge_of_mem`, `exists_nhdsSet_tendsto_of_sublinearTheta`, `exists_nhdsSet_tendsto_of_summableTheta`, `not_metric_subreg_convergence_of_not_isClosed_fixSet_inter` |
| Corollary 2 (local R-linear convergence, lines 1557–1577) | `GaugeConvergence.lean` | `exists_nhdsSet_rLinear_convergence_of_eps`, `exists_nhdsSet_rLinear_convergence`, `exists_nhdsSet_fixSet_rLinear_convergence` |
| Theorem 3 (local convergence of CDR$\lambda$, lines 1592–1690) | `CyclicConvergence.lean` | `cyclicRelaxedDROp_infDist_le_thetaGauge`, `cyclicRelaxedDROp_tendsto_of_sublinearTheta`, `cyclicRelaxedDROp_tendsto_of_summableTheta`, `cyclicRelaxedDROp_rLinear_convergence` |
| Convex-case remark (Section 4, lines 1706–1717) | `CyclicConvergence.lean` | `hasCyclicSuperRegFull_univ_of_convex`, `cyclicRelaxedDROp_convex_singleValued_and_alphaFNE`, `cyclicRelaxedDROp_tendsto_of_convex` |
| Corollary 3 & post-Corollary 3 shadow-gap remark (Section 4, lines 1722–1851) | `CyclicConvergence.lean` | `shadowCycleGap`, `IsShadowChain`, `exists_isShadowChain_and_tendsto_shadowCycleGap`, `shadowCycleGap_limit_pos_of_iInter_eq_empty` |

---

## Intended-Domain Non-Vacuity Witnesses (`Witnesses.lean`)

Three constructive witnesses in `EuclideanSpace ℝ (Fin 2)` with $m = 3$ sets and relaxation $\lambda = 1/2$ verify joint satisfiability of the main theorems in the paper's actual domain (inconsistent feasibility, $\bigcap_{j=1}^3 A_j = \emptyset$):

- `Papers.arxiv_2502_12285.witness_affine_inconsistent_shadow_inclusion`: three pairwise non-parallel, non-concurrent affine lines in $\mathbb{R}^2$ jointly inhabiting Proposition 1 and Remark 5.
- `Papers.arxiv_2502_12285.witness_nonconvex_inconsistent_shadow_approx`: three nonconvex sets (each the union of an affine line and an isolated far point) with proper 1D linear tangent cones jointly inhabiting Theorem 2 and hybrid CDR$\lambda$–CP cleanup (Remark 6).
- `Papers.arxiv_2502_12285.witness_nonconvex_inconsistent_cyclic_convergence`: three nonconvex two-point sets in $\mathbb{R}^2$ with empty common intersection jointly inhabiting Theorem 1, Corollary 1, Assumption 1, Proposition 3, Theorem 3 (R-linear convergence), and Corollary 3 together with its shadow-gap inconsistency remark (strictly positive limiting shadow gap).
