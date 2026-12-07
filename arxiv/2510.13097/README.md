# Enhanced dissipation and Taylor dispersion by a parallel shear flow in an infinite cylinder with unbounded cross section (`arXiv:2510.13097v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This note documents a mathematical domain discrepancy found during formalization of Te Li and Le Zhang, *"Enhanced dissipation and Taylor dispersion by a parallel shear flow in an infinite cylinder with unbounded cross section"* (`arXiv:2510.13097v1`, `Enhanced_dissipation_and_Taylor_dispersion_by_a_parallel_shear_flow_in_an_infinite_cylinder_with_unbounded_cross_section.tex`).

### 1. Unweighted $H^2(\Omega)$ operator domain in eq. (1.9) (Section 1, lines 389–395)

- **Compiled source statement**: Following eq. (1.9) ($H_{\nu,k} = -\nu \Delta_y + \mathrm{i} k v(y)$ on $X = L^2(\Omega)$), lines 389–395 of `arXiv:2510.13097v1` specify the operator domain as
  $$D(H_{\nu,k}) = \bigl\{ g \in H^2(\Omega) \,;\, \mathcal{N} \cdot \nabla g = 0 \text{ on } \partial\Omega \bigr\}.$$
- **Why this fails under the paper's standing assumptions**: For unbounded cross-sections $\Omega$ with unbounded shear profiles $v$ satisfying the hypotheses of Theorem 1.1, the unweighted $H^2(\Omega)$ condition does not ensure $v g \in L^2(\Omega)$, so $-\nu \Delta_y g + \mathrm{i} k v(y) g$ need not define an element of $L^2(\Omega)$ on the stated set $D(H_{\nu,k})$.
- **Formalized counterexample** (`Papers/arxiv_2510_13097/SobolevMultiplier.lean`):
  - `couette_profile_satisfies_hypotheses` verifies that the Couette flow $v(y) = y$ on $\Omega = \mathbb{R}$ satisfies all hypotheses of Theorem 1.1 with $m = 1$.
  - For $g(y) = (1 + y^2)^{-1/2}$ (`couetteUnweightedH2Witness`), `couetteUnweightedH2Witness_mem_H2_and_not_memLp_shear` proves $g \in C^2(\mathbb{R})$ with $g, g', g'' \in L^2(\mathbb{R})$ (so $g \in H^2(\mathbb{R})$ and $\partial\mathbb{R} = \emptyset$), yet for every $\nu > 0$ and $k \neq 0$,
    $$-\nu g''(y) + \mathrm{i} k y g(y) \notin L^2(\mathbb{R}).$$
  - Consequently, the set $\{g \in H^2(\Omega) ; \mathcal{N}\cdot\nabla g = 0 \text{ on } \partial\Omega\}$ is not contained in the domain of $H_{\nu,k}$ as a linear operator $L^2(\Omega) \to L^2(\Omega)$.
- **Formalized repair** (`Papers/arxiv_2510_13097/ShearOperator.lean`):
  - Define `shearNeumannOperator` as the maximal variational operator on $L^2(\Omega)$ whose graph `IsShearNeumannPair` consists of pairs $(u, f) \in H^1(\Omega) \times L^2(\Omega)$ satisfying
    $$\langle \varphi, f \rangle_{L^2(\Omega)} = \nu \langle \nabla \varphi, \nabla u \rangle_{L^2(\Omega)} + \mathrm{i} k \int_\Omega v(y) \overline{\varphi(y)} u(y) \, \mathrm{d}y$$
    for all bounded-support test functions $\varphi \in H^1(\Omega)$ (`IsBoundedSupportW12`).
  - Under only $\nu > 0$ and $v \in C(\overline{\Omega}; \mathbb{R})$, `-shearNeumannOperator` is proved densely defined (`dense_shearNeumannOperator_domain`) and $m$-dissipative (`isMDissipative_neg_shearNeumannOperator`), generating the Lumer–Phillips contraction semigroup `shearSemigroup` for eq. (1.5) and yielding the exact real numerical-range identity `re_inner_shearNeumannOperator` as well as the cutoff resolvent bounds eqs. (1.21) and (1.23) via bounded-support radial truncations (`radialCutoffSqSMul`).
  - As a related consequence for the variational domain, the imaginary-part identity in eq. (1.10) (line 399) holds as a radial cutoff limit `tendsto_drift_shearNeumannOperator`, and as a Lebesgue integral `im_inner_shearNeumannOperator` under the additional hypothesis $v |g|^2 \in L^1(\Omega)$.

## Source & Attribution

- **Title**: *Enhanced dissipation and Taylor dispersion by a parallel shear flow in an infinite cylinder with unbounded cross section*
- **Author(s)**: Te Li, Le Zhang
- **Copyright**: Copyright © 2025 Te Li, Le Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13097 (`arXiv:2510.13097v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, geometric/Sobolev estimates, operator-theoretic constructions, resolvent bounds, main theorems (Theorems 1.1 and 1.2), propositions, lemmas, and remark counterexamples/witnesses of `arXiv:2510.13097v1`.

- **No external axioms or open conjectures**: Wei's Gearhart–Prüss quantitative semigroup decay estimate (Theorem 1.3 of Wei 2021, Lemma 1.3 in the paper) is proved completely in `PaperLib.Analysis.Semigroups.PseudospectralDecay` under standard Lean axioms.
- **No figures**: The source paper contains no figures.

## Module Map

### Supporting `PaperLib` Modules

| Module | Contents |
| --- | --- |
| `PaperLib/Analysis/Semigroups/PseudospectralAbscissa.lean` | Pseudospectral abscissa $\Psi(H) = (\sup_{\omega \in \mathbb{R}} \|(H - \mathrm{i}\omega)^{-1}\|)^{-1}$, resolvent-abscissa calculus, damped scalar semigroup, and flat-spectrum identity semigroup |
| `PaperLib/Analysis/Semigroups/PseudospectralDecay.lean` | Quantitative Gearhart–Prüss decay $\|e^{-tH}\| \le \exp(-t\Psi(H) + \pi/2)$ (Wei 2021 Theorem 1.3) and sharpness optimality |

### Paper Modules (`namespace Papers.arxiv_2510_13097`)

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2510_13097.lean` | Root module re-exporting all submodules below |
| `Papers/arxiv_2510_13097/Defs.lean` | 1D cross-sections `IsUnboundedCrossSection1D` / `IsCrossSectionFactor1D`, product boxes `boxOpens`, separable profiles `separableProfile`, derivative non-degeneracy `HasNonvanishingDerivUpTo`, infinity non-degeneracy `IsNondegenerateAtInfinity`, rate `dissipationRate`, level/sublevel/thickened sets, Coti Zelati–Gallay cutoff `cgCutoff` |
| `Papers/arxiv_2510_13097/CompactLevelSet.lean` | Section 2 (Lemmas 2.1–2.5): piecewise monotonicity, uniform finiteness of level-set intersections, and measure bounds for `sublevelSet` and `thickenedLevelSet` on compact and bounded open intervals |
| `Papers/arxiv_2510_13097/SobolevMultiplier.lean` | Complex gradient norm `complexGradNorm`, Appendix A Lemma A.1, bounded-interval Gagliardo–Nirenberg bounds, bounded Lipschitz multipliers and radial cutoffs on `ComplexW12`, and the Couette $H^2(\mathbb{R})$ domain counterexample `couetteUnweightedH2Witness_mem_H2_and_not_memLp_shear` |
| `Papers/arxiv_2510_13097/ProductSemigroup.lean` | Coordinate-wise lifting of 1D contraction semigroups to `Lp ℂ 2 (volume.restrict (boxOpens Ω))`, commutativity, `productContractionSemigroup`, iterated Fubini norm decay, and tensor-product generator formula |
| `Papers/arxiv_2510_13097/UnboundedLevelSet.lean` | Section 3 (Proposition 3.1): `thickenedLevelSet` measure estimates on unbounded 1D domains and unified factor domains; Taylor–Couette `taylorCouetteProfile` ($1/y^2$) infinite-measure witness; cubic shear `cubicShearProfile` ($y^3$) witness with unbounded derivative |
| `Papers/arxiv_2510_13097/ShearOperator.lean` | Sesquilinear weak-gradient inner product `complexGradInner`, variational Neumann shear operator `shearNeumannOperator`, numerical range identities eq. (1.10), $m$-dissipativity, Lumer–Phillips `shearSemigroup` and `fullModeShearSemigroup`, Lemma 1.3, and cutoff resolvent estimates eqs. (1.21)–(1.23) |
| `Papers/arxiv_2510_13097/OneDimDecay.lean` | Section 1 & Section 3: Proposition 1.4, compact-interval 1D decay, Theorem 1.1, Taylor–Couette $\Psi(H_{\nu,k}) = 0$ sharpness witness, and Couette ($m=1$) and cubic ($m=3$) specializations |
| `Papers/arxiv_2510_13097/SeparableSemigroup.lean` | Continuity of `separableProfile`, rank-1 coordinate products `prodCoordW12` in `ComplexW12`, partial weak gradient formulas, and Fubini slice theorem `ae_exists_complexW12_slice_of_isBoundedSupportW12` |
| `Papers/arxiv_2510_13097/HigherDimDecay.lean` | Global mild/classical Cauchy well-posedness for eq. (1.5), Section 4 tensor-product generator decomposition, Theorem 1.2, full-mode higher-dimensional decay, and mixed 2D witness on $\mathbb{R} \times (0, 1)$ |

## Correspondence with `arXiv:2510.13097v1`

| Paper Reference | Formalized Declaration(s) |
| --- | --- |
| Eqs. (1.3)–(1.5) (Cauchy well-posedness, lines 260–288) | `shearSemigroup`, `fullModeShearSemigroup`, `fullModeShearSemigroup_realOperator_eq`, `shearSemigroup_isMildSolution`, `shearSemigroup_isClassicalSolution`, `shearSemigroup_eq_of_isMildSolution` |
| **Theorem 1.1** (eq. (1.8), lines 298–326) | `exists_decay_shearSemigroup_unbounded1D`, `exists_decay_shearSemigroup_unbounded1D_opNorm`, `exists_decay_fullModeShearSemigroup_unbounded1D` |
| Taylor–Couette remark (`1/y^2` on `(1, ∞)`, line 331) | `volume_thickenedLevelSet_taylorCouetteProfile_zero_eq_top`, `pseudospectralAbscissa_taylorCouette_eq_zero`, `not_exists_pos_pseudospectralAbscissa_taylorCouette` |
| **Theorem 1.2** (lines 336–375) | `exists_decay_shearSemigroup_higherD`, `exists_decay_fullModeShearSemigroup_higherD`, `exists_decay_shearSemigroup_boxOpens` |
| Eqs. (1.9), (1.10), (1.11) (lines 384–411) | `shearNeumannOperator` (variational Neumann repair; see `## Formalization Notes`), `re_inner_shearNeumannOperator`, `im_inner_shearNeumannOperator`, `isMDissipative_neg_shearNeumannOperator`, `LinearPMap.pseudospectralAbscissa` |
| **Lemma 1.3** (eq. (1.12), lines 418–425) | `norm_shearSemigroup_realOperator_le_exp_pseudospectralAbscissa` (via `PaperLib.Analysis.Semigroups.PseudospectralDecay`) |
| **Proposition 1.4** (eq. (1.16)) | `exists_pseudospectralAbscissa_unbounded1D_ge`, `exists_pseudospectralAbscissa_Ioo_ge`, `exists_pseudospectralAbscissa_factor1D_ge` |
| **Lemmas 2.1–2.5** (Section 2) | `exists_piecewise_strictMono_or_strictAnti`, `exists_finite_and_ncard_levelSet_le`, `exists_min_lt_max_on_Icc`, `exists_local_measure_sublevelSet_Icc_le`, `exists_measure_sublevelSet_Icc_le`, `exists_measure_thickenedLevelSet_Icc_le`, `exists_measure_thickenedLevelSet_Ioo_le` |
| **Proposition 3.1** (Section 3) | `exists_measure_thickenedLevelSet_unbounded_le`, `exists_measure_thickenedLevelSet_factor_le` |
| Cutoff multiplier bounds eqs. (1.21), (1.23) | `abs_mul_integral_cgCutoff_le`, `setIntegral_compl_thickenedLevelSet_norm_sq_le` |
| Semigroup factorization (Section 4) | `prodCoordLp_mem_shearNeumannOperator_domain`, `shearNeumannOperator_prodCoordLp`, `shearSemigroup_boxOpens_eq_productContractionSemigroup` |
| **Lemma A.1** (Appendix A) | `eLpNorm_toLp_top_sq_le_of_isUnboundedCrossSection1D`, `eLpNorm_value_top_sq_le_of_isUnboundedCrossSection1D`, `setIntegral_norm_toLp_sq_le_of_isUnboundedCrossSection1D` |
| Intended-domain instantiations | `couette_profile_satisfies_hypotheses`, `exists_decay_shearSemigroup_couette`, `exists_decay_shearSemigroup_cubicShearProfile`, `exists_decay_shearSemigroup_mixed2D` |
