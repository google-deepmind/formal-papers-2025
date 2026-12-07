# Subdifferential Determination of a Primal Lower Regular Function on a Banach Space (`arXiv:2502.13466v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Subdifferential determination of a primal lower regular function on a Banach space*
- **Author(s)**: M. Ivanov, M. Konstantinov, N. Zlateva
- **Copyright**: Copyright © 2025 M. Ivanov, M. Konstantinov, N. Zlateva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.13466 (`arXiv:2502.13466v1`, submitted 2025-02-19); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, and theorems in the compiled source manuscript (`main.tex`, `arXiv:2502.13466v1`, Sections 1–4) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conditional conjectures.

The main result (`Papers.arxiv_2502_13466.subdifferential_determination_plr`) establishes that if $(E, \|\cdot\|)$ is a real Banach space, $f, g : E \to \overline{\mathbb{R}}$ are proper and lower semicontinuous, $\bar{x} \in \mathrm{plr}_{c,\delta} f \cap \mathrm{plr}_{c,\delta} g \cap \mathrm{dom}(f)$ for some $c, \delta > 0$, and the Clarke–Rockafellar subdifferentials satisfy $\partial f(x) = \partial g(x)$ on $B^\circ(\bar{x}; \delta)$, then there exists $a \in \mathbb{R}$ such that
\[
  f(x) = g(x) + a \qquad \text{for all } x \in B^\circ\!\left(\bar{x}; \min\left\{\frac{\delta}{2}, \frac{1}{18c}\right\}\right).
\]

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Definition 1 (`eq:plr-def`) | `Papers/arxiv_2502_13466/PrimalLowerRegular.lean` | `plrBall`, `IsPrimalLowerRegular` |
| Section 1, Theorem 2 (`thm:main`, `eq:def-hat-del`) | `Papers/arxiv_2502_13466/SharpTilt.lean`, `Papers/arxiv_2502_13466/SubdifferentialDetermination.lean` | `determRadius`, `subdifferential_determination_plr`, `intended_domain_plr_determination_witness` |
| Section 2, Metric slope & Lipschitz carriers | `PaperLib/Optimization/VariationalAnalysis/MetricSlope.lean` | `VariationalAnalysis.effDom`, `VariationalAnalysis.setLip`, `VariationalAnalysis.pointLip`, `VariationalAnalysis.localSlope`, `VariationalAnalysis.effDomSlope` |
| Section 2, Lemmas 3–5 (`lem:esitm-lip`, `lem:nabla<lip`, `lem:nabla-restrict`) | `Papers/arxiv_2502_13466/SlopeRegularity.lean` | `pointLip_radial_le`, `localSlope_le_pointLip_of_localMin`, `localSlope_real_le_pointLip_of_localMin`, `localSlope_sublevel_eq` |
| Section 2, Theorem 6 & Lemma 7 (`thm:eke`, `lem:vp`) | `Papers/arxiv_2502_13466/SlopeRegularity.lean` | `ekeland_variational_principle`, `lipschitz_variational_principle` |
| Section 2, Definition 8, Theorem 9 & Lemmas 10–12 (`def:slope-pln`, `thm:reg-slope-repr`, `lem:lsc-slope`, `lem:f-cont`, `lem:series`) | `Papers/arxiv_2502_13466/SlopeRegularity.lean` | `IsRegularlySloped`, `regularlySloped_slope_realization`, `lowerSemicontinuous_localSlope_of_regularlySloped`, `tendsto_of_bddAbove_localSlope`, `bddAbove_of_gronwall_series` |
| Section 2, Definition 13, Theorem 14 & Lemma 15 (`def:star`, `thm:loev`, `lem:gr-dens`) | `Papers/arxiv_2502_13466/LongOrbitDetermination.lean` | `HasPropertyStar`, `EndsOutsideDom`, `long_orbit_empty_value`, `iInf_sub_effDom_eq` |
| Section 2, Definition 16, Proposition 17 & Theorem 18 (`dfn:sharp-min`, `pro:slop-main`, `thm:slope-main`) | `Papers/arxiv_2502_13466/LongOrbitDetermination.lean` | `IsSharpMinAt`, `strict_slope_determination`, `weak_slope_determination` |
| Section 3, Clarke–Rockafellar & $F$-regularity carriers (`eq:^o-def`, `eq:cr-subd-def`) | `PaperLib/Optimization/VariationalAnalysis/ClarkeRockafellar.lean`, `PaperLib/Optimization/VariationalAnalysis/SubdifferentialSum.lean` | `VariationalAnalysis.clarkeRockafellarDirDeriv`, `VariationalAnalysis.clarkeRockafellarSubdiff`, `VariationalAnalysis.effDomSubdiff`, `VariationalAnalysis.IsFrechetRegularAt`, `VariationalAnalysis.IsFrechetRegular` |
| Section 3, Theorem 19 & Proposition 20 (`thm:sum`, `pro:subdf-to-slope`) | `Papers/arxiv_2502_13466/LongOrbitDetermination.lean` | `sum_theorem_frechetRegular`, `clarkeRockafellarSubdiff_sum_eq`, `effDomSlope_eq_effDomSubdiff_of_frechetRegular`, `localSlope_eq_min_norm_subdiff` |
| Section 4, Lemmas 21–22 (`lem:af-plr`, `lem:pln+conv`) | `Papers/arxiv_2502_13466/PrimalLowerRegular.lean` | `isFrechetRegularAt_of_mem_plrBall`, `mem_plrBall_const_mul`, `mem_plrBall_const_mul_Ioo`, `mem_plrBall_add_convex`, `mem_plrBall_add_convex_of_setLip_eq` |
| Section 4, Lemma 23 (`lem:plr-to-sharp`) | `Papers/arxiv_2502_13466/SharpTilt.lean` | `tiltRadius`, `plrBall_quadratic_linear_tilt` |
| Section 4, Lemma 24 (`lem:determ`) | `Papers/arxiv_2502_13466/OneSidedDetermination.lean` | `le_sub_of_clarkeRockafellarSubdiff_subset_plrBall` |
| Section 4, Proof of Theorem 2 | `Papers/arxiv_2502_13466/SubdifferentialDetermination.lean` | `subdifferential_determination_plr`, `intended_domain_plr_determination_witness` |

## Build Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2502_13466'
```
