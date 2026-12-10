# On the cutoff phenomenon for fast diffusion and porous medium equations (`arXiv:2503.11770v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This formalization targets Djalil Chafaï, Max Fathi, and Nikita Simonov, *On the cutoff phenomenon for fast diffusion and porous medium equations* (`arXiv:2503.11770v2`, `cutfast-arxiv2.tex`). All seven main theorems and lemmas in `cutfast-arxiv2.tex`, along with the Student-$t$, projected-sphere, and $m \to 1$ linear-limit results, are formalized faithfully without divergence.

In particular, `cutfast-arxiv2.tex` (`v2`) already incorporates the sharp radial moment integrability range $-d < a < 2p - d$ in Lemma 3.1 (eq. (3.2)) and the exact spherical projection normalization constant
$$C = \frac{\Gamma(n/2)}{\pi^{n/2} R^{d-2} \mathrm{Beta}\!\left(\frac{n}{2}, \frac{d-n}{2}\right)}$$
in Remark 4.3. For historical reference, `Papers/arxiv_2503_11770/BarenblattDistributions.lean` retains the compiling Lean counterexamples (`erratum_eqBac_not_integrable_of_pos`, `erratum_eqBac_not_integrable_of_neg`, and `erratum_rkSpherical_const_ne_one`) witnessing why the earlier `v1` expressions fail.

## Source & Attribution

- **Title**: *On the cutoff phenomenon for fast diffusion and porous medium equations*
- **Author(s)**: Djalil Chafaï, Max Fathi, Nikita Simonov
- **Copyright**: Copyright © 2026 Djalil Chafaï, Max Fathi, Nikita Simonov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11770 (`arXiv:2503.11770v2`, `cutfast-arxiv2.tex`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, exact moment and divergence identities, distributional characterizations, linear $m \to 1$ limits, and high-dimensional cutoff theorems of `arXiv:2503.11770v2` (`cutfast-arxiv2.tex`) inside `namespace Papers.arxiv_2503_11770`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Scope**: Formalizes all main theorems, propositions, lemmas, and remarks concerning the nonlinear exponents $\alpha$ and $m$, full-space ($m < 1$) and compactly supported ($m > 1$) Barenblatt profiles, affine pushforward formulas for $W_2^2$, exact moments and $d \to \infty$ Stirling asymptotics, linear $m \to 1$ convergence to Gaussian / heat-kernel / Ornstein–Uhlenbeck profiles, Student-$t$ and projected spherical representations, exact $W_2^2$, Tsallis relative entropy $\mathrm{H}_m$, and relative Fisher information $\mathrm{I}_m$ formulas along self-similar Fokker–Planck solutions, and high-dimensional cutoff theorems in both the fixed-$\alpha$ (Theorem 1.1) and fixed-$m$ (Theorem 1.2) regimes, as well as the general polynomial radius $r d^\theta$ scaling in Section 1.4.3. Non-Dirac initial conditions (discussed as an open direction in Section 1.4.5) are outside the scope of the self-similar cutoff proofs formalized here.

## Section-to-Module Map

| Source reference (`cutfast-arxiv2.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Subsections 1.2–1.4, Theorem 1.1, Theorem 1.2, eqs. (1.1)–(1.13)) | `Defs.lean`, `LinearLimit.lean`, `CutoffBounds.lean`, `FixedAlphaCutoff.lean`, `CutoffTheorems.lean` | `barenblattAlpha`, `barenblattExponentOfAlpha`, `fdeSolution`, `fpSolution`, `fpEquilibrium`, `gaussianHeatKernel`, `ornsteinUhlenbeckDensity`, `tendsto_fpEquilibrium_nhdsWithin_ne_one`, `tendsto_fdeSolution_nhdsWithin_ne_one`, `tendsto_fpSolution_nhdsWithin_ne_one`, `tendsto_fpSolution_atTop`, `cutoff_fixedAlpha`, `cutoff_generalRadiusExponent_fixedAlpha`, `cutoff_fixedExponent`, `cutoff_generalRadiusExponent_fixedExponent`, `cutoff_witness_d3_alpha1` |
| Section 2 (Lemma 2.1, Lemma 2.2, eqs. (2.2)–(2.7)) | `WassersteinAffine.lean` | `secondMomentMatrix`, `covMatrix_eq_secondMomentMatrix_sub`, `wassersteinSq_map_affine_of_posSemidef`, `wassersteinSq_map_smul_add`, `wassersteinSq_ellipticFamily`, `wassersteinSq_ellipticFamily_of_commute` |
| Section 3 (Lemma 3.1, Proof of Theorem 1.1 for $\alpha > 1/2$, Remark 3.2, eqs. (3.1)–(3.17)) | `BarenblattMoments.lean`, `BarenblattAsymptotics.lean`, `FokkerPlanckDistances.lean`, `BarenblattDistributions.lean` | `fullSpaceBarenblatt`, `integral_fullSpaceBarenblatt_eq_one`, `integral_norm_rpow_mul_fullSpaceBarenblatt`, `integral_fullSpaceBarenblatt_secondMoment`, `integral_fullSpaceBarenblatt_rpow`, `tendsto_fdeSecondMomentFormula_div_dim`, `tendsto_fdeMassPowFormula`, `isBigO_fdeSecondMomentFormula_sub_dim_mul`, `wassersteinSq_fpSolution`, `tsallisRelEntropy_fpSolution`, `relFisherInfo_fpSolution`, `withDensity_fullSpaceBarenblatt_eq_multivariateTMeasure`, `tendsto_studentScaleSq_criticalSobolev` |
| Section 4 (Lemma 4.1, Lemma 4.2, Proof of Theorem 1.1 for $0 < \alpha < 1/2$, Proof of Theorem 1.2, Remark 4.3, eqs. (4.1)–(4.12)) | `BarenblattMoments.lean`, `BarenblattAsymptotics.lean`, `FokkerPlanckDistances.lean`, `CutoffTheorems.lean`, `BarenblattDistributions.lean` | `compactBarenblatt`, `integral_compactBarenblatt_eq_one`, `integral_norm_rpow_mul_compactBarenblatt`, `integral_compactBarenblatt_secondMoment`, `integral_compactBarenblatt_rpow`, `tendsto_pmeSecondMomentFormula_div_dim`, `tendsto_pmeMassPowFormula`, `tendsto_compactBarenblattConst_div_dim`, `tendsto_pmeFixedExpSecondMoment_div_dim`, `tendsto_pmeFixedExpMassPow`, `projectedSphereBarenblattDensity_eq_compactBarenblatt`, `uniformSphereMeasure_map_take_eq_withDensity`, `stdGaussian_map_sphereDirection_take_eq_withDensity` |

## Related formalizations

- [https://github.com/djalilchafai/cutoff-fastdiff](https://github.com/djalilchafai/cutoff-fastdiff) — Independent Lean 4 formalization referencing arXiv:2503.11770.
