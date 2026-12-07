# Formalization of `arXiv:2504.21359v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Hiroki Kondo, Sachiko Nakajima, and Makiko Sasada, *Ultra-Discretization of Yang-Baxter Maps, Probability Distributions and Independence Preserving Property*, `arXiv:2504.21359v3` (SIGMA 21 (2025), 084, DOI `10.3842/SIGMA.2025.084`).

None.

## Source & Attribution

- **Title**: *Ultra-Discretization of Yang-Baxter Maps, Probability Distributions and Independence Preserving Property*
- **Author(s)**: Hiroki Kondo, Sachiko Nakajima, Makiko Sasada
- **Copyright**: Copyright © 2025 Hiroki Kondo, Sachiko Nakajima, Makiko Sasada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.21359 (`arXiv:2504.21359v3`); DOI: https://doi.org/10.3842/SIGMA.2025.084; SIGMA 21 (2025), 084, 16 pages
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every definition, lemma, proposition, theorem, and mathematical remark in `sigma25-084.tex` (`arXiv:2504.21359v3`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular, both the cited positive-temperature quadrirational independence preserving theorem (`[SU, Theorem 1.1]`, Theorem 3.8) and `[PSTV, Proposition 2]` are proved directly from first principles under standard Lean axioms, with zero additional axioms or external assumptions.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2504_21359` and are exported by `Papers/arxiv_2504_21359.lean`:

- `Papers/arxiv_2504_21359/PosPoly.lean`: positive real carrier `PosReal`, scaling homeomorphisms `tropScale` (`S_ε`) and `tropUnscale` (`S_ε⁻¹`), positive multivariate polynomials `PosPoly n`, positive-orthant extensionality, and min-plus polynomial tropicalization.
- `Papers/arxiv_2504_21359/Defs.lean`: subtraction-free rational semifield `PosRatFunc n` (`ℝ₊(x₁, …, xₙ)`), min-plus (`trop`, `tropHom` into `MinTropical (WithTop ℝ)`) and max-plus (`tropMax`) ultra-discretizations, parametrized/reversible Yang--Baxter families (`IsParamYangBaxter`, `IsReversibleParam`, `IsReversibleYangBaxter`), Yang--Baxter equivalence (`IsYBEquiv`), non-Dirac probability measures (`IsNonDirac`), the independence preserving property (`HasIPProperty`), and Definition 3.1 (`IsUltraDiscretizationDist`).
- `Papers/arxiv_2504_21359/ModelDefs.lean`: concrete subtraction-free quadrirational maps (`H_I^+`, `H_II^+`, `H_III^A`, `H_III^B`, `G_I`, `G_II`, `F_Ga`), their ultra-discretizations (`H_{I,⋆}^+`, `G_{I,⋆}`, `H_{II,⋆}^+`, `G_{II,⋆}`, `H_{III,⋆}^A`, `H_{III,⋆}^B`, `F_Exp`), and the parametric probability distributions (`Ga`, `sExp`, `gBe'`, `K`, `GIG`, `mExpB`, `mExpK`, `mExpGIG`).
- `Papers/arxiv_2504_21359/RationalUltraDiscretization.lean`: Section 2.1 — Example 2.1, Proposition 2.2 (uniform zero-temperature limit on `ℝⁿ` and `ℝ₊ⁿ`), Remarks 2.3 and 2.4, bijection conjugation, Propositions 2.5 and 2.6 (preservation of the Yang--Baxter and reversibility properties under ultra-discretization), and Remark 2.7.
- `Papers/arxiv_2504_21359/QuadrirationalMaps.lean`: Section 2.2 — reversible Yang--Baxter proofs for `H_I^+`, `H_II^+`, `H_III^A`, and `H_III^B`, Möbius conjugations, explicit rational formulas for `G_I` and `G_II`, `[PSTV, Proposition 2]`, Proposition 2.9, Remark 2.10 negative witnesses, explicit piecewise-linear ultra-discretized formulas, and Remark 2.14 max-plus duality (`H_I^+` ↔ `G_{I,⋆}` and `G_I` ↔ `H_{I,⋆}^+`).
- `Papers/arxiv_2504_21359/UltraDiscreteQuadrirational.lean`: Section 2.2 — Theorem 2.12 (reversible Yang--Baxter property of all six ultra-discretized quadrirational families deduced from Proposition 2.6), tropical change-of-variables conjugations (`tropInvTheta`, `tropTheta`), Remark 2.13 infinite-parameter limits, and Remark 2.15 generalized box-ball system `BBS(a, b)` capacity grid bijection.
- `Papers/arxiv_2504_21359/ParametricDistributions.lean`: Section 3.2 — kernel integrability, strictly positive normalizing constants, `IsProbabilityMeasure`, `NullSingletonClass` / `IsNonDirac`, Remark 3.6 shifted-truncated characterization of `mExpGIG`, and canonical bridges to `ProbabilityTheory.gammaMeasure`, `ProbabilityTheory.expMeasure`, `TauCeti.Probability.betaPrimeMeasure`, `ProbabilityTheory.gigMeasure`, and `TauCeti.Probability.asymmetricLaplaceMeasure`.
- `Papers/arxiv_2504_21359/DistributionLimits.lean`: Sections 3.1 and 3.2 — Lemma 3.2 (pushforward weak convergence on open `D ⊆ ℝᵐ`), Remark 3.3, Theorem 3.4 (IP inheritance under ultra-discretization), Proposition 3.5 (`Ga_⋆ = sExp`), Theorem 3.7 (`gBe'_⋆ = mExpB`, `K_⋆ = mExpK`, `GIG_⋆ = mExpGIG`), and the special case `Be'_⋆ = AL`.
- `Papers/arxiv_2504_21359/PositiveTempIP.lean`: Section 3.3 — 2D positive-orthant Jacobian change-of-variables engine, classical `F_Ga` IP property, and unconditional proof of Theorem 3.8 (`[SU, Theorem 1.1]`) for `H_I^+`, `H_II^+`, and `H_III^A` in both product-measure and `IndepFun`/`HasLaw` forms.
- `Papers/arxiv_2504_21359/QuadrirationalIP.lean`: Section 3.3 — `F_Exp = F_{Ga,⋆}` IP deduced via Theorem 3.4, Theorem 3.9 (zero-temperature IP for `H_{I,⋆}^+`, `H_{II,⋆}^+`, `H_{III,⋆}^A` deduced from Proposition 2.2, Theorem 3.4, Theorem 3.7, and Theorem 3.8), `HasIPProperty` corollaries, Remark 3.12 change-of-variables IP for `G_{I,⋆}`, `G_{II,⋆}`, and `H_{III,⋆}^B`, and concrete intended-domain non-vacuity witnesses.

### Shared General Prerequisite Added

- `PaperLib/Probability/WeakConvergence/Pushforward.lean`: general weak convergence of pushforward probability measures along functions converging uniformly on compact subsets of an open subset of a proper metric space (used for Lemma 3.2 and Theorem 3.4).

## Result Correspondence

| Paper Item (`sigma25-084.tex`) | Lean Declaration (`Papers.arxiv_2504_21359`) | Module |
| --- | --- | --- |
| Example 2.1 (L128–131) | `trop_ax_pow_add_by_pow_div` | `RationalUltraDiscretization.lean` |
| Proposition 2.2 (`prop:zero-temp limit`, L135–162) | `tendstoUniformlyOn_pos_tropUnscale_comp_posRatFunc`, `tendstoUniformly_tropUnscale_comp_posRatFunc` | `RationalUltraDiscretization.lean` |
| Remark 2.3 (L167–174) | `exists_posPoly_ne_trop_eq`, `exists_posRatFunc_ne_trop_eq` | `RationalUltraDiscretization.lean` |
| Remark 2.4 (L176–180) | `tendstoUniformly_tropUnscale_neg_comp_posRatFunc` | `RationalUltraDiscretization.lean` |
| Proposition 2.5 (L192–197) | `isQYBESolution_tropPair2_of_evalPair2`, `isUnitary_tropPair2_of_evalPair2` | `RationalUltraDiscretization.lean` |
| Proposition 2.6 (`prop:YBZL`, L214–224) | `isParamYangBaxter_tropParamPair`, `isReversibleYangBaxter_tropParamPair` | `RationalUltraDiscretization.lean` |
| Remark 2.7 (L226–231) | `tropPair2_hIIIBFixedRat`, `hIIIBTrop_ne_swap` | `RationalUltraDiscretization.lean` |
| Proposition 2.9 (L331–350) | `isReversibleYangBaxter_gIMap`, `isReversibleYangBaxter_gIIMap`, `isReversibleYangBaxter_gIMap_and_gIIMap` | `QuadrirationalMaps.lean` |
| Remark 2.10 (L353–367) | `hIIPlusMap_conj_invPos_thetaPos_ne`, `not_isParamYangBaxter_twisted_hIIPlusMap` | `QuadrirationalMaps.lean` |
| Theorem 2.12 (`thm:ZT quad maps`, L382–389) | `ultraDiscretized_quadrirational_reversibleYangBaxter` | `UltraDiscreteQuadrirational.lean` |
| Piecewise-linear formulas (L394–414) | `hIPlusTrop_apply`, `gITrop_apply`, `hIIPlusTrop_apply`, `gIITrop_apply`, `hIIIATrop_apply`, `hIIIBTrop_apply` | `QuadrirationalMaps.lean` |
| Remark 2.13 (L418–420) | `tendsto_hIIIBTrop_left_atTop`, `tendsto_gIITrop_left_atTop`, `tendsto_gITrop_left_atTop` (+ `right_atTop`) | `UltraDiscreteQuadrirational.lean` |
| Remark 2.14 (L422–429) | `tropMaxParamPair_hIPlusRat`, `tropMaxParamPair_gIRat` | `QuadrirationalMaps.lean` |
| Remark 2.15 (`rem:bbs`, L431–434) | `neg_hIIIBTrop_neg_intCast`, `isReversibleYangBaxter_bbsLocalMap`, `bijOn_bbsLocalMap_Icc` | `UltraDiscreteQuadrirational.lean` |
| Definition 3.1 (L443–445) | `IsUltraDiscretizationDist` | `Defs.lean` |
| Lemma 3.2 (`lem:convergence`, L449–486) | `tendsto_map_seq_open_euclidean`, `tendsto_map_seq_open_euclidean_subset` | `DistributionLimits.lean` |
| Remark 3.3 (L488–490) | `tendsto_map_seq_posReal_pair` | `DistributionLimits.lean` |
| Theorem 3.4 (`thm:ip`, L494–501) | `ultraDiscretization_preserves_ip`, `ultraDiscretization_preserves_ip_prob` | `DistributionLimits.lean` |
| Proposition 3.5 (`prop:gam`, L518–535) | `isUltraDiscretizationDist_ga_sExp`, `isUltraDiscretizationDist_of_gaMeasure` | `DistributionLimits.lean` |
| Remark 3.6 (L568–570) | `mExpGIGPDFReal_eq_indicator`, `support_mExpGIGMeasure`, `mExpGIGMeasure_eq_cond_sExpMeasure` | `ParametricDistributions.lean` |
| Theorem 3.7 (`thm:trop-dist`, L572–635) | `isUltraDiscretizationDist_gBePrime`, `isUltraDiscretizationDist_kummer`, `isUltraDiscretizationDist_gigParam`, `ultraDiscretization_gBePrime_kummer_gigParam` | `DistributionLimits.lean` |
| Special case `Be'_⋆ = AL` (L637) | `gBePrimeMeasure_one_one_eq_betaPrimeMeasure`, `mExpBMeasure_zero_zero_eq_asymmetricLaplaceMeasure`, `isUltraDiscretizationDist_betaPrime_asymmetricLaplace` | `ParametricDistributions.lean`, `DistributionLimits.lean` |
| Classical `F_Ga` / `F_Exp` IP (L643) | `map_fGaMap_ga_prod`, `indepFun_fGaMap_ga`, `map_fExpMap_sExp_prod`, `indepFun_fExpMap_sExp`, `hasIPProperty_fExpMap` | `PositiveTempIP.lean`, `QuadrirationalIP.lean` |
| Theorem 3.8 (`thm:ip-quad-su`, L651–675) | `indepFun_hIPlusMap_gBePrime`, `indepFun_hIIPlusMap_kummer`, `indepFun_hIIIAMap_gigParam` (+ `map_*_prod`, `hasIPProperty_*`) | `PositiveTempIP.lean` |
| Theorem 3.9 (`thm:ip-quad`, L679–706) | `indepFun_hIPlusTrop_mExpB`, `indepFun_hIIPlusTrop_mExpK`, `indepFun_hIIIATrop_mExpGIG`, `indepFun_ultraDiscretized_quadrirational` (+ `map_*_prod`, `hasIPProperty_*`) | `QuadrirationalIP.lean` |
| Remark 3.12 (L720–722) | `indepFun_gITrop_mExpB`, `indepFun_gIITrop_mExpK`, `indepFun_hIIIBTrop_mExpGIG` (+ `hasIPProperty_*`) | `QuadrirationalIP.lean` |
