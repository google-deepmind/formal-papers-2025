# Formalization of *On some relatively free pro-$p$ groups* (`arXiv:2505.04816`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Dan Segal, *On some relatively free pro-$p$ groups* (`arXiv:2505.04816`, submitted 2025-05-07), proved for every prime $p$ (including $p = 2$) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On some relatively free pro-p groups*
- **Author(s)**: Dan Segal
- **Copyright**: Copyright © 2025 Dan Segal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.04816 (`arXiv:2505.04816v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, and theorem in `main.tex` (Sections 1–4) is formalized in `Papers.arxiv_2505_04816` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. All groups, rings, and first-order interpretations use canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.freeProP p (Fin 2)`, `TauCeti.completedGroupAlgebra`, `TauCeti.IsProP`, `FirstOrder.Language.group`, `FirstOrder.Language.ring`, and `FirstOrder.Language.Interpretation`).

## Module Map & Results

| Paper Location | Lean Module | Key Declarations |
|---|---|---|
| §1 (`Introduction`), §1.1 | [`Defs.lean`](Papers/arxiv_2505_04816/Defs.lean) | `gComm`, `gConj`, `gPow`, `IsFinitelyAxiomatizableAmongProfinite`, `quotientSentence`, `freeProPTwo`, `derivedSubgroup`, `secondDerivedSubgroup`, `centerByMetabelianKernel`, `thirdDerivedSubgroup`, `FreeMetabelianProP`, `FreeCentreByMetabelianProP`, `FreeN2ByAbelianProP` |
| §1.1 Lemma `\ref{xy}`, Eq. `\ref{genD_2modQ}`, §2 Lemma `\ref{prof}` | [`CommutatorTopology.lean`](Papers/arxiv_2505_04816/CommutatorTopology.lean) | `twoGenCommSet_eq_commutator`, `isClosed_commutator_of_isClosed_normal`, `derivedSubgroup_eq_commutator_top`, `centerByMetabelianKernel_eq_commutator`, `secondDerivedSubgroup_eq_comm_u_mul_Q`, `isProP_of_prof_criterion` |
| §3.2 Lemma `\ref{SsandSzeta}` (series model) | [`GroupAlgebraNotes.lean`](Papers/arxiv_2505_04816/GroupAlgebraNotes.lean) | `SSeries`, `QSeries`, `psi`, `psi_mul_zeta`, `psi_gamma`, `skewSym_inter_zeta`, `mem_skewSym_inter_zeta_iff` |
| §3.1 Iwasawa coordinates & §3.2 Lemma `\ref{RsmeetDelta}` | [`IwasawaCoordinates.lean`](Papers/arxiv_2505_04816/IwasawaCoordinates.lean) | `mvIwasawaAlgEquiv`, `abelianQuotTopEquiv`, `iwasawaTwoMvPowerSeriesEquiv`, `iwasawaTwoProdMvPowerSeriesEquiv`, `completedGroupAlgebra_skewSym_inter_tau_add_zeta` |
| §3.2 Lemmas `\ref{SsandSzeta}` (general action) & `\ref{RsmeetDelta}` (set eq.) | [`SkewSymIntersections.lean`](Papers/arxiv_2505_04816/SkewSymIntersections.lean) | `freeAbelianTwoSwap`, `prodContinuousMulEquiv`, `completedGroupAlgebra_skewSym_inter_zeta`, `completedGroupAlgebra_skewSym_inter_tau_add_zeta_eq` |
| §3.1 Lemma `\ref{Sasmodule}` | [`ModuleStructure.lean`](Papers/arxiv_2505_04816/ModuleStructure.lean) | `QuotientD1D2`, `QuotientD2D3`, `moduleQuotientD1D2`, `moduleQuotientD2D3`, `DiagIwasawaTwo`, `diagIwasawaTwo_torsionFree`, `diagIwasawaTwo_inter_zeta_tau`, `diagIwasawaTwo_iInter_sub_one_eq_zero` |
| §1.1 / §3.1 Proposition `\ref{P1}`(i) | [`CyclicModule.lean`](Papers/arxiv_2505_04816/CyclicModule.lean) | `uBar`, `freeCyclicActionEquiv` |
| §3.1 Proposition `\ref{KZprop}` (construction & image) | [`KZEmbedding.lean`](Papers/arxiv_2505_04816/KZEmbedding.lean) | `commBracket`, `kzTheta`, `kzTheta_commBracket`, `kzTheta_smul`, `continuous_kzTheta`, `range_kzTheta` |
| §3.1 Proposition `\ref{KZprop}` (injectivity) | [`KZInjectivity.lean`](Papers/arxiv_2505_04816/KZInjectivity.lean) | `kzTheta_injective` |
| §2 First-order sentences (A1–A4, B1–B5, C1–C3, $\gamma$) | [`FirstOrderSentences.lean`](Papers/arxiv_2505_04816/FirstOrderSentences.lean) | `twoGenRankSentence`, `centerSqNeOneSentence`, `axiomA4Sentence`, `gammaSentence`, `axiomB2Sentence`–`axiomB5Sentence`, `axiomC1Sentence`–`axiomC3Sentence`, `quotientCenterSentence` |
| §1.1 Prop. `\ref{P1}`(ii)–(v), Prop. `\ref{P2,CXN}`, §3.1 Lemma `\ref{keylem}`, Prop. `\ref{MxiintersectMeta}` | [`PropositionProofs.lean`](Papers/arxiv_2505_04816/PropositionProofs.lean) | `quotientD2D3_inter_zeta`, `quotientD2D3_inter_zeta_iff`, `range_kzTheta_inter_diagZeta`, `quotientD2D3_inter_delta`, `quotientD2D3_inter_delta_iff`, `range_kzTheta_inter_delta`, `prop_P1_ii`, `prop_MxiintersectMeta`, `prop_P1_iii_M1`, `prop_P1_iii_set_M1`, `prop_P1_iii_set_M2`, `prop_P1_iv_M1`, `prop_P1_iv_M2`, `prop_P1_v`, `starInv`, `augPi`, `subgroupC`, `subgroupN`, `subgroupC_inf_subgroupN`, `sq_mem_subgroupC_mul_subgroupN`, `centralizer_commU_mod_Q_iff_subgroupC`, `centralizer_mod_Q_iff_subgroupN` |
| §2 Theorem `\ref{meta}` (sentence syntax) | [`MetabelianFA.lean`](Papers/arxiv_2505_04816/MetabelianFA.lean) | `metabelianFAFormula`, `metabelianFASentence`, `realize_metabelianFASentence_iff` |
| §2 Theorem `\ref{meta}` (forward direction) | [`MetabelianForward.lean`](Papers/arxiv_2505_04816/MetabelianForward.lean) | `isProP_freeMetabelianProP`, `realize_metabelianFASentence_freeMetabelianProP` |
| §2 Theorem `\ref{meta}` (reverse direction) | [`MetabelianReverse.lean`](Papers/arxiv_2505_04816/MetabelianReverse.lean) | `nonempty_continuousMulEquiv_freeMetabelianProP_of_realize` |
| §2 Theorem `\ref{meta}` & Theorem `\ref{mainthm}` (part 1: $F/Q$) | [`CentreByMetabelian.lean`](Papers/arxiv_2505_04816/CentreByMetabelian.lean) | `isFinitelyAxiomatizableAmongProfinite_freeMetabelianProP`, `center_freeMetabelianProP_eq_bot`, `center_freeCentreByMetabelianProP_eq`, `centreByMetabelianProPSentence`, `centreByMetabelianFASentence`, `realize_centreByMetabelianFASentence_freeCentreByMetabelianProP`, `nonempty_continuousMulEquiv_freeCentreByMetabelianProP_of_realize`, `isFinitelyAxiomatizableAmongProfinite_freeCentreByMetabelianProP` |
| §1 & §2 Theorem `\ref{mainthm}` (part 2: $F/D_3$ & combined theorem) | [`MainTheorem.lean`](Papers/arxiv_2505_04816/MainTheorem.lean) | `isProP_freeN2ByAbelianProP`, `eq_bot_of_p1_p2`, `n2ByAbelianProPSentence`, `n2ByAbelianFASentence`, `realize_n2ByAbelianFASentence_freeN2ByAbelianProP`, `nonempty_continuousMulEquiv_freeN2ByAbelianProP_of_realize`, `isFinitelyAxiomatizableAmongProfinite_freeN2ByAbelianProP`, `theorem_mainthm` |
| §4 (`Appendix: Interpreting R`) | [`Interpretability.lean`](Papers/arxiv_2505_04816/Interpretability.lean) | `interpCoordMap`, `interpDomainFormula`, `interpEqFormula`, `interpZeroFormula`, `interpOneFormula`, `interpAddFormula`, `interpNegFormula`, `interpSubgroupCFormula`, `interpSubgroupNFormula`, `interpStarFormula`, `interpTwistedMulFormula`, `interpMulFormula`, `starLanguage`, `ringWithStarLanguage`, `starRingIwasawaAlgebraTwo`, `interpParams`, `iwasawaDomainFormula`, `iwasawaEquivFormula`, `iwasawaRingFunFormula`, `iwasawaRingWithStarInterpretation`, `iwasawaRingWithStar_isInterpretableIn_freeCentreByMetabelianProP`, `iwasawaRingWithStar_interpretable_in_freeCentreByMetabelianProP` |

## Verification

Verified on frozen `HEAD` under `--Werror` with scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2505_04816'`, and `lake exe axioms --module 'Papers.arxiv_2505_04816'`.
