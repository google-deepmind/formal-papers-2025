# Domains, Information Frames, Rough Sets: An Equivalence of Categories

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dieter Spreen, *"Domains, Information Frames, Rough Sets: An Equivalence of Categories"* (`arXiv:2502.20991v2`, `cs.LO`/`math.LO`, May 2025).

## Source & Attribution

- **Title**: *Domains, Information Frames, Rough Sets: An Equivalence of Categories*
- **Author(s)**: Dieter Spreen
- **Copyright**: Copyright © 2025 Dieter Spreen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.20991 (`arXiv:2502.20991v2`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Coverage**: All definitions, intermediate lemmas, propositions, theorems, and corollaries in Sections 2–6 of `dom-ifr-rough-rev.tex` (`\label{sect-dom}` through `\label{sect-CFapp}`) are formalized on canonical shared domain-theoretic, rough-set, and category-theoretic carriers (`Mathlib.Order.ScottContinuity`, `Mathlib.CategoryTheory.Equivalence`, `Mathlib.CategoryTheory.ObjectProperty.FullSubcategory`, `PaperLib.Order.Domain.Basis`, and `PaperLib.Order.RoughSet.RelationalApprox`), with the two Case 1 statement discrepancies in Theorem `\label{thm-infdom}` item (1) and Lemma `\label{pn-amint}` formally resolved via counterexamples and sharp repairs under standard Lean axioms. See `## Formalization Notes` below.
- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2502_20991`. General domain-basis interpolation (`Order.IsDomainBasis.exists_between_finset`), L-domain classes (`Order.IsUnpointedLDomain`, `Order.IsLDomain`), and domain categories (`Order.DomainCat`, `Order.AlgebraicDomainCat`, `Order.PointedDomainCat`, `Order.PointedAlgebraicDomainCat`) live in `PaperLib.Order.Domain.Basis`, and relational rough approximation operators (`RoughSet.afterSet`, `RoughSet.lowerApprox`, `RoughSet.upperApprox`) live in `PaperLib.Order.RoughSet.RelationalApprox`.

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2502_20991.lean](Papers/arxiv_2502_20991/) | Umbrella export | Imports all eight modules below |
| [Domains.lean](Papers/arxiv_2502_20991/Domains.lean) | §2 (`sect-dom`) | `IsPointed`, `principalIdeal`, `IsDirectedSubset`, `lem_preordprop_{0,1,2,k,4,5}`, `scottContinuous_iff_directedSup`, `DOM`, `aDOM`, `DOMBot`, `aDOMBot`, `nonvacuity_domains` |
| [InfoFrames.lean](Papers/arxiv_2502_20991/InfoFrames.lean) | §3 (`sect-info`, pt 1) | `InfoFrame`, `InfoFrame.strong_cut`, `InfoFrame.local_interp_{one,two}`, `InfoFrame.IsConservative`, `IsAlgebraic`, `IsStrong`, `IsTruthElement`, `IsGlobalState`, `pn_stsing`, `GlobalState`, `GlobalState.instIsDirectedComplete`, `canonicalState`, `lem_canba_{1,2}`, `pn_app`, `lem_point` |
| [InfoDomCorresp.lean](Papers/arxiv_2502_20991/InfoDomCorresp.lean) | §3 (`sect-info`, pt 2) | `thm_infdom_basis`, `GlobalState.instIsContinuousPreorder`, `thm_infdom_{AL,T}`, `thm_infdom_unpointed_L`, `thm_infdom_L_pointed`, `discreteBoolFrame`, `disproof_thm_infdom_L`, `nonvacuity_thm_infdom_L_pointed`, `frameOfDomain`, `thm_dominf` |
| [ApproximableMaps.lean](Papers/arxiv_2502_20991/ApproximableMaps.lean) | §4 (`sect-appmap`, pt 1) | `ApproximableMap`, `RespectsTruthElements`, `pn_amint_of_parts`, `pn_amint_iff_of_rules`, `pn_amint`, `unitInfoFrame`, `disproof_pn_amint_raw`, `lem_amstrong3`, `lem_amprop_{3,4}`, `InfoFrameCat` (`INF`), `TruthInfoFrameCat` (`INFT`), `DDD`, `lem_funcl`, `appMapOfScottContinuous`, `FFF`, `lem_funci` |
| [DomInfoEquiv.lean](Papers/arxiv_2502_20991/DomInfoEquiv.lean) | §4 (`sect-appmap`, pt 2) | `unitBasisMap`, `counitBasisMap`, `lem_IF_{1..4}`, `etaNatIso`, `pn_etaiso`, `lem_stdir`, `spMap`, `lem_domst`, `stMap`, `lem_invstsp`, `domainFrameOrderIso`, `lem_tau_{1,2}`, `tauNatIso`, `pn_tauiso`, `thm_eqIFDOM`, `cor_eqIFDOM` |
| [RoughSets.lean](Papers/arxiv_2502_20991/RoughSets.lean) | §5 (`sect-rset`) | `GASpace` (using `RoughSet.{afterSet,lowerApprox,upperApprox}`), `lem_rsprop_{1..4}`, `CFApproxSpace`, `IsTopological`, `HasConditionM`, `frameOfCFApproxSpace`, `hasConditionM_of_empty_mem`, `thm_cfa_inf`, `FrameToken`, `cfApproxSpaceOfInfoFrame`, `thm_inf_cfa`, `nonvacuity_cfApproxSpace` |
| [CFRelations.lean](Papers/arxiv_2502_20991/CFRelations.lean) | §6 (`sect-CFapp`, pt 1) | `CFApproxRel`, `lem_cfrelprop_4`, `CFApproxSpaceCat` (`CFA`), `tCFA`, `CFAM`, `tCFAM`, `appMapOfCFApproxRel`, `pn_ar_am`, `CCC`, `lem_funcC`, `cfApproxRelOfAppMap`, `pn_am_ar`, `EEE`, `lem_funcIC` |
| [CFInfoEquiv.lean](Papers/arxiv_2502_20991/CFInfoEquiv.lean) | §6 (`sect-CFapp`, pt 2) | `upsilonRel`, `gammaRel`, `lem_C_{1..4}`, `lem_natrdelt`, `deltaNatIso`, `pn_deltaiso`, `qRel`, `pRel`, `lem_propPQ_{1..4}`, `lem_natrgam`, `gammaNatIso`, `pn_gamiso`, `thm_cfainf`, `cor_subcfainf`, `cor_wx`, `cor_refwx`, `nonvacuity_equiv_chain` |

## Formalization Notes

During formalization of `dom-ifr-rough-rev.tex` (`arXiv:2502.20991v2`) under standard Lean axioms, two statement-level discrepancies were formally verified and resolved via counterexamples and sharp repairs:

1. **Pointedness hypothesis in Theorem `\label{thm-infdom}` item (1) (`\label{thm-infdom-L}`, `dom-ifr-rough-rev.tex:195--198, 396--401, 410--412`, `arXiv:2502.20991v2`)**:
   - Section 2 (`dom-ifr-rough-rev.tex:195--197`) defines an L-domain as a *pointed* domain in which every pair bounded above by $z$ has a least upper bound in $\downarrow z$ (noting at line 198 that pointedness is omitted in `[gh03]`), whereas Definition `\label{dn-infofr}` does not require a truth element and Theorem `\label{thm-infdom}` item (1) states that $\mathcal{D}(\mathbb{A})$ is an L-domain whenever $\mathbb{A}$ is conservative.
   - **Counterexample**: On the two-token discrete conservative information frame `Papers.arxiv_2502_20991.discreteBoolFrame`, `GlobalState discreteBoolFrame` consists of the two incomparable singletons `{false}` and `{true}` and therefore lacks a least element. `Papers.arxiv_2502_20991.disproof_thm_infdom_L` (`InfoDomCorresp.lean`) proves `discreteBoolFrame.IsConservative ∧ ¬ Order.IsLDomain (GlobalState discreteBoolFrame)` under standard Lean axioms (alongside `Order.exists_nontrivial_unpointedLDomain_not_isLDomain` in `PaperLib/Order/Domain/Basis.lean`).
   - **Sharp repairs**: `Papers.arxiv_2502_20991.thm_infdom_unpointed_L` proves `Order.IsUnpointedLDomain (GlobalState A)` for every conservative information frame `A` (the `[gh03]` convention, as used in `[sp21, Theorem 11]`), and `Papers.arxiv_2502_20991.thm_infdom_L_pointed` proves `Order.IsLDomain (GlobalState A)` when `A` is conservative and admits a truth element `t` (with nontrivial witness `Papers.arxiv_2502_20991.nonvacuity_thm_infdom_L_pointed`). No downstream category equivalences depend on `\label{thm-infdom-L}`.

2. **Closure hypotheses in Lemma `\label{pn-amint}` (`dom-ifr-rough-rev.tex:483--492`, `arXiv:2502.20991v2`)**:
   - Lemma `\label{pn-amint}` states that for *any* family $(H_i)_{i \in A}$ with $H_i \subseteq \mathrm{Con}_i \times A'$, Condition `\label{dn-am-5}` is equivalent to Conditions `\label{pn-amint-1}` and `\label{pn-amint-2}` (whereas `[sp21, Lemma 25]` assumes the remaining approximable-mapping closure rules).
   - **Counterexample**: On the one-token frame `Papers.arxiv_2502_20991.unitInfoFrame` (`carrier := Unit`, `con _ := Set.univ`, `entails _ _ _ := True`), the raw relation family `R _ X _ := X = {()}` satisfies `R i X b → X ∈ con i` and Condition `\label{dn-am-5}`, yet violates Condition `\label{pn-amint-2}` at `X = ∅, F = ∅`. `Papers.arxiv_2502_20991.disproof_pn_amint_raw` (`ApproximableMaps.lean`) formally proves this counterexample under standard Lean axioms.
   - **Sharp repairs**: `Papers.arxiv_2502_20991.pn_amint_of_parts` proves the converse implication `(1) ∧ (2) → (e)` for any raw relation family, `Papers.arxiv_2502_20991.pn_amint_iff_of_rules` proves the full equivalence assuming Conditions `\label{dn-am-1}`, and `\label{dn-am-4}`, and `Papers.arxiv_2502_20991.pn_amint` instantiates it for every `ApproximableMap`. All downstream proofs apply `pn_amint` to genuine approximable mappings.

## Typographical and Notational Notes

In `dom-ifr-rough-rev.tex`, four minor typographical/shorthand conventions are disambiguated transparently in the Lean signatures:

1. `dom-ifr-rough-rev.tex:734`: `\DDD(\FFF(f))(x)` identifies $x \in D$ with $\mathrm{st}_{\mathbb{D}}(x) \in |\FFF(\mathbb{D})|$, formalized via `mem_mapStateOfAppMap_stMap_iff` and `lem_tau_1`.
2. `dom-ifr-rough-rev.tex:857`: `\{F\}` in $\textsc{Con}_F = \{F\} \cup \mathcal{P}_{\mathrm{fin}}(\dots)$ denotes `{{F}}` (as confirmed by lines 894, 1196, and 1212, since $\textsc{Con}_F \subseteq \mathcal{P}_{\mathrm{fin}}(\mathfrak{F})$), formalized as `{F}` of type `Finset U.family`.
3. `dom-ifr-rough-rev.tex:1482`: the proof cites `pn-amint(2)` for splitting the domain side of $X H_a (\{b\} \cup Y)$, where `pn-amint(1)` is the domain-splitting clause (`(pn_amint H).1`).
4. `dom-ifr-rough-rev.tex:1519`: writes `"CA-approximation spaces"` for `"CF-approximation spaces"`.
