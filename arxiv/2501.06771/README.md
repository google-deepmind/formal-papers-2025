# Modularity of Preferential Attachment Graphs (`arXiv:2501.06771v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Modularity of preferential attachment graphs* by Katarzyna Rybarczyk and Małgorzata Sulkowska (`arXiv:2501.06771v4`, `modularity_PA.tex`).

## Source & Attribution

- **Title**: *Modularity of preferential attachment graphs*
- **Author(s)**: Katarzyna Rybarczyk, Małgorzata Sulkowska
- **Copyright**: Copyright © 2026 Katarzyna Rybarczyk, Małgorzata Sulkowska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.06771 (`arXiv:2501.06771v4`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All paper declarations live inside `namespace Papers.arxiv_2501_06771` and build on canonical shared carriers (`PaperLib.Combinatorics.Graph.Modularity`, `PaperLib.Probability.Combinatorics.PreferentialAttachment`, and `PaperLib.Probability.Martingale.{Azuma,Concentration,Transform.Isometry}`).
- All 27 compiled mathematical items (`Definition`, `Lemma`, `Theorem`, `Corollary`, and `Conjecture` statements/resolutions) plus the accompanying asymptotic and numeric threshold remarks in `modularity_PA.tex` are formalized; the open `Θ(1 / √h)` scaling conjecture (`conj:mod_theta`) is represented as an explicit predicate `PreferentialAttachmentModularityThetaConjecture` and connected via a conditional bridge theorem `Papers.arxiv_2501_06771.modularity_paGraph_vanishes_of_thetaConjecture`, whereas vanishing modularity (`conj:mod->0`) is proved unconditionally.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `ProbabilityTheory.PreferentialAttachmentModularityThetaConjecture` (open conjecture `conj:mod_theta` passed explicitly to `Papers.arxiv_2501_06771.modularity_paGraph_vanishes_of_thetaConjecture`).

## Formalization Notes

None.

## Module Map

- [Papers/arxiv-2501.06771.lean](Papers/arxiv_2501_06771/): root umbrella module publicly importing all 13 paper modules.
- [MeasureDefs.lean](Papers/arxiv_2501_06771/MeasureDefs.lean): arrival-time weights `coeffC`, indicators `indDelta`, `prefixSet`, measure `muMeasure`, rate functions `gVol`, `gVolBar`, `gEdge`, `fMod`, `bEps`, asymptotics (`gVol_isEquivalent`, `fMod_isEquivalent`), and numeric thresholds (`fMod_div_sqrt_lt_one`, `corMain_bound_lt_one`).
- [AnalyticEstimates.lean](Papers/arxiv_2501_06771/AnalyticEstimates.lean): Robbins' Stirling bounds, two-sided `coeffC` bounds, `muMeasure` bounds, Boas–Wrench harmonic approximation, and weighted indicator sum estimates (`lemma:only_delta`, `lemma:Zi_first_part`, `lemma:Zi_second_part`).
- [MartingaleInequalities.lean](Papers/arxiv_2501_06771/MartingaleInequalities.lean): Azuma–Hoeffding and Warnke–Freedman concentration inequalities with non-vacuity witness `exists_martingale_azuma_freedman_witness`.
- [Modularity.lean](Papers/arxiv_2501_06771/Modularity.lean): Dinh–Thai `k`-part coarsening (`lemma:only2parts`), subset-discrepancy bound (`cor:mod_upperbound`), deterministic edge-expansion upper bound (`thm:Prokh_Gnh_modularity`), and finite multigraph witnesses.
- [Martingales.lean](Papers/arxiv_2501_06771/Martingales.lean): preferential attachment filtration `paFiltration`, conditional expectation and variance formulas, and the rescaled volume martingale `volMartingale` (`lemma:Z^t_martingale`).
- [EdgeMartingales.lean](Papers/arxiv_2501_06771/EdgeMartingales.lean): internal-edge and cut-edge processes `treeInnerEdgeProcess`, `treeCutEdgeProcess`, predictable drifts `innerEdgeDrift`, `cutEdgeDrift`, and martingales `innerEdgeMartingale`, `cutEdgeMartingale` (`lemma:X^t_martingale`).
- [VolumeConcentration.lean](Papers/arxiv_2501_06771/VolumeConcentration.lean): exponential tail bounds and uniform high-probability concentration for subset volumes across horizons and mini-vertex steps (`thm:vol_concentration_all`, `cor:vol_conc_for_all_i`, `thm:vol_concentration`, `lemma:Zis_all_concentrated`).
- [DriftConcentration.lean](Papers/arxiv_2501_06771/DriftConcentration.lean): Azuma–Hoeffding subset edge-drift concentration (`lemma:XM_as_Zis`) and deterministic `(E ∩ V) → H` reductions for internal and cut edges.
- [MainTheorem.lean](Papers/arxiv_2501_06771/MainTheorem.lean): high-probability `innerEdges` and `edgesBetween` concentration (`thm:edges_concentration`, `thm:edges_between_concentration`), main modularity upper bound (`thm:main`), explicit decimal corollary (`cor:main`), resolution of `conj:mod->0`, conditional `conj:mod_theta` bridge, and joint `h = 850` non-vacuity witness.
- [PairGreedyGain.lean](Papers/arxiv_2501_06771/PairGreedyGain.lean): two-part modularity identity, online sequential pair-greedy partition `pairGreedyPartition`, cut-edge gain lower bound, and pair-level Azuma concentration.
- [GreedyVolume.lean](Papers/arxiv_2501_06771/GreedyVolume.lean): greedy mini-vertex cardinality/volume invariants, block residual bounds, and prefix-to-full-horizon volume discrepancy bounds.
- [GreedyImbalance.lean](Papers/arxiv_2501_06771/GreedyImbalance.lean): rescaled greedy volume-imbalance martingale decomposition, telescoping identity, Azuma tail bound, and Markov residual tail bound.
- [ProkhorenkovaBounds.lean](Papers/arxiv_2501_06771/ProkhorenkovaBounds.lean): deterministic and whp expansion upper bound and unconditional whp `Ω(1 / √h)` lower bound (`thm:Prokh_Gnh_modularity`).

## Source-to-Lean Correspondence

| TeX Label / Item (`modularity_PA.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| `def:modularity` (L180–190) | `Graph.modularityScore`, `Graph.modularity`, `Graph.modularity_lt_one` | `PaperLib.Combinatorics.Graph.Modularity` |
| `thm:Prokh_Gnh_modularity` (L197–207) | `modularity_le_one_sub_min_edgeExpansion`, `modularity_paGraph_le_one_sub_min_edgeExpansion`, `tendsto_prob_modularity_le_one_sub_min_edgeExpansion`, `exists_pos_tendsto_prob_div_sqrt_le_modularity` | `Modularity.lean`, `ProkhorenkovaBounds.lean` |
| `conj:mod->0` (L209–211) | `modularity_paGraph_vanishes` | `MainTheorem.lean` |
| `conj:mod_theta` (L212–214) | `PreferentialAttachmentModularityThetaConjecture`, `modularity_paGraph_vanishes_of_thetaConjecture` | `PaperLib.Probability.Combinatorics.PreferentialAttachment`, `MainTheorem.lean` |
| `thm:main` (L217–234, L1267–1306) | `fMod`, `gVol`, `modularity_paGraph_upper_bound` | `MeasureDefs.lean`, `MainTheorem.lean` |
| Remarks (L236–249) | `fMod_isEquivalent`, `tendsto_fMod_div_sqrt_zero`, `fMod_div_sqrt_lt_one` (`h ≥ 810`), `corMain_bound_lt_one` (`h ≥ 847`) | `MeasureDefs.lean` |
| `cor:main` (L241–246, L1310–1312) | `modularity_paGraph_decimal_upper_bound` | `MainTheorem.lean` |
| `def:mu_delta_c` (L274–286) | `coeffC`, `indDelta`, `prefixSet`, `muMeasure` | `MeasureDefs.lean` |
| `thm:vol_concentration` (L297–304) | `vol_concentration` | `VolumeConcentration.lean` |
| `thm:edges_concentration` (L306–319, L1053–1119) | `gEdge`, `innerEdges_sub_muMeasure_sq_eventually`, `edges_concentration` | `MeasureDefs.lean`, `DriftConcentration.lean`, `MainTheorem.lean` |
| `thm:edges_between_concentration` (L321–330, L1120) | `edgesBetween_sub_muMeasure_eventually`, `edges_between_concentration` | `DriftConcentration.lean`, `MainTheorem.lean` |
| `lemma:Azuma` (L371–381) | `azuma_hoeffding_inequality`, `azuma_hoeffding_inequality_of_le`, `azuma_hoeffding_inequality_Icc`, `azuma_hoeffding_abs_inequality_Icc` | `MartingaleInequalities.lean` |
| `lemma:Freedman` (L385–390) | `maxMartingaleInc`, `cumCondVar`, `freedman_inequality`, `freedman_inequality_Icc`, `freedman_neg_inequality_Icc`, `freedman_abs_inequality_Icc` | `MartingaleInequalities.lean` |
| `lemma:Stirling` (L395–400) | `stirling_approximation` | `AnalyticEstimates.lean` |
| `lemma:ct` (L402–407) | `coeffC_bounds` | `AnalyticEstimates.lean` |
| `lemma:mu` (L420–425) | `muMeasure_prefixSet_eq_muMeasure`, `muMeasure_prefixSet_le`, `muMeasure_le_sqrt_add_half`, `abs_muMeasure_univ_sub_sqrt_le`, `abs_muMeasure_sub_of_pair_partition` | `AnalyticEstimates.lean` |
| `lemma:harmonic` (L452–458) | `harmonic_approximation` | `AnalyticEstimates.lean` |
| `lemma:only_delta` (L460–465) | `abs_sum_indDelta_div_sub_le`, `sum_indDelta_div_sub_isBigO` | `AnalyticEstimates.lean` |
| `lemma:Zi_first_part` (L505–510) | `abs_sum_indDelta_sqrt_muMeasure_sub_le`, `sum_indDelta_sqrt_muMeasure_sub_isBigO` | `AnalyticEstimates.lean` |
| `lemma:Zi_second_part` (L552–557) | `sum_indDelta_mul_sub_one_div_le` | `AnalyticEstimates.lean` |
| `lemma:Z^t_martingale` (L572–581) | `treeVolProcess`, `volMartingale`, `martingale_volMartingale`, `abs_volMartingale_sub_le`, `condVar_volMartingale_sub_le` | `Martingales.lean` |
| `thm:vol_concentration_all` (L628–638) | `exists_vol_concentration_all`, `vol_concentration_all` | `VolumeConcentration.lean` |
| `cor:vol_conc_for_all_i` (L756–769) | `vol_concentration_for_all_i` | `VolumeConcentration.lean` |
| `lemma:Zis_all_concentrated` (L812–822) | `vol_concentration_all_steps_treeVolProcess`, `vol_concentration_all_steps` | `VolumeConcentration.lean` |
| `lemma:X^t_martingale` (L902–914) | `treeInnerEdgeProcess`, `innerEdgeDrift`, `innerEdgeMartingale`, `martingale_innerEdgeMartingale`, `innerEdgeDrift_eq`, `abs_innerEdgeMartingale_sub_le`, `treeCutEdgeProcess`, `cutEdgeDrift`, `cutEdgeMartingale`, `martingale_cutEdgeMartingale`, `cutEdgeDrift_eq`, `abs_cutEdgeMartingale_sub_le` | `EdgeMartingales.lean` |
| `lemma:XM_as_Zis` (L958–972) | `innerEdges_sub_drift_prob_ge`, `innerEdges_sub_drift_concentration`, `edgesBetween_sub_drift_prob_ge`, `edgesBetween_sub_drift_concentration` | `DriftConcentration.lean` |
| `lemma:only2parts` (L1236–1245) | `modularity_le_div_mul_sSup_ncard_le`, `modularity_le_two_mul_sSup_ncard_le_two` | `Modularity.lean` |
| `cor:mod_upperbound` (L1247–1252) | `modularity_le_four_mul_sSup`, `modularity_le_max_zero_four_mul_sSup`, `modularity_le_four_mul_of_forall_subset` | `Modularity.lean` |
| Non-vacuity witnesses | `exists_martingale_azuma_freedman_witness`, `modularity_banana_coarsening_witness`, `exists_loop_multigraph_modularity_expansion_witness`, `exists_paGraph_concentration_and_nontrivial_modularity_witness` | `MartingaleInequalities.lean`, `Modularity.lean`, `MainTheorem.lean` |
