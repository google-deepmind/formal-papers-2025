# Cyclic Counterfactuals under Shift-Scale Interventions (`arXiv:2510.25005v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of every compiled definition, theorem, proposition, remark, worked example, and appendix theorem in Saptarshi Saha, Dhruv Vansraj Rathore, and Utpal Garain, *"Cyclic Counterfactuals under Shift-Scale Interventions"* (`arXiv:2510.25005v2`, main LaTeX source `neurips_2025.tex`).

All declarations and proofs are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero conjecture axioms.

## Source & Attribution

- **Title**: *Cyclic Counterfactuals under Shift-Scale Interventions*
- **Author(s)**: Saptarshi Saha, Dhruv Vansraj Rathore, Utpal Garain
- **Copyright**: Copyright © 2026 Saptarshi Saha, Dhruv Vansraj Rathore, Utpal Garain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25005 (`arXiv:2510.25005v2`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- **Shared Cyclic SCM Foundation**:
  - `PaperLib/Statistics/Causal/CyclicSCM.lean` (`ProbabilityTheory.CyclicSCM`): canonical Bongers–Forré–Peters–Mooij (2021) cyclic SCM carrier (`IsProductExogenous`, `ofProduct`, `IsSolution`, `Solves`, `IsEndoParent`, `IsExoParent`, `IsParent`, `IsUniquelySolvable`, `IsSimple`, `doIntervene`, `twin`, `twinConst`, `counterfactualLaw`), closure of `IsSimple` under `doIntervene`, `twin`, `twinConst`, and coordinate measurable equivalences, measurable solution-map existence/uniqueness, Fubini non-parent coordinate reduction (`exists_dummy_endo_exo_of_not_isParent`), and a concrete cyclic witness (`exists_cyclicSCM_isSimple_witness`).
- **Paper Modules (`Papers/arxiv_2510_25005/`)** (all declarations inside `namespace Papers.arxiv_2510_25005`, re-exported by `Papers/arxiv_2510_25005.lean`):
  - `ShiftScale.lean`: Shift-scale interventions (Definition 8), twin-network shift-scale interventions and counterfactual law (Definition 9), list/`Fin m` composition algebra, and `PiLp` diagonal-scaling / Lipschitz bounds.
  - `Contraction.lean`: `exMeasure`-agnostic Picard solution maps (`contractionSolutionMap_closed`, `contractionSolutionMap`), Theorem 1 (`thm:contraction_simple`), Theorem 2 (`thm:shift-scale-contraction`), Proposition 1 (`prop:closure_shift_scale`), and Remark 1 (`rem:a_greater_1`).
  - `Concentration.lean`: Global $\ell^p$ and $\ell^2$ Lipschitz constants of the twin solution map, Loewner bound $\Sigma \preceq \sigma^2 I \implies \|\Sigma^{1/2}\|_2 \le \sigma$, Proposition 2 (`prop:subgauss_counterfactual`), and Remark 2 (`rem:lp_version`) including exact evaluation of $\|I\|_{2 \to p}$.
  - `Example.lean`: Section 4 two-variable linear cyclic $(C, I)$ model, factual and interventional Gaussian laws/moments/correlations, twin SCM counterfactual response mapping, and a joint non-vacuity witness (`exists_joint_paper_witness`).
  - `TwinAAP.lean`: Appendix A Theorem 3 (`thm:twin_vs_pearl`) proving equality of conditional distributions between the twin SCM and Pearl's abduction-action-prediction (AAP) procedure, plus `X ~ M` equivalence and a joint non-vacuity witness (`exists_twin_vs_pearl_witness`).

## Paper-to-Lean Correspondence

| Compiled Source Item (`neurips_2025.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Def 1–7 (`simple_scm`, `def:solution`, `def:counterfactual-dist`) | `ProbabilityTheory.CyclicSCM`, `IsProductExogenous`, `IsSolution`, `IsParent`, `IsUniquelySolvable`, `IsSimple`, `doIntervene`, `twin`, `counterfactualLaw` | Canonical cyclic SCM foundations in `PaperLib.Statistics.Causal.CyclicSCM` |
| Def 8 (`def:shift-scale-int`) | `shiftScaleIntervene`, `shiftScaleIntervene_zero_eq_doIntervene` | Covers both `a_i ≠ 0` and `a_i = 0` (`do`-intervention specialization) |
| Def 9 (`def:shift-scale-cf`) | `shiftScaleTwin`, `shiftScaleTwinFirst`, `shiftScaleTwinSecond`, `shiftScaleCounterfactualLaw` | Supports general twin subsets $\tilde{\mathcal{I}} \subseteq \mathcal{I} \sqcup \mathcal{I}$ as well as first/primed specializations |
| Theorem 1 (`thm:contraction_simple`) | `contraction_isUniquelySolvable_of_closed`, `contraction_isSimple_of_closed`, `contraction_isSimple`, `contractionSolutionMap` | Proved on nonempty closed coordinate domains via `ContractingWith.fixedPoint`, Picard measurability, and Fubini non-parent reduction |
| Theorem 2 (`thm:shift-scale-contraction`) | `shiftScaleTwin_contractive`, `twin_shiftScale_isSimple`, `twin_shiftScale_isSimple_of_iSup_le_one`, `twinFirst_shiftScale_isSimple`, `twinSecond_shiftScale_isSimple`, `exists_shiftScaleTwin_solutionMap_and_law`, `shiftScaleTwin_counterfactualLaw_eq` | Preserves global $\kappa$-contraction and simplicity under $|a_j| \le 1$ |
| Proposition 1 (`prop:closure_shift_scale`) | `compShiftScale_eq_shiftScaleIntervene`, `compShiftScale_contractive_and_isSimple`, `compShiftScaleFin_contractive_and_isSimple` | Iterated shift-scale interventions collapse to a single bounded shift-scale intervention |
| Remark 1 (`rem:a_greater_1`) | `shiftScale_isSimple_of_bound`, `shiftScale_isSimple_of_exists_one_le` | Handles $|a_j| \ge 1$ under $\kappa_{\max} = (\max_{j \in \mathcal{A}} |a_j|)\kappa < 1$ |
| Proposition 2 (`prop:subgauss_counterfactual`) | `lipschitzWith_solutionMap_l2`, `norm_toEuclideanCLM_sqrt_le_of_posSemidef_le`, `prop_subgauss_counterfactual_mgf`, `prop_subgauss_counterfactual_tail`, `prop_subgauss_counterfactual_abs_tail` | Uses `exMeasure`-agnostic `contractionSolutionMap` so correlated Gaussian noise $\mathcal{N}(\mu, \Sigma)$ (`Σ.PosSemidef`) requires no product-noise assumption |
| Remark 2 (`rem:lp_version`) | `id2pCLM`, `rem_lp_version_mgf`, `rem_lp_version_tail`, `rem_lp_version_abs_tail`, `opNorm_id_l2_to_lp_of_two_le`, `opNorm_id_l2_to_lp_of_lt_two`, `rem_lp_version_tail_of_le_smul_one` | Exact $\|I\|_{2 \to p}$ evaluation assumes `[Nonempty J]` |
| Section 4 (`eq:toy-scm`–`eq:noise-from-facts`) | `exampleSCM`, `exampleExMeasure_eq_pi`, `exampleSCM_isSimple`, `exampleFactualMean`, `exampleFactualCov`, `exampleFactualCorr`, `exampleFactualApprox`, `exampleIntSCM`, `exampleIntMean`, `exampleIntCov`, `exampleIntCorr`, `exampleIntApprox`, `exampleTwinSCM`, `exampleCFMap`, `exampleCounterfactualLaw_pushforward`, `exists_joint_paper_witness` | Proves exact rational moments/covariances (`![25/16, 9/8]`, `!![5/64, 9/160; 9/160, 29/400]`, `9/√145`, `![85/42, 43/21]`, `!![29/441, 16/441; 16/441, 464/11025]`, `20/29`) together with explicit enclosures verifying all rounded decimal figures in Section 4 |
| Appendix A (`AAP_TwinSCM`, `thm:twin_vs_pearl`, `X ~ M`) | `solutionMap`, `solves_iff_ae_eq_solutionMap`, `map_eq_of_solves`, `abduction_ae_eq_obs`, `twin_vs_pearl_condDistrib`, `twin_vs_pearl_condDistrib_eq`, `twin_vs_pearl_condDistrib_aap_joint`, `twin_vs_pearl_condDistrib_first`, `twin_vs_pearl_of_isProductExogenous`, `exists_twin_vs_pearl_witness` | Both the primed-copy convention (Theorem 3 statement) and first-copy convention (Theorem 3 proof) are proved via `condDistrib` |

## Verification

Built and checked on a single frozen commit using:
- `lake build PaperLib.Statistics.Causal.CyclicSCM`
- `lake exe runLinter --no-build PaperLib.Statistics.Causal.CyclicSCM`
- `lake exe module-system 'Papers.arxiv_2510_25005' PaperLib.Statistics.Causal.CyclicSCM`
- `lake exe axioms --module 'Papers.arxiv_2510_25005' PaperLib.Statistics.Causal.CyclicSCM`

All declarations compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
