# Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J.-R. Chazottes, T. Kucherenko, and A. Quas, *Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts* (`arXiv:2504.20881v1`).

## Formalization Notes

This document records two minor, repairable edge-case discrepancies identified during the Lean 4 formalization of J.-R. Chazottes, T. Kucherenko, and A. Quas, *Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts* (`arXiv:2504.20881v1`, source file `Freezing-on-higher-dimensional-subshifts-for-arXiv.tex`). Both discrepancies are accompanied by formal counterexamples and sharp amended theorems proved under standard Lean axioms.

### 1. Scale $i = 0$ Symbol Count in Lemma 3.9 and Theorem 3.6

- **Location**: Lemma 3.9 (`\label{lem:hest}`, `Freezing-on-higher-dimensional-subshifts-for-arXiv.tex:1091-1098`) and Theorem 3.6 (`\label{thm:existence}`, `Freezing-on-higher-dimensional-subshifts-for-arXiv.tex:963-980`) in `arXiv:2504.20881v1`.
- **Note**: In the dyadic tiling decomposition, the scale-$0$ anchor set $E_0$ consists of configurations whose $1 \times \dots \times 1$ tile at the origin is *not* forced to be admissible in $X_0$ (when $X_0$ does not use every symbol of the alphabet $\mathcal{A}$, i.e., $|\mathcal{L}_1(X_0)| < |\mathcal{A}|$). Partitioning $E_0$ according to the symbol at the origin therefore produces up to $|\mathcal{A}|$ pieces rather than $n_0 = |\mathcal{L}_1(X_0)|$ pieces. When $|\mathcal{A}|$ is large relative to $n_0$, the verbatim bound in Lemma 3.9 fails, and a sequence $(a_j)$ satisfying the verbatim inequality of Theorem 3.6 need not achieve $P(\phi) = h_{\mathrm{top}}(X_0)$ at $\beta = 1$ (condition (2) of Proposition 3.5).
- **Formal counterexamples**:
  - `Papers.arxiv_2504_20881.erratum_lem_hest_counterexample` (`Papers/arxiv_2504_20881/Errata.lean`): for $d = 1$, $\mathcal{A} = \mathrm{Fin}\,25$, $X_0 = \{0^{\mathbb{Z}}\}$ (so $n_0 = 1$, $h_{\mathrm{top}}(X_0) = 0$), and $\mu$ the uniform i.i.d. Bernoulli measure on $\{1, \dots, 24\}^{\mathbb{Z}}$, all hypotheses of Lemma 3.9 hold, $\bar\mu(E_0) = 1$, and the verbatim right-hand side equals $3$, whereas $h(\mu) = \log 24 > 3$.
  - `Papers.arxiv_2504_20881.erratum_thm_existence_beta_one_counterexample` (`Papers/arxiv_2504_20881/Errata.lean`): on the same system $(d = 1, \mathcal{A} = \mathrm{Fin}\,25, X_0 = \{0^{\mathbb{Z}}\})$ with an explicit positive decreasing sequence $(a_j) \to 0$ satisfying $a_0 = a_1 = a_2 = 3$ and the verbatim Theorem 3.6 inequality for all $i \in \mathbb{N}_0$, the resulting potential $\phi$ satisfies $P(\phi) \ge \log 24 - 3 > 0 = h_{\mathrm{top}}(X_0)$, so $\mathrm{ES}(\phi) \neq \mathrm{MME}(X_0)$.
- **Adjusted formulations (proved in `Papers/arxiv_2504_20881/DyadicFreezing.lean`)**:
  1. Replacing $n_0$ by $|\mathcal{A}|$ at scale $i = 0$ restores both Lemma 3.9 (`dyadic_entropy_bound_repaired`) and Theorem 3.6 verbatim at $\beta_c \in (0, 1]$ (`thm_existence_repaired`).
  2. Under the assumption $\mathcal{L}_1(X_0) = \mathcal{A}$ (every alphabet symbol occurs in $X_0$), the verbatim Lemma 3.9 and Theorem 3.6 hold as stated (`dyadic_entropy_bound_of_all_symbols`, `thm_existence_of_all_symbols`).
  3. Without changing the verbatim decay bound on $(a_j)$, positive rescaling still yields a freezing phase transition for $\phi$ at some critical inverse temperature $\beta_c > 0$ (`thm_existence_verbatim_freezes`), so Theorem A (`thm_A`) is unaffected.

### 2. Transient Transitions in the Final Sentence of Theorem 5.1

- **Location**: Theorem 5.1 (`\label{thm:one_sided_SFT}`, final sentence, `Freezing-on-higher-dimensional-subshifts-for-arXiv.tex:1660`) in `arXiv:2504.20881v1`.
- **Note**: The final sentence states: *"In particular, if all transitive components of $X_0^+$ have the same entropy then $\phi$ freezes on $X_0^+$."* If $X_0^+$ is a reducible one-step SFT containing transient transitions from one transitive component to another, then every shift-invariant probability measure on $X_0^+$ assigns zero measure to the transient cylinders and is supported on the proper subshift consisting of the union of the transitive components. Consequently, even when all transitive components have equal entropy, $X_0^+$ is not the smallest subshift containing the supports of all measures in $\mathrm{ZTA}(\phi) = \mathrm{MME}(X_0^+)$, so $\phi$ does not freeze on $X_0^+$ in the sense of Definition 2.4.
- **Formal counterexample**:
  - `Papers.arxiv_2504_20881.erratum_thm_one_sided_SFT_last_sentence_counterexample` (`Papers/arxiv_2504_20881/ErrataOneDim.lean`): on $\mathcal{A} = \mathrm{Bool}$, let $X_0^+ = \{x \in \mathrm{Bool}^{\mathbb{N}} : \forall n,\; x_n = \mathrm{true} \to x_{n+1} = \mathrm{true}\}$ (allowed transitions $0 \to 0$, $0 \to 1$, $1 \to 1$) with $a_j = 1/\max(j, 1)$. All hypotheses of Theorem 5.1 hold and both communicating classes $\{0\}$ and $\{1\}$ have topological entropy $0$, yet every invariant probability measure on $X_0^+$ is supported on $\{0^{\infty}, 1^{\infty}\} \subsetneq X_0^+$, so `¬ FreezesOnOneSided X0p (oneSidedPotentialOfSeq X0p a)`.
- **Adjusted formulation (proved in `Papers/arxiv_2504_20881/OneDimSFTComponents.lean` and `OneDimSFTTheorem.lean`)**:
  - Adding the hypothesis that $X_0^+$ is the union of its transitive components (`∀ x ∈ X0p.carrier, ∃ J, Matrix.IsCommunicatingClass (essentialMatrix X0p) J ∧ x ∈ (sftClassSubshift X0p J).carrier`) restores the conclusion that $\phi^+$ freezes on $X_0^+$ (`thm_one_sided_SFT` part 2, witnessed non-vacuously by `witness_thm_one_sided_SFT`).

## Source & Attribution

- **Title**: *Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts*
- **Author(s)**: J. -R. Chazottes, T. Kucherenko, A. Quas
- **Copyright**: Copyright © 2025 J. -R. Chazottes, T. Kucherenko, A. Quas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20881 (`arXiv:2504.20881v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, corollary, and formal remark in `arXiv:2504.20881v1` is formalized inside `namespace Papers.arxiv_2504_20881` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `megatheorem`s. Two minor edge-case discrepancies in the preprint (Lemma 3.9 / Theorem 3.6 at scale `i = 0` when $L_1(X_0) \subsetneq \mathcal{A}$, and the final sentence of Theorem 5.1 when transient transitions connect transitive components) are accompanied by formal counterexamples and sharp amended theorems; see `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2504_20881/`)

- `Papers/arxiv_2504_20881.lean` — Root export module re-exporting all submodules.
- `Papers/arxiv_2504_20881/Defs.lean` — Ultrametric `shiftDist`, `distToSubshift`, `shiftVar`, distance-based potentials `potentialOfSeq`, Definitions 2.1 & 2.4 (`HasFreezingPhaseTransition`, `FreezesOn`), `HasFullSupport`, interactions `ZdInteraction`, Banach spaces `IsInSpaceS`/`IsInSpaceB`, and DLR `IsGibbsState`.
- `Papers/arxiv_2504_20881/Folklore.lean` — Theorem 6.2 (`zdZeroTempAccum_subset_zdMaximizingMeasures`, `tendsto_zdPressureFn_sub_slant_asymptote`, `zdMeasureEntropy_eq_zdResidualEntropy_of_mem_zdZeroTempAccum`), Proposition 6.3 (`prop_affine_parts_pressure`), Proposition 2.3 (`prop_freezing_iff_slant_asymptote`), Remark 2.2 (`disjoint_zdEquilibriumStates_of_hasFreezingPhaseTransition`), Proposition 3.5 (`prop_special_class`), and Proposition 6.4 (`gibbsState_cylinder_lower_bound`, `hasFullSupport_of_isGibbsState`).
- `Papers/arxiv_2504_20881/TilingEntropy.lean` — Finitary equivariant box-tiling Kac identity (`tiling_kac_identity`), tiling entropy upper bound (`zdMeasureEntropy_le_tiling_bound`), and analytic Shannon tail inequalities (`tsum_negMulLog_lt_three_add`, `tsum_negMulLog_lt_one_add`).
- `Papers/arxiv_2504_20881/DyadicOdometer.lean` — Definitions 3.1–3.3 (`ZdTiling`, `IsEquivariantTiling`, `ZdOdometer`), unique ergodicity of the $\mathbb{Z}^d$-odometer, ergodic joining construction (`exists_ergodicJoining`), and Lemma 3.4 (`lem_dyadic_tiling`).
- `Papers/arxiv_2504_20881/DyadicFreezing.lean` — Lemma 3.9 (`dyadic_entropy_bound_repaired`, `dyadic_entropy_bound_of_all_symbols`), Lemma 3.10 (`dyadic_potential_integral_bound`), Theorem 3.6 (`thm_existence_repaired`, `thm_existence_of_all_symbols`, `thm_existence_verbatim_freezes`), and Theorem A (`thm_A`).
- `Papers/arxiv_2504_20881/DyadicInteraction.lean` — Remark 3.7 (`freezingInteraction`, `isInSpaceB_freezingInteraction`, `not_isInSpaceS_freezingInteraction_of_not_summable`, `rem_freezing_Phi`) and Corollary 3.8 (`ConstantBoxSub`, `cor_entropy_gap`).
- `Papers/arxiv_2504_20881/NoGo.lean` — Conditional-entropy editing perturbation and Theorem 4.1 (`hasFullSupport_of_mem_zdEquilibriumStates`).
- `Papers/arxiv_2504_20881/NoGoTheoremB.lean` — Greedy box-replacement construction, Proposition 4.2 (`exists_boxCylinder_null_on_zdMaximizingMeasures`), and Theorem B (`no_freezing_of_summable_var`).
- `Papers/arxiv_2504_20881/NoGoGibbs.lean` — Space-$\mathcal{S}$ full-support equilibrium states (`hasFullSupport_of_mem_zdEquilibriumStates_of_isInSpaceS`), maximizing-measure non-full-support (`exists_boxCylinder_null_on_zdMaximizingMeasures_of_isInSpaceS`), and Theorem B' (`thm_full_support_Gibbs`).
- `Papers/arxiv_2504_20881/OneDimSFT.lean` — One-sided shift distance, potential `oneSidedPotentialOfSeq`, entropy/pressure/freezing predicates, natural-extension bijection (`bijOn_oneSidedProjProb`), and one-sided Proposition 3.5 (`prop_special_class_oneSided`).
- `Papers/arxiv_2504_20881/OneDimSFTMatrix.lean` — One-step SFT characterization (`IsOneStepSFT`, `essentialMatrix`), Perron–Frobenius polynomial-exponential word-growth bound (`oneSidedLanguageCard_le_poly_mul_exp_entropy`), and `oneSidedTopEntropy_eq_log_perronRoot_essentialMatrix`.
- `Papers/arxiv_2504_20881/OneDimSFTComponents.lean` — Communicating-class subshifts (`sftClassSubshift`), Parry Markov measures, and repaired equal-entropy component freezing (`isSmallestOneSidedSubshiftContainingSupports_mme_of_equal_entropy_components`).
- `Papers/arxiv_2504_20881/OneDimSFTTheorem.lean` — Theorem 5.1 (`thm_one_sided_SFT`, both part 1 and the repaired final sentence).
- `Papers/arxiv_2504_20881/OneDimSubshiftPins.lean` — Complexity gap `oneSidedKappa`, Remark 5.4 (`rem_super_pins_tendsto_zero`), pin-sequence subshift `PinSpace`, and Krylov–Bogoliubov shift-invariant pin lift (`exists_pinSpace_invariant_lift`).
- `Papers/arxiv_2504_20881/OneDimSubshiftTiling.lean` — Superpin definitions (`IsSuperpinAtZero`, `SuperpinTile`), almost-sure superpin tiling coverage (`superpinTile_ae_cover`), potential bound (`superpinTile_potential_le`), and binary-expansion pattern count bound (`superpinTile_exists_pattern_finset`).
- `Papers/arxiv_2504_20881/OneDimSubshift.lean` — Theorem 5.3 (`thm_super_pins`), Corollary 5.5 (`cor_Thue_Morse`), and joint non-vacuity witness (`witness_thm_super_pins_and_cor_Thue_Morse`).
- `Papers/arxiv_2504_20881/Errata.lean` — Counterexamples for Note 1 (`erratum_lem_hest_counterexample`, `erratum_thm_existence_beta_one_counterexample`) and joint non-vacuity witnesses for Theorems A, 3.6, B, and B' (`witness_thm_A_and_existence`, `witness_thm_B_and_Gibbs`).
- `Papers/arxiv_2504_20881/ErrataOneDim.lean` — Counterexample for Note 2 (`erratum_thm_one_sided_SFT_last_sentence_counterexample`) and joint non-vacuity witness for Theorem 5.1 (`witness_thm_one_sided_SFT`).

### Shared Library Leaves (`PaperLib/`)

- `PaperLib/Dynamics/SymbolicDynamics/ZdEntropy.lean` — $\mathbb{Z}^d$ full-shift and subshift topological and measure-theoretic entropy, multidimensional Fekete limit, entropy bounds, affinity, and uniform Bernoulli MME uniqueness.
- `PaperLib/Dynamics/ThermodynamicFormalism/ZdInvariantMeasures.lean` — Weak-* compactness and convexity of $\mathbb{Z}^d$-shift-invariant probability measures, Krein–Milman ergodicity of extreme points, upper semicontinuity of entropy, and the multidimensional variational principle.
- `PaperLib/Dynamics/ThermodynamicFormalism/ZdPressure.lean` — Pressure function, equilibrium states, maximizing measures, residual entropy, zero-temperature accumulation points, convexity, and Lipschitz continuity.

## Main Results Correspondence

| Paper Reference (`arXiv:2504.20881v1`) | Lean Declaration (`Papers.arxiv_2504_20881.*`) |
| --- | --- |
| Definition 2.1 (`def:FPT`) | `HasFreezingPhaseTransition` |
| Remark 2.2 (`rem:ESdisjoint`) | `disjoint_zdEquilibriumStates_of_hasFreezingPhaseTransition` |
| Proposition 2.3 (`prop:freezing=slant-asymptote`) | `prop_freezing_iff_slant_asymptote` |
| Definition 2.4 | `FreezesOn`, `FreezesOnAt` |
| Theorem A (`thm:A`) | `thm_A` |
| Theorem B (`thm:full_support`) | `no_freezing_of_summable_var` |
| Theorem B' (`thm:full_support_Gibbs`) | `thm_full_support_Gibbs` |
| Definitions 3.1–3.3 | `ZdTiling`, `IsEquivariantTiling`, `ZdOdometer` |
| Lemma 3.4 (`lem:tiling`) | `lem_dyadic_tiling` |
| Proposition 3.5 (`lem:special-class`) | `prop_special_class` |
| Theorem 3.6 (`thm:existence`) | `thm_existence_repaired`, `thm_existence_of_all_symbols`, `thm_existence_verbatim_freezes` (see `## Formalization Notes`) |
| Remark 3.7 (`rem:freezing-Phi`) | `rem_freezing_Phi` |
| Corollary 3.8 (`cor:entropy_gap`) | `cor_entropy_gap` |
| Lemma 3.9 (`lem:hest`) | `dyadic_entropy_bound_repaired`, `dyadic_entropy_bound_of_all_symbols` (see `## Formalization Notes`) |
| Lemma 3.10 (`lem:phiest`) | `dyadic_potential_integral_bound` |
| Theorem 4.1 (`nogo-thm`) | `hasFullSupport_of_mem_zdEquilibriumStates` |
| Proposition 4.2 (`prop:notfullsupp`) | `exists_boxCylinder_null_on_zdMaximizingMeasures` |
| Theorem 5.1 (`thm:one_sided_SFT`) | `thm_one_sided_SFT` (see `## Formalization Notes`) |
| Theorem 5.3 (`thm:super-pins`) | `thm_super_pins` |
| Remark 5.4 | `rem_super_pins_tendsto_zero` |
| Corollary 5.5 (`cor:Thue-Morse`) | `cor_Thue_Morse` |
| Theorem 6.2 (`thm:folklore`) | `zdZeroTempAccum_subset_zdMaximizingMeasures`, `tendsto_zdPressureFn_sub_slant_asymptote`, `zdMeasureEntropy_eq_zdResidualEntropy_of_mem_zdZeroTempAccum` |
| Proposition 6.3 (`prop:affine-parts-pressure`) | `prop_affine_parts_pressure` |
| Proposition 6.4 (`lbGm`) | `gibbsState_cylinder_lower_bound`, `hasFullSupport_of_isGibbsState` |
