# Formalization of `arXiv:2502.17760`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dongwei Chen, *Probabilistic Dual Frames and Minimization of Dual Frame Potentials* (`arXiv:2502.17760`, *Journal of Fourier Analysis and Applications*, 2026, DOI `10.1007/s00041-025-10227-x`), formalizing `JFAA_25034FIN.tex`.

## Source & Attribution

- **Title**: *Probabilistic Dual Frames and Minimization of Dual Frame Potentials*
- **Author(s)**: Dongwei Chen
- **Copyright**: Copyright © 2026 Dongwei Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17760 (`arXiv:2502.17760v2`); DOI: https://doi.org/10.1007/s00041-025-10227-x; Journal of Fourier Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, remarks, and Wasserstein identities in `JFAA_25034FIN.tex` (`arXiv:2502.17760`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars and no open-conjecture assumptions.

- **Carrier reuse**: All statements are built directly on canonical finite-dimensional real inner product spaces (`InnerProductSpace ℝ E`, `FiniteDimensional ℝ E`), canonical `MeasureTheory` Borel probability measures, `PaperLib.MeasureTheory.OptimalTransport.ProbabilisticFrame` (`HasProbFrameBounds`, `IsProbFrame`, `IsTightProbFrame`, `probFrameOp`), `TauCeti.MeasureTheory.OptimalTransport` (`IsCoupling`, `HasFiniteMoment`, `graphPlan`, `wassersteinEDist`), and `TauCeti.Analysis.InnerProductSpace.Frame` (`frameOperator`).
- **Higher-order $p$-potentials ($p > 1$)**: Because the paper assumes only $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^n)$ (finite second moment) without assuming finite $2p$-th moment, Lemma 2.4, Corollaries 3.6 and 3.8, and Examples 3.1 and 3.2 are formalized first via the extended-nonnegative Lebesgue integral `probDualFramePotentialENN` (`∫⁻` in `ℝ≥0∞`, which takes value `⊤` if non-integrable rather than defaulting to `0`), together with real Bochner-integral corollaries under explicit `Integrable` hypotheses.
- **Converse equality condition in Theorem 3.7**: As documented in [Formalization Notes](#formalization-notes), the converse (`←`) equality condition in Theorem 3.7 (`dualframepotential2`) fails as literally stated for non-optimal frame bounds $0 < A < B$. We formalize a concrete counterexample (`Papers.arxiv_2502_17760.theorem_3_7_literal_iff_counterexample`) and prove both sharp repairs: under arbitrary bounds $0 < A \le B$ (`probDualFramePotential_eq_ratio_mul_finrank_iff`, requiring $A = B$) and under optimal frame bounds (`probDualFramePotential_eq_ratio_mul_finrank_iff_of_optimal`). All downstream results (including Corollary 3.8, which uses only the valid forward implication) are proved unconditionally.
- **Section 4 open questions**: Section 4 (`Concluding Questions`) notes open problems concerning non-even $p$-frame and $p$-dual frame potential minimizers (including the conjecture of Bilyk–Glazyrin–Matzke–Park–Vlasiuk for non-even $p > 0$ on $\mathbb{S}^{n-1}$); all mathematical identities proved or stated in Section 4 (Proposition 4.1 and the unit-sphere Wasserstein integral representations) are formalized and proved in full.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2502_17760/Defs.lean` | Core definitions and API: second moments, Bessel probability measures, optimal frame bounds, continuous frames, cross-frame operators, probabilistic dual frames, canonical dual operator and measure, pushforward dual frames, dual frame potentials, finite dual frames, and hyperplane projections |
| `Papers/arxiv_2502_17760/Section1.lean` | Proposition 1.2 (frame and tight-frame characterizations), Proposition 1.3 (continuous-frame equivalence), Section 1 probabilistic frame potential lower bound, and the Section 2 remark that every probabilistic dual frame is a probabilistic frame |
| `Papers/arxiv_2502_17760/DualFrames.lean` | Lemma 2.2, Proposition 2.3, Lemma 2.4 (trace, $p$-moment, and essential-supremum bounds), non-pushforward dual remark, Corollary 2.6, Lemma 2.7, Lemma 2.8, Lemma 2.9, and Proposition 2.10 |
| `Papers/arxiv_2502_17760/PushforwardPotentials.lean` | Finite dual frame diagonal cross-correlation bound, Theorem 3.1 (finite dual frame potential), Lemma 3.3 (orthogonal invariance), Proposition 3.4 (least energy), Theorem 3.5 (pushforward dual frame potential), and Corollary 3.6 (higher-order pushforward bounds) |
| `Papers/arxiv_2502_17760/GeneralPotentials.lean` | Theorem 3.7 (general dual frame potential lower bound, counterexample, sharp arbitrary-bounds and optimal-bounds equality characterizations, tight-frame specialization) and Corollary 3.8 (higher-order general bounds) |
| `Papers/arxiv_2502_17760/ExamplesAndWasserstein.lean` | Examples 3.1 and 3.2 (one-point and symmetric two-point measures on $\mathbb{R}$), Proposition 4.1 (hyperplane Wasserstein identity), Section 4 unit-sphere Wasserstein representations, and a two-dimensional non-vacuity witness |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2502_17760`.

| Paper Item (`JFAA_25034FIN.tex`) | Lean Declaration(s) |
| --- | --- |
| Def. 1.1 (Probabilistic frame / Bessel / optimal bounds) | `MeasureTheory.HasProbFrameBounds`, `MeasureTheory.IsProbFrame`, `MeasureTheory.IsTightProbFrame`, `IsBesselProbMeasure`, `isBesselProbMeasure_secondMoment`, `IsOptimalProbFrameBounds` (`Defs.lean`) |
| Prop. 1.2 (`TAcharacterization`) | `probFrame_characterization`, `tightProbFrame_characterization` (`Section1.lean`) |
| Prop. 1.3 (Continuous frame equivalence) | `IsContinuousFrame` (`Defs.lean`); `isContinuousFrame_id_of_hasProbFrameBounds`, `hasProbFrameBounds_map_normalize_of_isContinuousFrame` (`Section1.lean`) |
| §1 Probabilistic frame potential lower bound | `probFramePotential_ge`, `probFramePotential_eq_iff`, `probFramePotential_eq_iff_exists_tight`, `probFramePotential_eq_iff_of_ne_dirac_zero` (`Section1.lean`) |
| Def. 2.1 (Probabilistic dual frame & canonical dual) | `crossFrameOp`, `IsProbDualFrameWrt`, `IsProbDualFrame`, `canonicalDualOp`, `canonicalDualProbFrame`, `hasProbFrameBounds_canonicalDual` (`Defs.lean`) |
| §2 Remark (Every dual frame is a probabilistic frame) | `IsProbDualFrame.hasProbFrameBounds`, `IsProbDualFrame.isProbFrame` (`Section1.lean`) |
| Lemma 2.2 (`DualFrameEquivalence`) | `isProbDualFrameWrt_tfae` (`DualFrames.lean`) |
| Prop. 2.3 (`denseProperty`) | `isProbDualFrameWrt_of_dense_norm_sq` (`DualFrames.lean`) |
| Lemma 2.4 (`tracelemma`) | `integral_inner_eq_finrank`, `essSup_inner_ge_finrank`, `essSup_inner_eq_finrank_iff`, `lintegral_abs_inner_rpow_ge`, `lintegral_abs_inner_rpow_eq_iff`, `essSup_abs_inner_rpow_ge`, `essSup_abs_inner_rpow_eq_iff`, `integral_abs_inner_rpow_ge`, `integral_abs_inner_rpow_eq_iff` (`DualFrames.lean`) |
| §2 Remark (Finite dual frame diagonal cross-inner-product bound) | `IsFiniteDualFrame.sum_inner_smul_swap`, `finiteDualFrame_sum_inner_eq_finrank`, `finiteDualFrame_sum_norm_inner_sq_ge`, `finiteDualFrame_sum_norm_inner_sq_eq_iff` (`PushforwardPotentials.lean`) |
| §2 Remark (Non-pushforward probabilistic dual frame) | `exists_probDualFrame_not_pushforward` (`DualFrames.lean`) |
| Def. 2.5 (Pushforward probabilistic dual frame) | `IsPushforwardProbDualFrame`, `integrable_crossRankOneOp_pushforward`, `isPushforwardProbDualFrame_canonicalDualOp` (`Defs.lean`) |
| Cor. 2.6 (`pushforwardDuals`) | `pushforwardDualPerturb`, `isPushforwardProbDualFrame_pushforwardDualPerturb`, `isPushforwardProbDualFrame_iff_exists_perturb` (`DualFrames.lean`) |
| Lemma 2.7 (`Bessel_To_Tight`) | `exists_tight_midpoint_of_isBesselProbMeasure`, `exists_tight_midpoint_of_isBesselProbMeasure_one` (`DualFrames.lean`) |
| Lemma 2.8 (Tight frame pushforward characterization) | `isTightProbFrame_iff_smul_pushforwardDual` (`DualFrames.lean`) |
| Lemma 2.9 (`traceEquality`) | `integral_inner_pushforwardDual_eq` (`DualFrames.lean`) |
| Prop. 2.10 (`dualperturbation`) | `integrable_norm_sub_mul_norm_of_pushforward`, `hasProbFrameBounds_of_pushforwardDual_perturbation_of_bessel`, `hasProbFrameBounds_of_pushforwardDual_perturbation` (`DualFrames.lean`) |
| Thm. 3.1 (`FiniteDualPotential`) | `IsFiniteFrame`, `IsFiniteDualFrame`, `finiteDualFramePotential` (`Defs.lean`); `finiteFrame_least_energy`, `finiteDualFramePotential_ge_finrank`, `finiteDualFramePotential_eq_finrank_iff` (`PushforwardPotentials.lean`) |
| Def. 3.2 (Probabilistic dual frame potential) | `probDualFramePotential`, `probDualFramePotentialENN`, `integrable_inner_sq_prod`, `integrable_inner_probFrameOp` (`Defs.lean`) |
| Lemma 3.3 (Orthogonal invariance) | `hasProbFrameBounds_map_linearIsometryEquiv`, `isProbFrame_map_linearIsometryEquiv`, `isProbDualFrameWrt_map_linearIsometryEquiv`, `isProbDualFrame_map_linearIsometryEquiv`, `probDualFramePotential_map_linearIsometryEquiv` (`PushforwardPotentials.lean`) |
| Prop. 3.4 (`DualEnergy`) | `dualEnergy_pythagorean`, `dualEnergy_ge`, `dualEnergy_eq_iff` (`PushforwardPotentials.lean`) |
| Thm. 3.5 (`DualFramePotential`) | `probDualFramePotential_canonicalDual`, `integrable_inner_probFrameOp_sub_canonicalDualOp`, `probDualFramePotential_pushforward_eq_finrank_add`, `probDualFramePotential_pushforward_ge_finrank`, `probDualFramePotential_pushforward_eq_finrank_iff` (`PushforwardPotentials.lean`) |
| Cor. 3.6 (`2pDualPotential`) | `probDualFramePotentialENN_pushforward_ge`, `probDualFramePotentialENN_pushforward_gt`, `essSup_pushforward_gt`, `probDualFramePotential_pushforward_rpow_ge`, `probDualFramePotential_pushforward_rpow_gt` (`PushforwardPotentials.lean`) |
| Thm. 3.7 (`dualframepotential2`) | `probDualFramePotential_ge_ratio_mul_finrank`, `theorem_3_7_literal_iff_counterexample`, `probDualFramePotential_eq_ratio_mul_finrank_iff`, `probDualFramePotential_eq_ratio_mul_finrank_iff_of_optimal`, `probDualFramePotential_ge_finrank_of_isTight`, `probDualFramePotential_eq_finrank_iff_of_isTight` (`GeneralPotentials.lean`) |
| Cor. 3.8 (`pPotential`) | `probDualFramePotentialENN_ge_ratio_rpow`, `probDualFramePotentialENN_gt_ratio_rpow`, `essSup_dual_gt_ratio_rpow`, `probDualFramePotential_rpow_ge_ratio_rpow`, `probDualFramePotential_rpow_gt_ratio_rpow` (`GeneralPotentials.lean`) |
| Ex. 3.1 (`OneSupport`) | `isTightProbFrame_dirac_real`, `canonicalDualProbFrame_dirac_real`, `integrable_id_of_hasFiniteMoment_two_real`, `isProbDualFrame_dirac_real_iff`, `example_3_1_potentialENN_ge`, `example_3_1_potentialENN_eq_iff`, `example_3_1_essSup_ge`, `example_3_1_essSup_eq_iff`, `example_3_1_potential_ge`, `example_3_1_potential_eq_iff` (`ExamplesAndWasserstein.lean`) |
| Ex. 3.2 (Two-point symmetric measure) | `twoPointMeasure`, `isTightProbFrame_twoPointMeasure`, `canonicalDualProbFrame_twoPointMeasure`, `example_3_2_potentialENN_ge`, `example_3_2_potentialENN_eq_iff`, `example_3_2_essSup_ge`, `example_3_2_essSup_eq_iff`, `example_3_2_potential_ge`, `example_3_2_potential_eq_iff` (`ExamplesAndWasserstein.lean`) |
| Prop. 4.1 (`Was_Hyperplane_Frame`) | `hyperplaneProj` (`Defs.lean`); `wassersteinEDist_rpow_hyperplaneProj_eq_lintegral`, `integrable_abs_inner_rpow_of_hasFiniteMoment`, `wassersteinEDist_rpow_hyperplaneProj_toReal_eq_integral` (`ExamplesAndWasserstein.lean`) |
| §4 Unit-sphere Wasserstein potential identities | `probDualFramePotentialENN_eq_lintegral_wassersteinEDist_rpow`, `integrable_integral_abs_inner_rpow_of_sphere`, `integrable_wassersteinEDist_rpow_hyperplaneProj_of_sphere`, `probDualFramePotential_rpow_eq_integral_wassersteinEDist_rpow`, `probFramePotential_rpow_eq_integral_wassersteinEDist_rpow` (`ExamplesAndWasserstein.lean`) |
| Non-vacuity witness ($\mathbb{R}^2$, non-tight frame & non-canonical dual) | `exists_nonTight_probFrame_and_nonCanonical_pushforwardDual_fin2` (`ExamplesAndWasserstein.lean`) |

## Formalization Notes

Source: `JFAA_25034FIN.tex` (Dongwei Chen, *Probabilistic Dual Frames and Minimization of Dual Frame Potentials*, `arXiv:2502.17760`, *Journal of Fourier Analysis and Applications*, 2026, DOI `10.1007/s00041-025-10227-x`).

### 1. Theorem 3.7 (`dualframepotential2`, `JFAA_25034FIN.tex:618-624`) — Converse Equality Condition for Non-Optimal Frame Bounds

#### Statement in Source
Theorem 3.7 states: for a probabilistic frame $\mu$ with frame bounds $0 < A \le B$ and a probabilistic dual frame $\nu \in \mathcal{P}_2(\mathbb{R}^n)$ to $\mu$,
$$\mathrm{PDFP}_\mu(\nu) \ge \frac{A}{B} n,$$
and "the equality holds if and only if $\mu$ is a tight probabilistic frame and $\nu = (S_\mu^{-1})_\# \mu$."

#### Discrepancy
The inequality $\mathrm{PDFP}_\mu(\nu) \ge \frac{A}{B} n$ and the forward (`→`) equality implication are valid for all frame bounds $0 < A \le B$. However, the converse (`←`) direction does not hold as literally stated when $0 < A < B$ are non-optimal frame bounds of a tight probabilistic frame $\mu$: in that case $\mu$ is tight and $\nu = (S_\mu^{-1})_\# \mu$, yet by Theorem 3.5 (and line 657 of the proof itself)
$$\mathrm{PDFP}_\mu(\nu) = n > \frac{A}{B} n$$
whenever $n \ge 1$. (In the paper's proof at `JFAA_25034FIN.tex:655-659`, the converse computation evaluates $\mathrm{PDFP}_\mu(\nu) = n$, implicitly taking $A = B$, i.e., optimal frame bounds.)

#### Formal Counterexample
Committed under standard Lean axioms in `Papers/arxiv_2502_17760/GeneralPotentials.lean`:
- `Papers.arxiv_2502_17760.theorem_3_7_literal_iff_counterexample`: on $E = \mathbb{R}$ ($n = 1$) with $\mu = \delta_1$, $\nu = \delta_1$, and valid frame bounds $A = 1$, $B = 2$, we have `HasProbFrameBounds 1 2 μ`, `IsProbDualFrame μ ν`, `IsTightProbFrame 1 μ`, and `ν = canonicalDualProbFrame μ`, yet `probDualFramePotential μ ν = 1 ≠ (1 / 2) * 1`.

#### Sharp Repairs & Downstream Impact
Both sharp formulations are proved in `Papers/arxiv_2502_17760/GeneralPotentials.lean`:
1. **Arbitrary frame bounds $0 < A \le B$** (`Nontrivial E`): `Papers.arxiv_2502_17760.probDualFramePotential_eq_ratio_mul_finrank_iff` establishes
   $$\mathrm{PDFP}_\mu(\nu) = \frac{A}{B} n \iff A = B \wedge \mathrm{IsTightProbFrame}\ A\ \mu \wedge \nu = (S_\mu^{-1})_\# \mu.$$
2. **Optimal frame bounds** (`IsOptimalProbFrameBounds A B μ`, `Nontrivial E`): `Papers.arxiv_2502_17760.probDualFramePotential_eq_ratio_mul_finrank_iff_of_optimal` establishes the paper's intended equivalence
   $$\mathrm{PDFP}_\mu(\nu) = \frac{A}{B} n \iff (\exists C,\ \mathrm{IsTightProbFrame}\ C\ \mu) \wedge \nu = (S_\mu^{-1})_\# \mu.$$
3. **Downstream impact**: Corollary 3.8 (`pPotential`, `JFAA_25034FIN.tex:680-706`) relies only on the valid forward (`→`) direction of Theorem 3.7 and therefore holds verbatim for arbitrary frame bounds $0 < A \le B$.

### 2. Implicit Dimension, Integrability, and Pushforward-Type Clarifications

- **Nontrivial ambient dimension (`[Nontrivial E]`)**: Where the paper implicitly assumes $\mathbb{R}^n$ with $n \ge 1$ (specifically for positivity of $M_2(\mu)$ and $\mu(\Omega)$ in Proposition 1.3, division by $\dim_{\mathbb{R}} E$ in the Section 1 frame potential bound, the upper-bound / second-moment frame inequalities in the Section 2 remark and Proposition 2.10, and avoiding the degenerate $0 = 0$ equality in Theorem 3.7), the Lean statements carry an explicit `[Nontrivial E]` typeclass guard.
- **Bessel integrability (`IsBesselProbMeasure`)**: `IsBesselProbMeasure B μ` requires `Integrable (fun y ↦ ⟪x, y⟫_ℝ ^ 2) μ` for every `x : E` (automatically satisfied on Borel spaces under `TauCeti.HasFiniteMoment 2 μ`), preventing Bochner `0`-junk on non-Borel measurable spaces.
- **Higher-order $p$-potentials ($p > 1$)**: Because $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^n)$ does not guarantee finite $2p$-th moments, Lemma 2.4 (`tracelemma`), Corollaries 3.6 and 3.8, and Examples 3.1 and 3.2 are proved unconditionally using the extended-nonnegative Lebesgue integral (`probDualFramePotentialENN` / `∫⁻` in `ℝ≥0∞`, returning `⊤` when non-integrable), together with real Bochner-integral corollaries under explicit `Integrable` hypotheses.
- **Pushforward-type dual frames**: In Corollary 2.6 (`pushforwardDuals`), Lemma 2.9 (`traceEquality`), Proposition 2.10 (`dualperturbation`), Theorem 3.5 (`DualFramePotential`), and Corollary 3.6 (`2pDualPotential`), the source paper's condition "$T_\# \mu$ is a probabilistic dual frame" refers to pushforward-type dual frames witnessed by the graph plan $(\mathrm{Id}, T)_\# \mu$ (`JFAA_25034FIN.tex:302-313`), formalized explicitly via `IsPushforwardProbDualFrame μ T`.
