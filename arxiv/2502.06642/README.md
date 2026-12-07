# Regularity of the Product of Two Relaxed Cutters with Relaxation Parameters Beyond Two (`arXiv:2502.06642v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Regularity of the Product of Two Relaxed Cutters with Relaxation Parameters Beyond Two* by Andrzej Cegielski, Simeon Reich, and Rafał Zalas (`arXiv:2502.06642v1`, submitted `2025-02-10`, compiled source `CRZ20250206.tex`).

## Formalization Notes

The notes below record localized statement discrepancies observed while formalizing *Regularity of the Product of Two Relaxed Cutters with Relaxation Parameters Beyond Two* by Andrzej Cegielski, Simeon Reich, and Rafał Zalas (`arXiv:2502.06642v1`, submitted `2025-02-10`, compiled source `CRZ20250206.tex`, `\end{document}` at line 1120).

All main results of the paper hold in full in the beyond-two regime `\max\{\lambda, \mu\} > 2` (and across all `\lambda, \mu > 0` with `\lambda\mu < 4` under the sharpened moduli `cutterAlphaStar` and `thmMainDeltaStar`). Each item below cites the exact compiled location in `arXiv:2502.06642v1` together with the corresponding counterexample witness and amended theorem in `namespace Papers.arxiv_2502_06642`.

### 1. Closedness of `C` in Lemma `lem:FM`(ii) (`CRZ20250206.tex:578-579`)

- **Source statement**: Lemma `\label{lem:FM}`(ii) states that a Fejér monotone sequence `{x^k}` with respect to `C ⊆ H` converges strongly to a point `x^* ∈ C` if and only if `\lim_k d(x^k, C) = 0`, without requiring `C` to be closed (while nonemptiness of `C` is stated in the Fejér monotonicity definition at line 566).
- **Note**: On `\mathbb{R}` with the nonempty open convex set `C = (-1, 0)` and `x^k = 2^{-k}`, `{x^k}` is Fejér monotone with respect to `C` and `d(x^k, C) \to 0`, yet `x^k \to 0 \notin C`.
- **Lean witness & formalized version**: `lem_FM_ii_counterexample` ([FejerAndRegularOperators.lean](Papers/arxiv_2502_06642/FejerAndRegularOperators.lean)) verifies the counterexample on `\mathbb{R}`, and `lem_FM_ii` ([FejerAndRegularOperators.lean](Papers/arxiv_2502_06642/FejerAndRegularOperators.lean)) proves the equivalence under `C.Nonempty` and `IsClosed C`.

### 2. Vanishing of `\alpha` when `\lambda = \mu \in (0, 2)` in Lemma `lem:LB2` (`CRZ20250206.tex:593-607`)

- **Source statement**: Lemma `\label{lem:LB2}` assumes `\lambda, \mu > 0` and `\lambda \mu < 4` and asserts at line 603 that `\alpha := \sqrt{1/\lambda - 1/\nu} - \sqrt{1/\mu - 1/\nu} \neq 0`.
- **Note**: Whenever `\lambda = \mu \in (0, 2)`, `\alpha = 0` identically, causing the lower-bound factor `(|\alpha| / (1 + \beta \sqrt{\nu}))^2` to vanish. (In the beyond-two regime `\max\{\lambda, \mu\} \ge 2`, `\lambda \mu < 4` forces `\lambda \neq \mu`, so `\alpha \neq 0` holds automatically; moreover, the `\max\{\lambda, \mu\} < 2` branch of the proof at lines 636–644 uses `\bar{\alpha} := \sqrt{1/\lambda - 1/\nu} + \sqrt{1/\mu - 1/\nu} > 0`.)
- **Lean witness & formalized versions**:
  - `lem_LB2_counterexample` ([ProductCutters.lean](Papers/arxiv_2502_06642/ProductCutters.lean)) verifies `cutterAlpha 1 1 = 0` on `EuclideanSpace ℝ (Fin 2)` for metric projections onto distinct orthogonal lines `A = \mathbb{R}(1, 0)` and `B = \mathbb{R}(0, 1)` at `x = (1, 1) \notin A \cap B`.
  - `lem_LB2` ([ProductCutters.lean](Papers/arxiv_2502_06642/ProductCutters.lean)) proves the stated inequality with `|\alpha| > 0` under `\lambda \neq \mu` (`cutterAlpha_ne_zero_of_two_le_max` discharges `\lambda \neq \mu` whenever `2 \le \max\{\lambda, \mu\}`).
  - `lem_LB2_uncond` ([ProductCutters.lean](Papers/arxiv_2502_06642/ProductCutters.lean)) replaces `|\alpha|` by `cutterAlphaStar` (`|\alpha|` when `2 \le \max\{\lambda, \mu\}` and `\bar{\alpha}` when `\max\{\lambda, \mu\} < 2`), yielding a strictly positive bound for all `\lambda, \mu > 0` with `\lambda \mu < 4`.

### 3. Missing factor `1/2` in Remark `rem:CRZ18`(a) (`CRZ20250206.tex:796`)

- **Source statement**: Remark `\label{rem:CRZ18}`(a) states that when `\lambda, \mu \in (0, 2)`, the constant on the right-hand side of `\eqref{lem:LB2:ineq}` becomes `\frac{2 - \max\{\lambda, \mu\}}{\max\{\lambda, \mu\}}`.
- **Note**: That expression omits a factor of `2` in the denominator. On `EuclideanSpace ℝ (Fin 2)` with metric projections onto `\mathbb{R}(1, 0)` and `\mathbb{R}(4, 3)` (`\lambda = \mu = 1`) at `x = (1, 1)`, one has `\|U(T(x)) - x\| = \sqrt{2/5} < 1/\sqrt{2}`, violating constant `1`.
- **Lean witness & formalized versions**: `rem_CRZ18_a_counterexample` ([ProductCutters.lean](Papers/arxiv_2502_06642/ProductCutters.lean)) certifies the `\mathbb{R}^2` counterexample; `rem_CRZ18_a_sum_sq` and `rem_CRZ18_a_sharp` ([ProductCutters.lean](Papers/arxiv_2502_06642/ProductCutters.lean)) prove the sharp bound with constant `\frac{2 - \max\{\lambda, \mu\}}{2\max\{\lambda, \mu\}}`. (Remark `\label{rem:CRZ18}`(b) at lines 798–803 already includes `(1/2)^2` in `(\min\{\delta_1, \delta_2\} / (2\kappa))^2` and holds as written in `rem_CRZ18_b`, [RegularityMain.lean](Papers/arxiv_2502_06642/RegularityMain.lean).)

### 4. Boundary `\lambda = \mu \in (0, 2)` in Theorem `thm:main`(iii) and Corollary `cor:main3`(iii) (`CRZ20250206.tex:684-689, 818-824`)

- **Source statement**: Theorem `\label{thm:main}`(iii) and Corollary `\label{cor:main3}`(iii) assert `\delta`-linear regularity (`\delta > 0`) for `\lambda, \mu > 0` with `\lambda \mu < 4` using the `|\alpha|` modulus `\eqref{thm:main:delta}` (line 686) and `\eqref{cor:main3:delta}` (line 821). In addition, Corollary `\label{cor:main3}`(iii) substitutes `\delta_1 = \lambda` and `\delta_2 = \mu` into Theorem `\label{thm:main}`(iii) without restricting `\mu \le 1`.
- **Note**: When `\lambda = \mu \in (0, 2)`, `\alpha = 0` forces `\delta = 0`, contradicting the definition of `\delta`-linear regularity (`\delta > 0`).
- **Lean witness & formalized versions**:
  - `thm_main_iii_counterexample` and `cor_main3_iii_counterexample` ([RegularityMain.lean](Papers/arxiv_2502_06642/RegularityMain.lean)) certify `thmMainDelta 1 1 1 1 2 = 0` on `EuclideanSpace ℝ (Fin 2)` for metric projections onto distinct orthogonal lines `A = \mathbb{R}(1, 0)` and `B = \mathbb{R}(0, 1)`.
  - `thm_main_iii`, `thm_main_iii_of_two_le_max`, `cor_main3_iii`, and `cor_main3_iii_of_two_le_max` ([RegularityMain.lean](Papers/arxiv_2502_06642/RegularityMain.lean)) prove the exact formula under `\lambda \neq \mu` (and directly across `\min\{\lambda, \mu\} > 1` in `cor_main3_iii`), while `thm_main_iii_uncond` and `cor_main3_iii_uncond` prove unconditional linear regularity with `thmMainDeltaStar` for all `\lambda, \mu > 0` with `\lambda \mu < 4`.

### 5. Operator formula in Remark `rem:GDRO` (`CRZ20250206.tex:832`)

- **Source statement**: Line 832 defines `V := (1 - \bar{\alpha}) I + \bar{\alpha} \big((P_B)_\mu (P_A)_\lambda - I\big)`.
- **Note**: That expression differs from the intended relaxation `(1 - \bar{\alpha}) I + \bar{\alpha} (P_B)_\mu (P_A)_\lambda = I + \bar{\alpha}((P_B)_\mu (P_A)_\lambda - I)`. On `EuclideanSpace ℝ (Fin 2)` with distinct orthogonal affine lines `A = \{x \mid x_2 = 1\}` and `B = \{x \mid x_1 = 1\}` at `\lambda = \mu = 2` and `\bar{\alpha} = 1/2`, the literal formula maps `z = (1, 1) \in A \cap B` to `(1/2, 1/2) \neq z`.
- **Lean witness & formalized versions**: `rem_GDRO_typo_counterexample` ([RegularityMain.lean](Papers/arxiv_2502_06642/RegularityMain.lean)) certifies the `\mathbb{R}^2` counterexample, while `rem_GDRO_a_iff`, `rem_GDRO_a_cor`, and `rem_GDRO_b_counterexample` formalize the intended operator `krasnoselskiiAvg barAlpha ((P_B)_\mu \circ (P_A)_\lambda)`.

### 6. Contraction rate and radicand in Theorem `thm:main2`(iii) and Corollary `cor:main4`(iii) (`CRZ20250206.tex:863-866, 909, 958`)

- **Source statement**: Theorem `\label{thm:main2}`(iii) and Corollary `\label{cor:main4}`(iii) assert Q-linear convergence with contraction rate `\sqrt{1 - (\varepsilon \delta / (2\nu))^2} < 1`, relying on the proof step `\varepsilon \delta / (2\nu) < 1` at line 909.
- **Discrepancies**:
  1. When `\lambda = \mu \in (0, 2)`, `\delta = 0` makes the stated contraction factor equal to `1` rather than `< 1`.
  2. When `B(z, \|x^0 - z\|) \subseteq \mathrm{Fix}(T) \cap \mathrm{Fix}(U)` (compatible with `\|x^0 - z\| > 0`), `\{A, B\}` is `\kappa`-linearly regular over `B(z, \|x^0 - z\|)` for arbitrarily small `\kappa > 0`; on `EuclideanSpace ℝ (Fin 2)` with `A = B = \mathbb{R}^2`, `\lambda = 3 > 2`, `\mu = 1`, `z = 0`, `x^0 = (1, 0)`, `\varepsilon = 1`, and `\kappa = 1/100`, all hypotheses hold while `\varepsilon \delta / (2\nu) > 1` and `1 - (\varepsilon \delta / (2\nu))^2 < 0`.
- **Lean witnesses & formalized versions**:
  - `thm_main2_iii_counterexample` and `cor_main4_iii_counterexample` ([AlgorithmConvergence.lean](Papers/arxiv_2502_06642/AlgorithmConvergence.lean)) certify the `\lambda = \mu = 1` rate-`1` boundary on `EuclideanSpace ℝ (Fin 2)`.
  - `thm_main2_iii_radicand_counterexample` ([AlgorithmConvergence.lean](Papers/arxiv_2502_06642/AlgorithmConvergence.lean)) certifies the negative radicand at `\lambda = 3, \mu = 1` on `EuclideanSpace ℝ (Fin 2)`.
  - Whenever `B(z, \|x^0 - z\|)` contains at least one point outside `\mathrm{Fix}(T) \cap \mathrm{Fix}(U)`, `\delta \le \nu` and `\varepsilon \delta / (2\nu) \le 1/2 < 1` hold automatically (`thm_main2_iii_rate_pos`), yielding strictly positive radicand and `< 1` contraction rate in `thm_main2_iii`, `thm_main2_iii_of_two_le_max`, `thm_main2_iii_uncond`, `cor_main4_iii`, `cor_main4_iii_of_two_le_max`, `cor_main4_iii_uncond`, and `rem_GRDM_a` ([AlgorithmConvergence.lean](Papers/arxiv_2502_06642/AlgorithmConvergence.lean)).

### 7. Parameter swap in Numerical Example `numExp:NEW` (`CRZ20250206.tex:994-996`)

- **Source statement**: Line 994 specifies `\lambda = 1`, `\mu = 3`, `\nu = 4`, `\alpha_k = 1`, whereas line 996 displays `x^{k+1} := x^k + \frac{1}{4}\big(P_B (P_A)_3(x^k) - x^k\big)` (`\lambda = 3`, `\mu = 1`).
- **Note**: On `EuclideanSpace ℝ (Fin 2)` starting from `x^0 = (1, 0)`, the displayed iteration `P_B (P_A)_3` gives `x^1 = (15/16, \sqrt{3}/16)`, whereas the prose parameter choice `(P_B)_3 P_A` gives `x^1 = (13/16, 3\sqrt{3}/16) \neq (15/16, \sqrt{3}/16)`.
- **Lean witnesses & formalized versions**: Both iterations, their distinct first steps, and their Q-linear convergence to `(0, 0)` are proved in `numExp_NEW_eq` and `numExp_NEW_prose` ([ExamplesAndWitnesses.lean](Papers/arxiv_2502_06642/ExamplesAndWitnesses.lean)).

## Source & Attribution

- **Title**: *Regularity of the Product of Two Relaxed Cutters with Relaxation Parameters Beyond Two*
- **Author(s)**: Andrzej Cegielski, Simeon Reich, Rafał Zalas
- **Copyright**: Copyright © 2025 Andrzej Cegielski, Simeon Reich, Rafał Zalas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06642 (`arXiv:2502.06642v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & carriers**: All project declarations live inside `namespace Papers.arxiv_2502_06642` and are stated directly on canonical Hilbert/inner-product-space, weak-topology, convex-analysis, metric-subregularity, proximal, metric-projection, and Fejér-monotonicity carriers from `Mathlib`, `TauCeti`, and `PaperLib`.
- **Source coverage**: All 16 core items (definitions, propositions, lemmas, theorems, corollaries) and 23 examples/remarks in `CRZ20250206.tex` (up to `\end{document}` at line 1120) are formalized, including Section 4.1 analytical examples and joint non-vacuity witnesses (`thm_main_nonvacuity`, `thm_main2_nonvacuity`) in the beyond-two regime `\lambda = 3, \mu = 1`.
- **Figures & statement clarifications**: The plot PDFs `figtrajectory.pdf` and `figerrors.pdf` referenced in Figures 1–2 (`CRZ20250206.tex:1003-1013`) are not included in the staged source directory; all analytical trajectories, contraction factors, and convergence statements of `\label{numExp:MAP}`, and `\label{numExp:NEW}` are proved formally in [ExamplesAndWitnesses.lean](Papers/arxiv_2502_06642/ExamplesAndWitnesses.lean). Localized statement clarifications (closedness of `C` in `lem:FM`(ii), the `\lambda = \mu \in (0, 2)` boundary in `lem:LB2` / `thm:main`(iii) / `cor:main3`(iii) / `thm:main2`(iii) / `cor:main4`(iii), the radicand bound in `thm:main2`(iii) / `cor:main4`(iii), the factor `1/2` in `rem:CRZ18`(a), the operator formula in `rem:GDRO`, and the parameter swap in `numExp:NEW`) are documented with counterexamples and sharp versions in `## Formalization Notes`.

## Module Inventory

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [../arxiv-2502.06642.lean](Papers/arxiv_2502_06642/) | Root entry module | Re-exports all seven leaf modules |
| [RelaxedCutters.lean](Papers/arxiv_2502_06642/RelaxedCutters.lean) | Sec. 2.1, Prop. `prop:condA` | `IsCutter`, `IsRelaxedCutter`, `IsQuasiNonexpansive`, `IsDemicontractive`, `prop_condA`, `prop_demicontractive`, `isDemicontractive_iff_condA`, `subgradProj`, Sec. 2.1 examples |
| [RegularSets.lean](Papers/arxiv_2502_06642/RegularSets.lean) | Sec. 2.3 (`d-SR`, `ex:RegSets`(i)–(v)) | `IsRegularSetPairOver`, `IsLinearlyRegularSetPairOver`, `isBoundedlyRegularSetPair_of_finiteDimensional`, `exists_isLinearlyRegularSetPair_halfspaces`, interior/transversality criteria |
| [FejerAndRegularOperators.lean](Papers/arxiv_2502_06642/FejerAndRegularOperators.lean) | Sec. 2.4–2.5 (`d-R`, `rem:DCP`, `rem:MetSub`, examples, `lem:FM`) | `IsWeaklyRegularOver`, `IsRegularOver`, `IsLinearlyRegularOver`, `isWeaklyRegular_iff_isWeaklyDemiclosedAtZero`, `isMetricallySubregularAt_id_sub_iff`, `alternatingDistProj`, `lem_FM_i`–`iii`, `lem_FM_ii_counterexample` |
| [ProductCutters.lean](Papers/arxiv_2502_06642/ProductCutters.lean) | Sec. 2.2 (`lem:ni`, `lem:LB1`, `t-comp`, `rem:BDP22`) & Sec. 3 (`lem:LB2`, `rem:CRZ18`(a)) | `prodRelaxParam`, `cutterAlpha`, `cutterAlphaStar`, `cutterBeta`, `lem_LB1`, `isRelaxedCutter_comp`, `fixedPoints_comp_eq_inter`, `IsConicallyAveraged`, `rem_BDP22`, `lem_LB2_uncond`, `lem_LB2`, `rem_CRZ18_a_sharp` |
| [RegularityMain.lean](Papers/arxiv_2502_06642/RegularityMain.lean) | Sec. 3 (`thm:main`, `rem:CRZ18`(b), `cor:main3`, `rem:GDRO`) | `mem_closedBall_of_isRelaxedCutter`, `thmMainDelta`, `thmMainDeltaStar`, `thm_main_i`–`iii`, `thm_main_iii_uncond`, `thm_main_bounded`, `rem_CRZ18_b`, `cor_main3_i`–`iii`, `cor_main3_iii_uncond`, `rem_GDRO_a_iff`, `rem_GDRO_a_cor` |
| [AlgorithmConvergence.lean](Papers/arxiv_2502_06642/AlgorithmConvergence.lean) | Sec. 4 (`thm:main2`, `rem:refForXk`, `cor:main4`, `rem:GRDM`) | `relaxedProdSeq`, `refProdSeq`, `relaxExcessParam`, `relaxedProdSeq_fejerMonotone`, `thm_main2_i`–`iii`, `thm_main2_iii_uncond`, `thm_main2_iii_rate_pos`, `thm_main2_iii_radicand_counterexample`, `rem_refForXk_rho`, `rem_refForXk_equiv`, `cor_main4_i`–`iii`, `rem_GRDM_a` |
| [ExamplesAndWitnesses.lean](Papers/arxiv_2502_06642/ExamplesAndWitnesses.lean) | Sec. 4.1 (`numExp:MAP`, `numExp:DR`, `numExp:NEW`) & non-vacuity | `exampleLineVecA`, `exampleLineVecB`, `exampleLineA`, `exampleLineB`, `numExp_geometry`, `numExp_MAP`, `numExp_DR`, `numExp_NEW_eq`, `numExp_NEW_prose`, `thm_main_nonvacuity`, `thm_main2_nonvacuity` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2502_06642'
```
