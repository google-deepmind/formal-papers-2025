# Formalization of `arXiv:2501.04034`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Mohammad S. Alkousa, Belal A. Alashqar, Fedor S. Stonyakin, Tarek Nabhani, and Seydamet S. Ablaev, *Mirror Descent Methods with Weighting Scheme for Outputs for Constrained Variational Inequality Problems*, `arXiv:2501.04034` (`main_old.tex`).

1. **Strict inequality in Theorem 4.2 (eq. (4.7), lines 502–580) and the stopping rule (Remark 4.3, eq. (4.10), lines 583–617) when `J = ∅`**:
   - **Location**: `main_old.tex` lines 504–507, 561, 601–605, 615.
   - **Note**: Theorem 4.2 asserts a strict inequality `<` by writing `- ∑_{k ∈ J} (γ_k^g)^{-m} (g(x^k) - g(x^*)) < -ε ∑_{k ∈ J} (γ_k^g)^{-m}` in line 561, and the stopping-rule remark (Remark 4.3) carries this strict `<` into `Gap(xHat) < δ + ε` in lines 601–615 (while also assuming `I.Nonempty` and feasibility `∃ x^* ∈ Q, g(x^*) ≤ 0` implicitly, since the proof step `g(x^k) - g(x^*) ≥ g(x^k) > ε` for `k ∈ J` relies on `g(x^*) ≤ 0`). When the non-productive index set `J` is empty, both sums vanish (`0 < 0` is false), and equality can hold under all standing assumptions.
   - **Counterexample**: `Papers.arxiv_2501_04034.funcMirrorDescent_strict_lt_counterexample` (`Papers/arxiv_2501_04034/FunctionalRates.lean`) takes `E = ℝ`, `Q = [0, 1]`, `ψ(x) = x² / 2`, `σ = 1`, `R = 1 / 2`, `D = 1`, `F(x) = (-1 - δ x) · id` (for any `δ ≥ 0`), `g(x) = x - 1`, `sg(x) = id`, `N = 1`, `x₁ = 0`, `γ_k^F = γ_k^g = 1`, and `m = 0`. Here `x^* = 1 ∈ Q` solves the constrained VI (`g(1) ≤ 0`), `I = {1}`, and `J = ∅`: at `ε = 1 / 2`, `Gap(xHat) = 1 + δ` equals the right-hand side of (4.7); at `ε = 1`, the stopping rule (4.10) holds (`1 ≥ 1`), yet `Gap(xHat) = 1 + δ = ε + δ`.
   - **Formalization**: `funcMirrorDescent_main_ineq` proves the non-strict `≤` bound whenever `I.Nonempty` and `∃ x^* ∈ Q, g(x^*) ≤ 0`; `funcMirrorDescent_main_ineq_strict` proves `<` under the additional hypothesis `J.Nonempty`; and `funcMirrorDescent_of_stopping_criterion` establishes `Gap(xHat) ≤ ε + δ` (strict `<` when `J.Nonempty`).

2. **Missing `(m + 2) / 2` factor in Corollary 4.5 (eq. (4.12), `m > 0`, lines 663–701) and intermediate step for `0 < m < 1` (lines 671–672)**:
   - **Location**: `main_old.tex` lines 671–672, 680–699.
   - **Note**: In lines 680–684, the derivation bounds `∑_{k ∈ I} (√k)^m ≤ N (√N)^m` and writes `RHS / (√(2σ) N (√N)^m) ≤ RHS / (√(2σ) ∑_{k ∈ I} (√k)^m) ≤ ε`, which reverses the comparison needed to deduce an upper bound on `Gap(xHat)` from `≤ ε`. Even when `J = ∅`, `∑_{k=1}^N (√k)^m` is bounded below by `(2 / (m + 2)) N (√N)^m` rather than `N (√N)^m`, so eq. (4.12) is missing the factor `(m + 2) / 2`. Moreover, the intermediate step `∑_{k=1}^N (√k)^{m-1} ≤ N (√N)^{m-1}` in lines 671–672 fails when `0 < m < 1`, because `k ↦ (√k)^{m-1}` is decreasing.
   - **Counterexamples**:
     - `Papers.arxiv_2501_04034.funcMirrorDescent_cor43_counterexample` (`Papers/arxiv_2501_04034/FunctionalRates.lean`) takes `E = EuclideanSpace ℝ (Fin 2)`, `Q = closedBall 0 1`, `ψ(z) = ‖z‖² / 2`, `σ = 1`, `R = 2`, `D = 2`, `F(x) = (x₁, -x₀)`, `g(x) = x₀ - 1`, `L_F = M_g = M = 1`, `0 ≤ δ ≤ 1 / 100`, `N = 5`, `m = 50`, `x₁ = (1, 0)`, and `ε = 3 / √10`. Every hypothesis of Corollary 4.5 (eq. (4.12)) holds (`I = {1, ..., 5}`, `J = ∅`, `0` solves the constrained VI, `M(1 + R)/(√(2σ)√N) + MD|J|/N = ε`), yet `ε + δ < Gap(xHat)` (since `‖x^k‖ = 1` for all `k`, giving `‖xHat‖ > 0.96 > 3 / √10 + 1 / 100`).
     - `Papers.arxiv_2501_04034.proof_step_rpow_counterexample` verifies that `(√2)^{1/2 + 1} < 1 + (√2)^{1/2 - 1}` at `N = 2`, `m = 1 / 2`.
   - **Formalization**: `funcMirrorDescent_rate_rpow` (`1 ≤ m`, constant `1 + R`) and `funcMirrorDescent_rate_rpow_of_nonneg` (`0 ≤ m`, constant `2 + R`) prove `I.Nonempty`, `Gap(xHat) < ε + δ`, and `g(xHat) ≤ ε` under the corrected condition with factor `(m + 2) / 2` and step-normalized telescoping for arbitrary `L_F, M_g > 0`.

3. **Subset-sum lower bound in Remark 4.7 (`m = -1`, lines 733–749)**:
   - **Location**: `main_old.tex` lines 736–747.
   - **Note**: Line 737 bounds `∑_{k ∈ I} 1 / √k ≥ 2√(|I| + 1) - 2` for an arbitrary productive index subset `I ⊆ {1, ..., N}` (and line 736 writes `∑_{k ∈ I} √k` in the denominator instead of `∑_{k ∈ I} 1 / √k`). Because `k ↦ 1 / √k` is decreasing, this inequality holds when `I = {1, ..., |I|}` but fails for general subsets `I ⊆ {1, ..., N}`.
   - **Counterexample**: `Papers.arxiv_2501_04034.remark_m_neg_one_sum_counterexample` (`Papers/arxiv_2501_04034/FunctionalRates.lean`) verifies `∑_{k ∈ I} (√k)⁻¹ < 2√(|I| + 1) - 2` for `I = {10}`.
   - **Formalization**: `funcMirrorDescent_rate_neg_one_le` and `funcMirrorDescent_rate_neg_one` formulate the valid bound and sufficient iteration condition directly in terms of `∑_{k ∈ I} (√k)⁻¹`.

## Source & Attribution

- **Title**: *Mirror Descent Methods with Weighting Scheme for Outputs for Constrained Variational Inequality Problems*
- **Author(s)**: Mohammad S. Alkousa, Belal A. Alashqar, Fedor S. Stonyakin, Tarek Nabhani, Seydamet S. Ablaev
- **Copyright**: Copyright © 2025 Mohammad S. Alkousa, Belal A. Alashqar, Fedor S. Stonyakin, Tarek Nabhani, Seydamet S. Ablaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04034 (`arXiv:2501.04034v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, propositions, lemmas, algorithms, theorems, corollaries, and problem examples in the compiled manuscript `main_old.tex` (`arXiv:2501.04034`, stopping at `\end{document}`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

Notes on scope and generalizations:
- Sections 2–4 generalize from finite-dimensional spaces to arbitrary real normed spaces `E` (`StrongDual ℝ E`) and allow any `0 ≤ δ` (not only `δ > 0`) for `δ`-monotonicity.
- For Algorithm 2 with time-varying step sizes `γ_k^F = √(2σ) / (L_F √k)` and `γ_k^g = √(2σ) / (M_g √k)`, the step-normalized telescoping lemma `funcMirrorDescent_stepNormalized_bound` handles arbitrary `L_F, M_g > 0` (even when `L_F ≠ M_g`, where the combined sequence `γ_k` need not be non-increasing).
- Three compiled-source statement discrepancies are documented in [Formalization Notes](#formalization-notes), accompanied by compiling counterexamples and amended theorems in `Papers/arxiv_2501_04034/FunctionalRates.lean` and `Papers/arxiv_2501_04034/FunctionalConstraints.lean`.
- Lines 751–907 of `main_old.tex` lie inside an uncompiled `\begin{comment}...\end{comment}` environment and are excluded from the compiled preprint; empirical comparison plots in Figures 1–2 (`Figs/ex1.jpg`, `Figs/ex2.jpg`, `Figs/ex_3.jpg`) are outside theorem-proving scope, while the underlying mathematical problem classes (Section 5 Examples 5.1–5.3: `ex1Op`, `ex3Op`, `hpHardOp`) are formalized.

## Module Map

- `Papers/arxiv_2501_04034.lean`: top-level umbrella module exporting the formalization.
- `Papers/arxiv_2501_04034/Defs.lean`: Section 2 fundamentals, Minty/Stampacchia variational inequalities, restricted gap API, and analytic partial sum estimates.
- `Papers/arxiv_2501_04034/Examples.lean`: Section 3 special cases (minimization, saddle point, fixed point) and Section 5 Euclidean prox-setup and test operators.
- `Papers/arxiv_2501_04034/MirrorDescent.lean`: Section 3 Algorithm 1, weighted ergodic averaging, `mirrorDescent_main_ineq`, rate corollaries (`m = -1`, `m = 0`, `m ≥ 1`), and joint non-vacuity witness.
- `Papers/arxiv_2501_04034/FunctionalConstraints.lean`: Section 4 McShane–subdifferential bounded subgradient existence, `maxConstraint`, Algorithm 2, repaired Theorem 4.2, stopping rule, large-`N` productive-index existence, and joint non-vacuity witness.
- `Papers/arxiv_2501_04034/FunctionalRates.lean`: Section 4 step-normalized telescoping (`L_F ≠ M_g`), iteration-bound nonemptiness, convergence rates (`m = 0`, `m ≥ 1`, `m ≥ 0`, `m = -1`), and verified counterexamples.

## Key Declarations (`namespace Papers.arxiv_2501_04034`)

- `IsDeltaMonotoneOn`, `IsBoundedOpOn`, `three_points_identity`, `fenchel_young_dual_norm`, `bregmanDivergence_ge_strongConvex`: operator and Bregman fundamentals.
- `IsMintyVISol`, `IsStampacchiaVISol`, `isMintyVISol_iff_isStampacchiaVISol`, `IsEpsVISol`, `restrictedGap`: variational inequality solution concepts and gap function.
- `isMinOn_iff_isStampacchiaVISol_fderiv`, `saddleOp`, `isSaddlePointOn_iff_isStampacchiaVISol_saddleOp`, `fixedPointOp`, `isStampacchiaVISol_univ_fixedPointOp_iff`: special-case reductions.
- `mirrorDescentIter`, `weightedAvg`, `mirrorDescentStepRule`, `mirrorDescent_one_step`, `mirrorDescent_main_ineq`, `corollary_mirror_m_minus1`, `corollary_mirror_m_0`, `corollary_mirror_m_all`: Algorithm 1 and its convergence rates.
- `exists_bounded_subgradient_of_convexOn_lipschitz`, `maxConstraint`, `IsFuncVIProblemSol`, `IsEpsFuncVISol`, `funcMirrorDescentIter`, `productiveIndices`, `nonProductiveIndices`, `funcMirrorDescent_main_ineq`, `funcMirrorDescent_main_ineq_strict`, `funcMirrorDescent_of_stopping_criterion`, `funcMirrorDescent_productive_nonempty_large_N`: Algorithm 2 and its general gap bounds.
- `funcMirrorDescent_stepNormalized_bound`, `funcMirrorDescent_productive_nonempty_of_iterBound`, `corollary_func_m_0`, `funcMirrorDescent_rate_rpow`, `funcMirrorDescent_rate_rpow_of_nonneg`, `funcMirrorDescent_rate_neg_one_le`, `funcMirrorDescent_rate_neg_one`: time-varying rate analysis for Algorithm 2.
- `funcMirrorDescent_strict_lt_counterexample`, `funcMirrorDescent_cor43_counterexample`, `remark_m_neg_one_sum_counterexample`, `proof_step_rpow_counterexample`: compiling counterexamples for formalization notes.
- `euclideanProx`, `ex1Op`, `ex3Op`, `hpHardOp`: Euclidean setup and Section 5 numerical-experiment operators.

## Shared Library Dependencies

Built on canonical shared definitions and lemmas from `Mathlib`, `TauCeti`, and `PaperLib`:
- `PaperLib.Analysis.FormalizedPaper.BregmanDivergence` (`bregmanDivergence`, `bregmanDivergence_three_point`, `bregmanDivergence_half_norm_sq`)
- `PaperLib.Optimization.FirstOrder.BregmanProximal` (`Optimization.bregmanProxObj`, `Optimization.bregmanProx`, `Optimization.bregman_prox_mirror_step_le`, `Optimization.bregmanDivergence_ge_half_mul_norm_sq`, `Optimization.strongConvexOn_half_norm_sq`)
- `PaperLib.Optimization.EquilibriumProblem.Defs` (`Optimization.variationalInequalitySet`, `Optimization.IsDualMonotoneOn`, `Optimization.mem_variationalInequalitySet_iff_minty`)
- `PaperLib.Optimization.FirstOrder.AdaptiveStepsize` (`Optimization.sum_mul_sub_le_mul_of_bdd`)
- `PaperLib.Analysis.Convex.MaxAffineEnvelope` and `PaperLib.Analysis.Convex.DirectionalDerivative` (`TauCeti.finsetSupFun`, `TauCeti.nonempty_subdifferential_ite`, `TauCeti.lipschitzOn_iff_forall_mem_subdifferential_norm_le`)
- `Mathlib` (`StrongDual ℝ E`, `InnerProductSpace.toDual`, `IsSaddlePointOn`, `harmonic_le_one_add_log`, `exists_hasDerivAt_eq_slope`, `EuclideanSpace ℝ (Fin n)`, `Matrix.toEuclideanCLM`)
