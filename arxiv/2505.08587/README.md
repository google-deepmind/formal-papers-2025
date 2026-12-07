# Formalization of `arXiv:2505.08587`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Nicolás A. Barnafi and Massimiliano Lupo Pasini, *Two-Level Sketching Alternating
Anderson Acceleration for Complex Physics Applications*, `arXiv:2505.08587`
(`main.tex`).

**Umbrella**: `Papers.arxiv_2505_08587` (`Papers/arxiv-2505.08587.lean`).

## Formalization Notes

Paper: Nicolás A. Barnafi and Massimiliano Lupo Pasini, *Two-Level Sketching Alternating Anderson
Acceleration for Complex Physics Applications*, `arXiv:2505.08587`
(`main.tex`).

Every entry below follows the 4-point Formalization notes:
(1) exact `main.tex` location,
(2) mathematical diagnosis and counterexample explanation,
(3) compiling Lean counterexample satisfying all remaining original hypotheses, and
(4) sharp amended Lean definitions and theorems alongside valid general cases.

---

### Note 1: Multisecant Mixing Sign (`+ G^k α^k` vs `- G^k α^k`)

1. **Exact source location**:
   `main.tex` Section 2 (lines 98–117, specifically Eq. (2.10) on line 116), Algorithm 1
   (line 134), and Algorithm 2 (lines 178 & 203).
2. **Mathematical diagnosis and counterexample**:
   - Line 98 defines `f^k := T(x^k)` and `g^k := x^k - ω f^k` (note also the isolated initialization
     sign typo `g ← x^0 + ω f^0` on line 178 versus `g ← x - ω f` on line 182).
   - Lines 104–108 and 146 define forward differences `Δ(·)^k := (·)^k - (·)^{k-1}`, increment
     matrices `X^k = [Δx^{k-m_k} … Δx^{k-1}]`, `F^k = [Δf^{k-m_k} … Δf^{k-1}]`, and
     `G^k = [Δg^{k-m_k} … Δg^{k-1}] = X^k - ω F^k`.
   - Lines 110–113 (Eq. (2.8)) define `min_α |F^k α - f^k|` with Moore–Penrose solution
     `α^k := [F^k]⁺ f^k` (`F^k α^k ≈ +f^k`), yet lines 116, 134, and 203 print the mixing update as
     `x^{k+1} = x^k - ω f^k + G^k α^k`.
   - Because `α^k` solves `F^k α ≈ +f^k` (rather than `F^k α ≈ -f^k`) with forward increments, the
     multisecant quasi-Newton update must subtract `G^k α^k`:
     `(x^k - X^k α^k) - ω (f^k - F^k α^k) = x^k - ω f^k - (X^k - ω F^k) α^k = x^k - ω f^k - G^k α^k`.
     On `ℝ²` with `A = diag(1, 2)`, `b = (1, 2)ᵀ`, exact root `x* = (1, 1)ᵀ`, `x^0 = (0, 0)ᵀ`,
     `X = I_2`, and `F = A X = A`, we have `f = A x^0 - b = (-1, -2)ᵀ` and `α = F⁺ f = (-1, -1)ᵀ`;
     for *every* `ω ∈ ℝ`, the subtracted update gives `(0, 0)ᵀ - ω f - (I_2 - ω A) α = (1, 1)ᵀ = x*`,
     whereas the printed `+ G α` update gives `(-1 + 2 ω, -1 + 4 ω)ᵀ ≠ (1, 1)ᵀ` (since `ω = 1` gives
     `(1, 3)ᵀ ≠ x*` and `ω ≠ 1` fails in the first coordinate).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2505_08587.exists_printed_plus_andersonMixStep_ne_root_fin_two`
   (`Papers/arxiv_2505_08587/AlternatingAndersonPicard.lean`) exhibits `A`, `b`, `x_star`, `x`, `X`,
   and `F` on `EuclideanSpace ℝ (Fin 2)` satisfying `IsUnit A`, `A * X = F`,
   `A.toEuclideanLin x_star = b`, and `x - x_star ∈ LinearMap.range X.toEuclideanLin` such that for
   every `ω : ℝ`, `andersonMixStep ω x (A.toEuclideanLin x - b) X F = x_star` while the printed
   `x - ω • f + (X - ω • F).toEuclideanLin (andersonWeights F f)` misses `x_star`.
4. **Sharp amended Lean definitions and theorems**:
   `Papers.arxiv_2505_08587.andersonMixStep`
   (`Papers/arxiv_2505_08587/AlternatingAndersonPicard.lean`) and
   `Papers.arxiv_2505_08587.sketchedAndersonMixStep`
   (`Papers/arxiv_2505_08587/SketchingStability.lean`) define the update with `- (X - ω • F) α`,
   verified by
   `Papers.arxiv_2505_08587.andersonMixStep_eq_picard_sub`,
   `Papers.arxiv_2505_08587.andersonMixStep_eq_extrapolation`,
   `Papers.arxiv_2505_08587.andersonMixStep_eq_root_of_injective`,
   `Papers.arxiv_2505_08587.andersonMixStep_eq_root_of_isUnit`,
   `Papers.arxiv_2505_08587.andersonMixStep_affine_colMatrix_eq_root`, and
   `Papers.arxiv_2505_08587.sketchedAndersonMixStep_eq_sub_update`.

---

### Note 2: Unguarded Zero Denominators and Unsigned Infinite Series in Theorem 4.1

1. **Exact source location**:
   `main.tex` Theorem 4.1 (lines 263–294), specifically lines 264, 271–273 (Hypothesis 2 of
   Theorem 4.1), and line 290.
2. **Mathematical diagnosis and counterexample**:
   - **Zero denominators**: Line 272 writes Hypothesis 2 of Theorem 4.1 as
     `‖I - P_j‖₂ ≤ η_j σ_min(R̂^k) / (L |f^k|₂ |Δx^j|₂ (1 + ε))` without assuming `f^k ≠ 0` or
     `Δx^j ≠ 0`. When `f^k = 0` or `Δx^j = 0`, the denominator vanishes (and under totalized real
     division `/ 0 = 0`, the right-hand side collapses to `0` and rejects active projectors with
     `‖I - P_j‖₂ = 1` even when `δ^k = 0 ≤ C` holds trivially). Clearing denominators yields an
     unconditional product inequality valid even at `f^k = 0` or `Δx^j = 0`.
   - **Unsigned infinite series**: Line 264 introduces `(η_j)_j` only as an "arbitrary sequence such
     that `∑_j η_j = C` for some positive scalar `C`" without requiring `η_j ≥ 0`, and line 290
     concludes `δ^k ≤ ∑_{j=1}^k η_j ≤ C`. For signed summable sequences, a finite partial sum need
     not be bounded by `∑_{j=0}^∞ η_j = C`: on `ℝ²` (`ι = Fin 1`, `T = id`, `L = 1`, `ε = 1`,
     `C = 1`) with `P_0 = diag(1, 0)`, `Δx^0 = (3, 4)ᵀ`, `f = (3, 4)ᵀ`, `F̂ = [3, 0]ᵀ = Q̂ R̂`
     (`σ_min(R̂) = 3`), `δf = (0, -4)ᵀ`, and `η_0 = 40`, `η_1 = -39`, `η_{j+2} = 0`
     (`∑_{j=0}^∞ η_j = 1 = C > 0`), both Hypothesis 1 (`‖δf‖₂ = 4 ≤ 1 · 5`) and Hypothesis 2
     (`1 ≤ 40 · (3 / 50) = 12 / 5`) hold, yet `α̂ = [1]` and `δ^k = ‖-(I - P_0) Δf^0‖₂ = 4 > 1 = C`.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2505_08587.exists_unsigned_tsum_lhsPerturbationNorm_gt_fin_two`
   (`Papers/arxiv_2505_08587/SketchingStability.lean`) refutes the unsigned infinite-series claim on
   `EuclideanSpace ℝ (Fin 2)` while satisfying all remaining hypotheses of Theorem 4.1.
4. **Sharp amended Lean definitions and theorems**:
   In `Papers/arxiv_2505_08587/SketchingStability.lean`:
   - `Papers.arxiv_2505_08587.lhsPerturbationNorm_le_of_qr_mul`: cleared-denominator finite-window bound
     (`‖1 - P j‖ * (L * ‖f‖ * ‖Δx j‖ * (1 + ε)) ≤ η j * σ_min(R̂)`), valid on every finite `ι`
     (including `IsEmpty ι`, `f = 0`, and `Δx j = 0`) with no sign restriction on `η`.
   - `Papers.arxiv_2505_08587.lhsPerturbationNorm_le_of_qr_div`: exact quotient form of
     Hypothesis 2 of Theorem 4.1 under explicit nondegeneracy guards `0 < L`, `0 < ε`, `f ≠ 0`, and
     `∀ j, x_next j ≠ x_curr j`.
   - `Papers.arxiv_2505_08587.lhsPerturbationNorm_le_tsum_of_qr_div`: infinite-series form for
     `η : ℕ → ℝ` under `∀ j, 0 ≤ η j`, `Summable η`, and `(∑' j, η j) = C` along `idx : ι ↪ ℕ`,
     paired with joint witness
     `Papers.arxiv_2505_08587.exists_joint_sketchingStability_witness_fin_two`.

---

### Note 3: Window `\max_j` vs `\min_j` and RHS Residual Notation in Algorithm 4

1. **Exact source location**:
   `main.tex` Algorithm 4 (lines 462 & 468), versus Subsection 4.1 (lines 299–305) and
   Subsection 4.1.1 (lines 318–321).
2. **Mathematical diagnosis and counterexample**:
   - **Window `\max_j` vs `\min_j`**: The intermediate restriction bound in Subsection 4.1 (line
     300) requires `1 ≤ η_j σ_min(R̂^k) / (L |f^k| |Δx^j| (1 + ε))` *simultaneously for all*
     `j ∈ {1, …, k}`, rearranging to `ε ≤ η_j σ_min(R̂^k) / (L |f^k| |Δx^j|) - 1` for every `j`
     (the `ε_LHS` bound on line 304). Satisfaction for all `j` is equivalent to bounding `ε`
     by the *minimum* over `j`, whereas Algorithm 4 line 462 prints
     `ε_LHS = \max_j (N η_j σ / (L |f^k| |Δx^j|) - 1)`. Using `\max_j` allows one benign column
     (`j = 0`) with large `η_0 / |Δx^0|` to mask an unstable column (`j = 1`): on `ℝ²` (`ι = Fin 2`,
     `T = id`, `L = 1`) with active coordinate projectors `P_0 = diag(1, 0)`, `P_1 = diag(0, 1)`,
     `Δx^0 = (1, 0)ᵀ`, `Δx^1 = (24/7, 1)ᵀ` (`F̂ = I_2 = Q̂ R̂`, `σ_min(R̂) = 1`), `f = (4, 3)ᵀ`,
     actual residual perturbation `δf = -(I - P_1) f = (-4, 0)ᵀ` (`ε = |δf|₂ / |f|₂ = 4/5`), and
     `η = (9, 1)`, we have `\max_j ε_{LHS,j} = \max(4/5, -118/125) = 4/5 ≥ ε`, yet column `j = 1`
     violates Hypothesis 2 of Theorem 4.1 (`1 > 7/225`) and `δ^k = 72/7 > 10 = η_0 + η_1`.
   - **RHS residual notation**: Algorithm 4 line 468 also writes
     `ε_RHS = |(I - Π) Δf^j| / |f^j|` (and `P_2^j` with column superscript `j`), whereas
     Subsection 4.1.1 (lines 317–321) and Subsection 4.2 (line 328)
     define the step-`k` candidate mask and RHS error from the *current* residual `f^k`, namely
     `ε_RHS = |δf^k|₂ / |f^k|₂ = |(I - P^k) f^k|₂ / |f^k|₂`.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2505_08587.exists_sup_colEpsilonLHS_violates_stability_fin_two`
   (`Papers/arxiv_2505_08587/AdaptiveSketchingStrategy.lean`) constructs the `2 × 2` system above on
   `EuclideanSpace ℝ (Fin 2)` (`ι = Fin 2`) where `0 < ε ≤ Finset.univ.sup' ... colEpsilonLHS` and
   `‖δf‖ ≤ ε * ‖f‖` hold, yet Hypothesis 2 of Theorem 4.1 fails and
   `∑ j : Fin 2, η j < lhsPerturbationNorm P Δf (andersonWeights F_hat (f + δf))`.
4. **Sharp amended Lean definitions and theorems**:
   In `Papers/arxiv_2505_08587/AdaptiveSketchingStrategy.lean`:
   - `Papers.arxiv_2505_08587.windowEpsilonLHS` and
     `Papers.arxiv_2505_08587.scaledWindowEpsilonLHS` take
     `Finset.univ.inf'` across the window, with exact characterizations
     `Papers.arxiv_2505_08587.le_windowEpsilonLHS_iff` and
     `Papers.arxiv_2505_08587.active_restrictionProj_stability_iff_le_windowEpsilonLHS`.
   - `Papers.arxiv_2505_08587.epsilonRHS` formalizes `‖residualPerturbationVec P f‖ / ‖f‖` with
     unconditional identity
     `Papers.arxiv_2505_08587.norm_residualPerturbationVec_eq_epsilonRHS_mul` and
     `RMS` scale invariance `Papers.arxiv_2505_08587.rmsNorm_div_rmsNorm_eq_epsilonRHS`.
   - `Papers.arxiv_2505_08587.adaptiveProjectorStep`,
     `Papers.arxiv_2505_08587.norm_residualPerturbationVec_adaptiveProjectorStep_le`,
     `Papers.arxiv_2505_08587.lhsPerturbationNorm_adaptiveProjectorStep_le`, and
     `Papers.arxiv_2505_08587.lhsPerturbationNorm_adaptiveProjectorStep_scaled_le` establish
     unconditional RHS and LHS backward-stability guarantees in both acceptance and fallback
     branches.

---

### Note 4: 1-Based vs. 0-Based Indexing for Power Adaptivity Weights (`η_j = j^{-1.1}` vs `(j + 1)^{-1.1}`)

1. **Exact source location**:
   `main.tex` Subsection 4.3 (lines 448, 451, and 453), Theorem 4.1 (line 264), and Subsection
   5.1.2 (line 547).
2. **Indexing convention**:
   `main.tex` Subsection 4.3 specifies the convergent `p`-series `η_j = j^{-1.1}` (with `1`-based
   iteration index `j ≥ 1`), in contrast to the non-convergent constant sequence `η_j = 1`
   discussed in Subsection 5.1.2 (line 547). In Lean's `0`-based `ℕ` indexing, `j = 0` would
   evaluate `0^{-1.1}`, so `Papers.arxiv_2505_08587.invPowerAdaptWeight` shifts the index by `1`
   to `(j + 1)^{-q}` (`q = 11 / 10`), preserving strict positivity and the exact `p`-series
   summability threshold `1 < q`.
3. **Formalized summability and divergence declarations**:
   In `Papers/arxiv_2505_08587/AdaptiveSketchingStrategy.lean`:
   - `Papers.arxiv_2505_08587.invPowerAdaptWeight` (`j ↦ (j + 1 : ℝ) ^ (-q)`) satisfies
     positivity (`Papers.arxiv_2505_08587.invPowerAdaptWeight_pos`), exact `p`-series
     summability `Papers.arxiv_2505_08587.summable_invPowerAdaptWeight_iff`
     (`Summable (invPowerAdaptWeight q) ↔ 1 < q`),
     `Papers.arxiv_2505_08587.summable_invPowerAdaptWeight_eleven_tenths`
     (`Summable (invPowerAdaptWeight (11 / 10))`), exact strategy classification
     `Papers.arxiv_2505_08587.AdaptivityStrategy.summable_weightSeq_iff`, and uniform
     infinite-horizon stability
     `Papers.arxiv_2505_08587.AdaptivityStrategy.lhsPerturbationNorm_selectProjector_le_tsum`.
   - `Papers.arxiv_2505_08587.not_summable_constAdaptWeight` confirms that the constant sequence
     `η_j = 1` is non-summable (and `Papers.arxiv_2505_08587.not_summable_printedPowerAdaptWeight`
     records the divergence of the positive-exponent sequence `(j + 1)^{11 / 10}`).

## Source & Attribution

- **Title**: *Two-Level Sketching Alternating Anderson acceleration for Complex Physics Applications*
- **Author(s)**: Nicol\'as A. Barnafi, Massimiliano Lupo Pasini
- **Source**: [https://arxiv.org/abs/2505.08587](https://arxiv.org/abs/2505.08587) (latest arXiv record: [`arXiv:2505.08587v2`](https://arxiv.org/abs/2505.08587v2), 2026-05-18)
- **Copyright**: Copyright © 2025–2026 Nicol\'as A. Barnafi, Massimiliano Lupo Pasini (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2505.08587.lean` and `Papers/arxiv-2505.08587/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Module Architecture

| Module | Lines | Scope (`main.tex`) |
|:--- | ---: |:--- |
| `AlternatingAndersonPicard.lean` | 881 | Section 2 and Algorithm 1: relaxed Picard iteration, fixed-point vs residual duality, `colMatrix`, Moore–Penrose `andersonWeights` & `andersonMixStep`, one-step affine linear root recovery, `aapStep`, `aapTrajectory`, root stationarity, and `Fin 2` convergence-restoration witnesses. |
| `TwoLevelSketching.lean` | 873 | Sections 3 and 4.2: two-level restriction composition `M₂ * M₁`, ambient orthogonal projectors `P = Mᵀ * M`, exact complement operator norm `‖1 - P‖ = 1`, compressed vs projected Moore–Penrose equivalence, `coordRestriction`, circulant column-buffer invariance (`cyclicShiftEquiv`), and deterministic top-`ℓ` residual subselection (`IsTopEntriesSubset`, `topEntriesSubset`) dominating uniform random `ℓ`-sampling (`Matrix.uniformSubsetSketchPMF`). |
| `SketchingStability.lean` | 861 | Sections 3–4 (Algorithm 2 and Theorem 4.1): two-level sketched AAP mixing, step, and dynamic-`Π₂` trajectory (`sketchedAapTrajectory`), Rigal–Gaches normwise backward error (`isLeast_backwardError_andersonWeights`), projection-perturbed secant operators (`projectedColMatrix`, `colPerturbationMatrix`, `lhsPerturbationNorm`), thin-QR pseudoinverse `(Q * R)⁺ = R⁻¹ * Qᵀ`, perturbed weight bound, and Theorem 4.1 in cleared-denominator, guarded-quotient, and summable-series forms. |
| `AdaptiveSketchingStrategy.lean` | 978 | Subsections 4.1 and 4.3 (Algorithm 4): `colEpsilonLHS` & `windowEpsilonLHS` (`Finset.inf'`), `epsilonRHS`, Rayleigh/inverse-power estimator `gramMinSingularEst` & monotone improvement under `(Rᵀ * R)⁻¹`, running secant Lipschitz estimator `runningLipschitzSeq`, RMS norm `rmsNorm` & `N`-scaled threshold equivalence, `p`-series vs constant weights, `AdaptivityStrategy` (`weightSeq`, `summable_weightSeq_iff`, `selectProjector`), and end-to-end stability of `adaptiveProjectorStep`. |
| `CoupledPhysicsMasks.lean` | 849 | Section 5: two-field block coordinate masks (`firstBlockProj`, `secondBlockProj`), Stokes saddle-point matrix `stokesMatrix` (`Matrix.stabilizedSaddleMatrix K B 0`) & `Matrix.schurComplement1` pressure reduction, masked block-diagonal Stokes residuals, preconditioned Richardson & `p`-Laplace operators (`precondLinearResidual`, `laplacePrecondResidual`), Bidomain conservation (`bidomainResidual`), and Oseen/Navier–Stokes velocity-driven Picard map (`oseenPicardMap`). |

## Layer 1–3 Reuse

All carriers and foundational theorems are imported directly from `Mathlib`, `TauCeti`, and
`PaperLib` without local redefinition or proxy structures:
- `EuclideanSpace ℝ n`, `Matrix`, `Matrix.toEuclideanLin`, `LinearMap.singularValues` (`Mathlib`,
  `TauCeti`).
- `Matrix.pinv`, `Matrix.IsMoorePenroseInverse`, `Matrix.IsLeastSquaresSol`
  (`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`,
  `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`).
- `Matrix.IsUnitaryCols` (`PaperLib.NumericalAnalysis.LinearAlgebra.Householder`).
- `Matrix.colSelectMatrix`, `Matrix.rowBlockProj`, `Matrix.rowSubmatrix`,
  `Matrix.uniformSubsetSketchPMF` (`PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching`).
- `Matrix.normwiseBackwardError`, `Matrix.rigalGachesDeltaA`, `Matrix.rigalGachesDeltaB`,
  `Matrix.isLeast_normwiseBackwardError`
  (`PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning`).
- `Matrix.minSingularValue`, `Matrix.opNorm_inv_le_inv_minSingularValue`
  (`PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares`).
- `Matrix.rayleighQuotient` (`PaperLib.Analysis.Matrix.Interlacing`).
- `Matrix.schurComplement1`, `Matrix.stabilizedSaddleMatrix`, `Matrix.stabilizedSchur`
  (`PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix`,
  `PaperLib.NumericalAnalysis.SaddlePoint.Stabilized`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib
lake exe axioms --module 'Papers.arxiv_2505_08587'
```
