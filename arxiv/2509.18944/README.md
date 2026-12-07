# Easy estimates of Lyapunov exponents for random products of matrices (`arXiv:2509.18944v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Nadya Nabahi and Vladimir Shpilrain, *Easy estimates of
Lyapunov exponents for random products of matrices* (`Lyapunov_exp.tex`, `arXiv:2509.18944v5`,
2026-07-28).

## Formalization Notes

In `arXiv:2509.18944v5`, all main numbered claims of Nabahi and Shpilrain (`Lyapunov_exp.tex`,
`2026-07-28`) — Proposition 1(a) and 1(b) (lines 80–86), Theorem 1 (lines 103–108), and
Corollary 1 (lines 123–128) — hold and are formalized in [`Theorem1.lean`](Papers/arxiv_2509_18944/Theorem1.lean),
[`Theorem2.lean`](Papers/arxiv_2509_18944/Theorem2.lean), and [`JointSpectralRadius.lean`](Papers/arxiv_2509_18944/JointSpectralRadius.lean). (In
Proposition 1(a)–(b), uniqueness of `μ` / `μ̄` in absolute value is formalized via distinct real
eigenvalues `HasDistinctRealEigenvalues` or simple dominant eigenvalue
`IsSimpleDominantEigenvalue` ruling out Jordan blocks at `μ` / `μ̄` — and unconditionally via
Perron–Frobenius for strictly positive expectation matrices — while Theorem 1 holds unconditionally
for all real matrices without eigenvalue simplicity or distinctness restrictions.) Routine standing
assumptions and Lean totalization conventions (such as `Real.log` or division at `0`) are handled
quietly inside the theorem signatures.

The notes below record three minor mathematical observations in `Lyapunov_exp.tex`
(`arXiv:2509.18944v5`), together with sharp Lean 4 witnesses and repairs:

### 1. Introductory prose remark in Example (6) (`Lyapunov_exp.tex:369`, `arXiv:2509.18944v5`)

- **Note**:
  While Proposition 1(b) (line 84–85) and Theorem 1 (lines 103–108) in `v5` were updated to use the
  entrywise absolute-value expectation matrix `M̄ = p |A| + (1 - p) |B|`, the introductory prose
  remark of Example (6) (line 369) still describes applicability to matrices with negative entries
  in terms of `M = p A + (1 - p) B` having strictly positive entries or satisfying Proposition 1.
  Because cancellation across positive and negative paths in `E[W_n] = M^n` does not control
  `E[‖W_n‖_max]` or `λ`, strict positivity of `M` alone does not suffice.
- **Counterexample and consistency (`Counterexamples.lean`)**:
  Taking `p = 1 / 2` and `ex6RemarkA = [[7, 1], [1, 2]]` (`det = 13`), `ex6RemarkB = [[-5, 1], [1, 2]]`
  (`det = -11`), the signed expectation matrix `ex6RemarkM = [[1, 1], [1, 2]]` is strictly positive
  with distinct positive eigenvalues `(3 ± √5) / 2` and Perron root `μ = (3 + √5) / 2 < 4`, yet
  `4^n ≤ E[‖W_n‖_max]` and `Real.log 4 ≤ λ` (`exists_example6_prose_remark_counterexample`).
  Applying `v5` Proposition 1(b) and Theorem 1 with `ex6RemarkAbsM = [[6, 1], [1, 2]]` gives
  `μ̄ = 4 + √5 > 4`, restoring both `E[‖W_n‖_max] ∈ O(μ̄^n)` and `λ ≤ log μ̄`
  (`ex6Remark_expected_matrixMaxNorm_O_abs`, `ex6Remark_binaryLyapunovExponent_le_abs`).
- **Example (6) itself (`Section4Examples.lean`)**:
  For the specific matrices `ex6A = [[1, -1], [0, 1]]` and `ex6B = [[1, 2], [2, 1]]` (lines
  369–371), the target bound `λ ≤ Real.log (1 + √(1 / 2))` is true and is proved directly in
  `ex6_lyapunovExponent_le` via 4-step Frobenius submultiplicativity.

### 2. Eigenvalue arithmetic in Section 2.2 (`Lyapunov_exp.tex:200`, `arXiv:2509.18944v5`)

- **Note**:
  For `sec22A = [[-2, 1], [3, 1]]` and `sec22B = [[1, 0], [1, 1]]` at `p = 1 / 2` (lines 183–200),
  the matrix `M' = (1 / 2)|A| + (1 / 2)|B| = [[3 / 2, 1 / 2], [2, 1]]` has characteristic
  polynomial `X^2 - (5 / 2) X + 1 / 2` and largest positive eigenvalue `(5 + √17) / 4 ≈ 2.281`,
  rather than `1 + √2 ≈ 2.414` (`not_isRoot_one_add_sqrt_two_sec22AbsExpectation` in
  [`Section2Examples.lean`](Papers/arxiv_2509_18944/Section2Examples.lean)).
- **Resolution in the formalization**:
  Since `(5 + √17) / 4 < 1 + √2` (`sec22_eigenvalue_lt_one_add_sqrt_two`), both the sharp upper
  bounds `E[‖W_n‖_max] ∈ O(((5 + √17) / 4)^n)` and `λ ≤ Real.log ((5 + √17) / 4)`
  (`sec22_expected_matrixMaxNorm_O_sharp`, `sec22_lyapunovExponent_le_sharp`) and the stated
  consequences `E[‖W_n‖_max] ∈ O((1 + √2)^n)` and `λ ≤ Real.log (1 + √2)`
  (`sec22_expected_matrixMaxNorm_O`, `sec22_lyapunovExponent_le`) hold and are proved.

### 3. Expectation matrix arithmetic in Section 1 (`Lyapunov_exp.tex:116`, `arXiv:2509.18944v5`)

- **Note**:
  For the singular nonnegative pair `singularA = [[0, 0], [2, 1]]` and
  `singularB = [[0, 2], [0, 1]]` at `p = 1 / 2` (lines 114–116), `M = (1 / 2) A + (1 / 2) B` equals
  `[[0, 1], [1, 1]]` (`singularExpectation_eq`), rather than `[[0, 1], [1, 2]]` as printed on
  line 116 (`singularExpectation_ne_one_two`), and its largest positive eigenvalue is
  `(1 + √5) / 2 ≈ 1.618` rather than `1 + √2` (the largest eigenvalue of the printed matrix
  `[[0, 1], [1, 2]]`, tested in `not_isRoot_one_add_sqrt_two_singularExpectation` in
  [`Section2Examples.lean`](Papers/arxiv_2509_18944/Section2Examples.lean)).
- **Resolution in the formalization**:
  Both the exact `Θ(((1 + √5) / 2)^n)` / `λ ≤ Real.log ((1 + √5) / 2)` results
  (`singular_expected_matrixMaxNorm_theta`, `singular_lyapunovExponent_le`) and the relaxed
  `O((1 + √2)^n)` bound (`singular_expected_matrixMaxNorm_O`) hold and are proved.

## Source & Attribution

- **Title**: *Easy estimates of Lyapunov exponents for random products of matrices*
- **Author(s)**: Nadya Nabahi, Vladimir Shpilrain
- **Copyright**: Copyright © 2026 Nadya Nabahi, Vladimir Shpilrain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.18944 (`arXiv:2509.18944v5`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Scope and completeness**: 100% of compiled definitions, propositions, theorems, corollaries,
  recurrence analyses, negative-parameter reductions, concrete examples, and numerical comparisons
  in `Lyapunov_exp.tex` (`arXiv:2509.18944v5`, `2026-07-28`) are formalized with zero `sorry`s under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only and no additional axioms
  or open conjectures.
- **Commented draft blocks**: Text inside `%`-comments in `Lyapunov_exp.tex` is excluded from
  compiled source scope; the parametric family `(A(k), B(1/k))` appears in compiled Section 4
  Example (1) (line 350) and is formalized in [`Section4Examples.lean`](Papers/arxiv_2509_18944/Section4Examples.lean) for
  both `k > 0` and `k < 0`.

## Namespace and Main Structure

All paper declarations live in `namespace Papers.arxiv_2509_18944` and are re-exported by
[`Papers/arxiv_2509_18944.lean`](Papers/arxiv_2509_18944/), built on canonical carriers from
`Mathlib`, `TauCeti`, and `PaperLib` (`Matrix.perronRoot`, `Matrix.jointSpectralRadius`,
`MeasureTheory.extendedSubadditiveLimit`, and `MeasureTheory.subadditiveConstant`).

### Section-to-Module Mapping

| Source section / item | Compiled lines | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 1–3: norms, `absMatrix`, i.i.d. law, expectations | 73–86, 283–326 | [`Defs.lean`](Papers/arxiv_2509_18944/Defs.lean) | `matrixMaxNorm`, `scaledMaxNorm`, `absMatrix`, `exists_norm_equiv_matrixMaxNorm`, `prodLaw`, `randMatProd`, `expectationMatrix`, `absExpectationMatrix`, `integral_randMatProd_apply_eq_pow`, `binaryExpectation`, `binaryAbsExpectation`, `binaryRandMatProd` |
| Section 1, 2: spectral decompositions & power growth | 80–92, 211–227 | [`SpectralGrowth.lean`](Papers/arxiv_2509_18944/SpectralGrowth.lean) | `HasDistinctRealEigenvalues`, `IsLargestPosEigenvalue`, `IsSimpleDominantEigenvalue`, `exists_spectral_decomp_of_hasDistinctRealEigenvalues`, `abs_root_le_of_nonneg_of_isLargestPosEigenvalue`, `pow_entryMax_le_const_mul_perronRoot_add_eps`, `pow_entryMax_O_of_simple_dominant`, `pow_entryMax_theta_of_nonneg_of_simple_dominant`, `pow_entryMax_theta_of_nonneg`, `pow_entryMax_theta_of_pos` |
| Section 1, 2.3: Proposition 1(a) & 1(b) | 80–92, 110, 211–227 | [`Theorem1.lean`](Papers/arxiv_2509_18944/Theorem1.lean) | `expected_matrixMaxNorm_lower_bound`, `expected_matrixMaxNorm_sandwich_of_nonneg`, `expected_matrixMaxNorm_theta_of_nonneg`, `expected_matrixMaxNorm_theta_of_nonneg_of_simple_dominant`, `expected_matrixMaxNorm_theta_of_pos`, `binary_expected_matrixMaxNorm_theta_of_nonneg`, `expected_matrixMaxNorm_O_of_abs_of_simple_dominant`, `binary_expected_matrixMaxNorm_O_of_abs_of_simple_dominant`, `exists_signed_binary_expected_matrixMaxNorm_O_witness` |
| Section 1, 3: Lyapunov exponent, norm invariance, Theorem 1 | 103–110, 283–326 | [`Theorem2.lean`](Papers/arxiv_2509_18944/Theorem2.lean) | `lyapunovExponent`, `binaryLyapunovExponent`, `ae_tendsto_erealLog_norm_div_lyapunovExponent`, `ae_tendsto_rpow_inv_norm_lyapunovExponent`, `lyapunovExponent_le_erealLog_perronRoot_abs`, `lyapunovExponent_le_erealLog`, `binaryLyapunovExponent_le_erealLog_perronRoot_abs`, `binaryLyapunovExponent_le_erealLog`, `ae_tendsto_erealLog_norm_le_log`, `exists_signed_binaryLyapunovExponent_le_log_witness`, `lyapunovExponent_le_erealLog_of_nonneg`, `binaryLyapunovExponent_le_erealLog_of_nonneg` |
| Section 1: Corollary 1 & JSR | 119–130 | [`JointSpectralRadius.lean`](Papers/arxiv_2509_18944/JointSpectralRadius.lean) | `jointMaxEntry`, `tendsto_jointMaxEntry_rpow_inv`, `lyapunovExponent_le_erealLog_jointSpectralRadius`, `perronRoot_le_jointSpectralRadius`, `le_jointSpectralRadius_of_isLargestPosEigenvalue`, `perronRoot_binaryExpectation_le_jointSpectralRadius`, `le_binaryJointSpectralRadius_of_isLargestPosEigenvalue`, `binaryLyapunovExponent_le_erealLog_jointSpectralRadius` |
| Section 1, 2.1–2.5: recurrences, §2.2 signed, §2.4 `k < 0`, singular | 114–116, 138–272 | [`Section2Examples.lean`](Papers/arxiv_2509_18944/Section2Examples.lean) | `shearA`, `shearB`, `shearExpectation`, `shearSignConj`, `shear_expected_recurrence`, `shear_expected_matrixMaxNorm_theta`, `shear_diag_expected_matrixMaxNorm_theta_of_neg`, `sec22A`, `sec22B`, `sec22AbsExpectation`, `sec22_expected_abs_recurrence`, `not_isRoot_one_add_sqrt_two_sec22AbsExpectation`, `sec22_expected_matrixMaxNorm_O_sharp`, `singularA`, `singularB`, `singularExpectation`, `singular_expected_matrixMaxNorm_theta`, `pollicottA`, `pollicottB`, `pollicott_expected_matrixMaxNorm_theta` |
| Section 4, 4.1: Examples (1)–(6), `k,m < 0`, Pollicott2 series | 332–411 | [`Section4Examples.lean`](Papers/arxiv_2509_18944/Section4Examples.lean) | `sturmanThiffeaultBound`, `shear_binaryLyapunovExponent_le`, `shear_binaryLyapunovExponent_le_of_neg`, `shear_inv_lyapunovExponent_le_of_neg`, `shear_diag_lyapunovExponent_le_of_neg`, `sec22_lyapunovExponent_le_sharp`, `singular_lyapunovExponent_le`, `ex1_log_bounds`, `ex2_log_bounds`, `ex3_asymptotic_and_crossover`, `pollicott_lyapunovExponent_le`, `ex4_log_bounds`, `jurgaA`, `jurgaB`, `jurga_lyapunovExponent_le`, `ex5_log_bounds`, `ex6A`, `ex6B`, `ex6_lyapunovExponent_le`, `pollicottSeriesA₁`, `pollicottSeriesA₂`, `pollicottSeries_lyapunovExponent_le`, `pollicottSeries_numerical_comparisons` |
| Section 4: Example (6) prose remark counterexample | 369 | [`Counterexamples.lean`](Papers/arxiv_2509_18944/Counterexamples.lean) | `ex6RemarkA`, `ex6RemarkB`, `ex6RemarkM`, `ex6RemarkAbsM`, `four_pow_le_integral_matrixMaxNorm_ex6Remark`, `four_log_le_binaryLyapunovExponent_ex6Remark`, `exists_example6_prose_remark_counterexample`, `ex6Remark_expected_matrixMaxNorm_O_abs`, `ex6Remark_binaryLyapunovExponent_le_abs` |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2509_18944
```
