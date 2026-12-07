module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susie Lu, John Urschel, "On the Maximum
   Spread of Non-Negative Matrices", arXiv:2508.05760 (v2), https://arxiv.org/abs/2508.05760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HenriciPerturbation
public import PaperLib.Analysis.Matrix.SpectralSpread
import PaperLib.Combinatorics.SpectralGraph.SplitSpread

/-!
# Small Extremal Spread Matrices, Schur Perturbation Sharpness, and the `n = 4` Envelope

This module formalizes the small-order extremal spread witnesses, Schur perturbation analysis,
bivariate Perron–non-real spread envelope bounds, asymptotic threshold comparisons, and the `n = 4`
symmetric-minimum Rayleigh contradiction from Susie Lu and John Urschel, *On the Maximum Spread of
Non-Negative Matrices*, `arXiv:2508.05760v2` (`main.tex`,
lines 299–560), under standard Lean axioms. All declarations live in
`namespace Papers.arxiv_2508_05760`.

## Main declarations and source correspondence

- **Small symmetric `(0, 1)` spread witnesses** (`\label{lm:small_spread}`, lines 299–301):
  `Papers.arxiv_2508_05760.smallSpreadMat2`, `smallSpreadMat3`, `smallSpreadMat4`,
  `smallSpreadMat5` (with `_def`, `isSymm_*`, `*_nonneg`, `norm_*`, and `realSpectralSpread_*`),
  bundled in `Papers.arxiv_2508_05760.realSpectralSpread_small_matrices` (`√5`, `2√3`, `√21`,
  `√33`), reusing `Matrix.loopedSplitMatrix` and `Matrix.breenBlockThree`.
- **Schur perturbation erratum disproof and Golub–Van Loan repair** (`\label{lm:perturb}`,
  lines 303–307): `Papers.arxiv_2508_05760.not_forall_schur_perturbation_linear_bound`,
  `Papers.arxiv_2508_05760.schur_perturbation_sInf_norm_sub_le`, and the normal (`‖N‖ = 0`)
  linear case `Papers.arxiv_2508_05760.schur_perturbation_sInf_norm_sub_le_of_norm_eq_zero`.
- **Directed spread envelope and threshold comparisons** (`\label{thm:main}`, lines 312–400):
  `directedSpreadEnvelope`
  (`_def`, `_antitone_right`, `mul_sq_directedSpreadEnvelope_div`, `_zero_lt`,
  `_one_div_two_hundred_lt`, `mem_Icc_of_twenty_one_div_sixteen_le_directedSpreadEnvelope_zero`),
  and the comparisons `spread_coeff_lt_two_div_sqrt_three`,
  `spread_coeff_lt_symm_lower_of_seven_le`, `spread_coeff_five_lt_sqrt_thirty_three`,
  `spread_coeff_lt_zeroDiag_lower_of_seventy_six_le`, `natCast_lt_symm_lower_of_four_le`, and
  `natCast_lt_zeroDiag_lower_of_four_le`.
- **Complete `n = 4` Rayleigh contradiction** (`\label{thm:main}`,
  lines 529–560):
  `Papers.arxiv_2508_05760.not_gamma_lt_two_div_twenty_five_of_perronRoot_mem_fin_four`.

## Formalization Notes

In `main.tex` (`arXiv:2508.05760v2`), Lemma 8 (`\label{lm:perturb}`,
line 305) misquotes Golub and Van Loan (*Matrix Computations*, 4th ed., Theorem 7.2.3) by stating
the unexponentiated bound
`\min_{\lambda \in \Lambda(A)} |\lambda - \mu| \le \|E\|_2 \sum_{k=0}^{n-1} \|N\|_2^k` without the
outer `\max(\theta, \theta^{1/n})` fractional exponent (`README.md#formalization-notes`).
`Papers.arxiv_2508_05760.not_forall_schur_perturbation_linear_bound` disproves the literal
inequality on a `2 × 2` nilpotent Jordan block, `schur_perturbation_sInf_norm_sub_le` proves the
sharp repaired Golub–Van Loan bound, and
`not_gamma_lt_two_div_twenty_five_of_perronRoot_mem_fin_four` establishes the `n = 4` contradiction
unconditionally via a rational Rayleigh bound on the symmetric minimum matrix.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05760

open Matrix

/-! ### 1. Small Extremal `(0, 1)` Spread Matrices -/

section SmallSpreadMatrices

/-- The `2 × 2` symmetric `(0, 1)` matrix `![![1, 1], ![1, 0]]` attaining spectral spread `√5`. -/
def smallSpreadMat2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 0]]

/-- Definitional expansion of `smallSpreadMat2`. -/
theorem smallSpreadMat2_def : smallSpreadMat2 = Matrix.of ![![1, 1], ![1, 0]] := by rfl

private lemma smallSpreadMat2_eq_loopedSplitMatrix :
    smallSpreadMat2 = loopedSplitMatrix 2 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [smallSpreadMat2, loopedSplitMatrix_apply]

/-- `smallSpreadMat2` is symmetric. -/
theorem isSymm_smallSpreadMat2 : smallSpreadMat2.IsSymm :=
  smallSpreadMat2_eq_loopedSplitMatrix ▸ isSymm_loopedSplitMatrix 2 1

/-- Every entry of `smallSpreadMat2` is nonnegative. -/
theorem smallSpreadMat2_nonneg (i j : Fin 2) : 0 ≤ smallSpreadMat2 i j := by
  rw [smallSpreadMat2_eq_loopedSplitMatrix]; exact loopedSplitMatrix_nonneg 2 1 i j

open scoped Matrix.Norms.Elementwise in
/-- Under `Matrix.Norms.Elementwise`, `‖smallSpreadMat2‖ = 1`. -/
theorem norm_smallSpreadMat2 : ‖smallSpreadMat2‖ = 1 := by
  rw [smallSpreadMat2_eq_loopedSplitMatrix]
  exact norm_loopedSplitMatrix (by decide) (by decide)

/-- The spectral spread of `smallSpreadMat2` is `√5`. -/
theorem realSpectralSpread_smallSpreadMat2 : smallSpreadMat2.realSpectralSpread = Real.sqrt 5 := by
  rw [smallSpreadMat2_eq_loopedSplitMatrix,
    realSpectralSpread_loopedSplitMatrix (by decide) (by decide)]
  norm_num

/-- The `3 × 3` symmetric `(0, 1)` matrix `![![1, 1, 1], ![1, 1, 1], ![1, 1, 0]]` attaining
spectral spread `2√3`. -/
def smallSpreadMat3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 0]]

/-- Definitional expansion of `smallSpreadMat3`. -/
theorem smallSpreadMat3_def :
    smallSpreadMat3 = Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 0]] := by rfl

private lemma smallSpreadMat3_eq_breenBlockThree : smallSpreadMat3 = breenBlockThree :=
  breenBlockThree_eq_of.symm

/-- `smallSpreadMat3` is symmetric. -/
theorem isSymm_smallSpreadMat3 : smallSpreadMat3.IsSymm :=
  smallSpreadMat3_eq_breenBlockThree ▸ isSymm_breenBlockThree

/-- Every entry of `smallSpreadMat3` is nonnegative. -/
theorem smallSpreadMat3_nonneg (i j : Fin 3) : 0 ≤ smallSpreadMat3 i j := by
  rw [smallSpreadMat3_eq_breenBlockThree]; exact breenBlockThree_nonneg i j

open scoped Matrix.Norms.Elementwise in
/-- Under `Matrix.Norms.Elementwise`, `‖smallSpreadMat3‖ = 1`. -/
theorem norm_smallSpreadMat3 : ‖smallSpreadMat3‖ = 1 := by
  rw [smallSpreadMat3_eq_breenBlockThree]; exact norm_breenBlockThree

/-- The spectral spread of `smallSpreadMat3` is `2 * √3`. -/
theorem realSpectralSpread_smallSpreadMat3 :
    smallSpreadMat3.realSpectralSpread = 2 * Real.sqrt 3 := by
  rw [smallSpreadMat3_eq_breenBlockThree]; exact realSpectralSpread_breenBlockThree

/-- The `4 × 4` symmetric `(0, 1)` matrix
`![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 0]]` attaining spectral spread `√21`. -/
def smallSpreadMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 0]]

/-- Definitional expansion of `smallSpreadMat4`. -/
theorem smallSpreadMat4_def :
    smallSpreadMat4 = Matrix.of ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 0]] := by
  rfl

private lemma smallSpreadMat4_eq_loopedSplitMatrix :
    smallSpreadMat4 = loopedSplitMatrix 4 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [smallSpreadMat4, loopedSplitMatrix_apply]

/-- `smallSpreadMat4` is symmetric. -/
theorem isSymm_smallSpreadMat4 : smallSpreadMat4.IsSymm :=
  smallSpreadMat4_eq_loopedSplitMatrix ▸ isSymm_loopedSplitMatrix 4 3

/-- Every entry of `smallSpreadMat4` is nonnegative. -/
theorem smallSpreadMat4_nonneg (i j : Fin 4) : 0 ≤ smallSpreadMat4 i j := by
  rw [smallSpreadMat4_eq_loopedSplitMatrix]; exact loopedSplitMatrix_nonneg 4 3 i j

open scoped Matrix.Norms.Elementwise in
/-- Under `Matrix.Norms.Elementwise`, `‖smallSpreadMat4‖ = 1`. -/
theorem norm_smallSpreadMat4 : ‖smallSpreadMat4‖ = 1 := by
  rw [smallSpreadMat4_eq_loopedSplitMatrix]
  exact norm_loopedSplitMatrix (by decide) (by decide)

/-- The spectral spread of `smallSpreadMat4` is `√21`. -/
theorem realSpectralSpread_smallSpreadMat4 :
    smallSpreadMat4.realSpectralSpread = Real.sqrt 21 := by
  rw [smallSpreadMat4_eq_loopedSplitMatrix,
    realSpectralSpread_loopedSplitMatrix (by decide) (by decide)]
  norm_num

/-- The `5 × 5` symmetric `(0, 1)` matrix with a `3 × 3` clique block joined to an independent
pair of vertices, attaining spectral spread `√33`. -/
def smallSpreadMat5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 1, 1, 1, 1], ![1, 1, 1, 1, 1], ![1, 1, 1, 1, 1],
    ![1, 1, 1, 0, 0], ![1, 1, 1, 0, 0]]

/-- Definitional expansion of `smallSpreadMat5`. -/
theorem smallSpreadMat5_def :
    smallSpreadMat5 = Matrix.of ![![1, 1, 1, 1, 1], ![1, 1, 1, 1, 1], ![1, 1, 1, 1, 1],
      ![1, 1, 1, 0, 0], ![1, 1, 1, 0, 0]] := by rfl

private lemma smallSpreadMat5_eq_loopedSplitMatrix :
    smallSpreadMat5 = loopedSplitMatrix 5 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [smallSpreadMat5, loopedSplitMatrix_apply]

/-- `smallSpreadMat5` is symmetric. -/
theorem isSymm_smallSpreadMat5 : smallSpreadMat5.IsSymm :=
  smallSpreadMat5_eq_loopedSplitMatrix ▸ isSymm_loopedSplitMatrix 5 3

/-- Every entry of `smallSpreadMat5` is nonnegative. -/
theorem smallSpreadMat5_nonneg (i j : Fin 5) : 0 ≤ smallSpreadMat5 i j := by
  rw [smallSpreadMat5_eq_loopedSplitMatrix]; exact loopedSplitMatrix_nonneg 5 3 i j

open scoped Matrix.Norms.Elementwise in
/-- Under `Matrix.Norms.Elementwise`, `‖smallSpreadMat5‖ = 1`. -/
theorem norm_smallSpreadMat5 : ‖smallSpreadMat5‖ = 1 := by
  rw [smallSpreadMat5_eq_loopedSplitMatrix]
  exact norm_loopedSplitMatrix (by decide) (by decide)

/-- The spectral spread of `smallSpreadMat5` is `√33`. -/
theorem realSpectralSpread_smallSpreadMat5 :
    smallSpreadMat5.realSpectralSpread = Real.sqrt 33 := by
  rw [smallSpreadMat5_eq_loopedSplitMatrix,
    realSpectralSpread_loopedSplitMatrix (by decide) (by decide)]
  norm_num

/-- Bundled exact spectral spreads `√5`, `2√3`, `√21`, and `√33` of the four small symmetric
`(0, 1)` witness matrices of orders `2`, `3`, `4`, and `5`. -/
theorem realSpectralSpread_small_matrices :
    smallSpreadMat2.realSpectralSpread = Real.sqrt 5 ∧
      smallSpreadMat3.realSpectralSpread = 2 * Real.sqrt 3 ∧
      smallSpreadMat4.realSpectralSpread = Real.sqrt 21 ∧
      smallSpreadMat5.realSpectralSpread = Real.sqrt 33 :=
  ⟨realSpectralSpread_smallSpreadMat2, realSpectralSpread_smallSpreadMat3,
    realSpectralSpread_smallSpreadMat4, realSpectralSpread_smallSpreadMat5⟩

end SmallSpreadMatrices

/-! ### 2. Schur Eigenvalue Perturbation Counterexample and Sharp Repaired Bound -/

section SchurPerturbation

open scoped Matrix.Norms.L2Operator

/-- **Counterexample to the unexponentiated Schur perturbation bound**: for the `2 × 2` nilpotent
Jordan block `A = jordanTwoNilpotent` (`U = 1`, `D = 0`, `N = A`) and lower-left perturbation
`E = jordanTwoPerturb (1 / 16)`, the perturbed eigenvalue `μ = 1 / 4 ∈ spectrum ℂ (A + E)` lies at
Euclidean distance `1 / 4` from `spectrum ℂ A = {0}`, strictly exceeding the unexponentiated
product `‖E‖ * ∑ k ∈ Finset.range 2, ‖N‖ ^ k = 1 / 8`. -/
theorem not_forall_schur_perturbation_linear_bound :
    ∃ (A E U D N : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ),
      U ∈ unitaryGroup (Fin 2) ℂ ∧
        star U * A * U = D + N ∧
        D.IsDiag ∧
        (∀ i j : Fin 2, j ≤ i → N i j = 0) ∧
        μ ∈ spectrum ℂ (A + E) ∧
        ‖E‖ * (∑ k ∈ Finset.range (Fintype.card (Fin 2)), ‖N‖ ^ k) <
          sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A) := by
  obtain ⟨hU, hSchur, hD, hN⟩ := jordanTwoNilpotent_schur_decomp
  refine ⟨jordanTwoNilpotent, jordanTwoPerturb (1 / 16), 1, 0, jordanTwoNilpotent,
    (Real.sqrt (1 / 16 : ℝ) : ℂ), hU, hSchur, hD, hN,
    ofReal_sqrt_mem_spectrum_jordanTwoNilpotent_add_perturb (by norm_num), ?_⟩
  rw [Fintype.card_fin]
  exact henrici_linear_bound_fails_jordanTwo (by norm_num) (by norm_num)

/-- **Golub–Van Loan Schur eigenvalue perturbation bound**: if `U ∈ unitaryGroup n ℂ` puts
`A : Matrix n n ℂ` into Schur form `star U * A * U = D + N` with `D` diagonal and `N` strictly
upper triangular (`∀ i j, j ≤ i → N i j = 0`), then for every `μ ∈ spectrum ℂ (A + E)`,
`sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A) ≤ max θ (θ ^ (1 / card n))`, where
`θ = ‖E‖ * ∑ k ∈ Finset.range (Fintype.card n), ‖N‖ ^ k`. -/
theorem schur_perturbation_sInf_norm_sub_le {n : Type*} [LinearOrder n] [Fintype n] [DecidableEq n]
    {A E U D N : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hSchur : star U * A * U = D + N) (hD : D.IsDiag)
    (hN : ∀ i j : n, j ≤ i → N i j = 0) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A + E)) :
    sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A) ≤
      max (‖E‖ * ∑ k ∈ Finset.range (Fintype.card n), ‖N‖ ^ k)
        ((‖E‖ * ∑ k ∈ Finset.range (Fintype.card n), ‖N‖ ^ k) ^
          (1 / (Fintype.card n : ℝ))) :=
  henrici_sInf_norm_sub_le hU hSchur hD hN hμ

/-- **Linear Schur perturbation bound in the normal (`‖N‖ = 0`) regime**: when the strictly
upper-triangular Schur component vanishes (`‖N‖ = 0`), `A` is unitarily diagonalizable and hence
normal, so `sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A) ≤ ‖E‖` holds linearly without any
fractional exponent. -/
theorem schur_perturbation_sInf_norm_sub_le_of_norm_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A E U D N : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hSchur : star U * A * U = D + N) (hD : D.IsDiag) (hN0 : ‖N‖ = 0)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A + E)) :
    sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A) ≤ ‖E‖ := by
  have hN_zero : N = 0 := norm_eq_zero.mp hN0
  have hD_norm : Commute (star D) D := by
    rw [commute_iff_eq]
    ext i j
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      by_cases hij : i = j
      · subst hij; exact mul_comm _ _
      · simp [hD hij, hD (Ne.symm hij)]
    · simp [hD (Ne.symm hik), hD hik]
  have hA_eq : A = U * D * star U := by
    calc
      A = (U * star U) * A * (U * star U) := by
        rw [mem_unitaryGroup_iff.mp hU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * A * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * D * star U := by rw [hSchur, hN_zero, add_zero]
  have _ : IsStarNormal A := by
    rw [isStarNormal_iff, commute_iff_eq, hA_eq]
    have hstar : star (U * D * star U) = U * star D * star U := by
      simp [star_mul, Matrix.mul_assoc]
    have hconj (X Y : Matrix n n ℂ) :
        (U * X * star U) * (U * Y * star U) = U * (X * Y) * star U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]
    rw [hstar, hconj, hconj, hD_norm.eq]
  exact sInf_norm_sub_le_of_isStarNormal hμ

end SchurPerturbation

/-! ### 3. Bivariate Directed Spread Envelope and Numerical Threshold Comparisons -/

section DirectedSpreadEnvelope

/-- The normalized bivariate envelope
`f(x, η) = x ^ 2 + 2 * x * √((1 + 3 * x - 4 * x ^ 2 - η) / 8) + (1 + x - 2 * x ^ 2 - η) / 4`
bounding `|λ_max - λ| ^ 2 / n ^ 2` between the Perron root `λ_max = n * x` and a non-real
eigenvalue `λ` of an `n × n` nonnegative matrix with deficit `γ = n ^ 2 * η`. -/
def directedSpreadEnvelope (x η : ℝ) : ℝ :=
  x ^ 2 + 2 * x * Real.sqrt ((1 + 3 * x - 4 * x ^ 2 - η) / 8) +
    (1 + x - 2 * x ^ 2 - η) / 4

/-- Definitional expansion of `directedSpreadEnvelope`. -/
theorem directedSpreadEnvelope_def (x η : ℝ) :
    directedSpreadEnvelope x η =
      x ^ 2 + 2 * x * Real.sqrt ((1 + 3 * x - 4 * x ^ 2 - η) / 8) +
        (1 + x - 2 * x ^ 2 - η) / 4 := by
  rfl

/-- Right antitonicity of `directedSpreadEnvelope` in `η` on the nonnegative radicand domain: if
`0 ≤ x`, `η₁ ≤ η₂`, and `0 ≤ 1 + 3 * x - 4 * x ^ 2 - η₂`, then
`directedSpreadEnvelope x η₂ ≤ directedSpreadEnvelope x η₁`. -/
theorem directedSpreadEnvelope_antitone_right {x η₁ η₂ : ℝ} (hx : 0 ≤ x) (hη : η₁ ≤ η₂)
    (hrad : 0 ≤ 1 + 3 * x - 4 * x ^ 2 - η₂) :
    directedSpreadEnvelope x η₂ ≤ directedSpreadEnvelope x η₁ := by
  rw [directedSpreadEnvelope_def, directedSpreadEnvelope_def]
  set s₂ := Real.sqrt ((1 + 3 * x - 4 * x ^ 2 - η₂) / 8)
  set s₁ := Real.sqrt ((1 + 3 * x - 4 * x ^ 2 - η₁) / 8)
  have hs₂_sq : s₂ ^ 2 = (1 + 3 * x - 4 * x ^ 2 - η₂) / 8 := Real.sq_sqrt (by linarith)
  have hs₁_sq : s₁ ^ 2 = (1 + 3 * x - 4 * x ^ 2 - η₁) / 8 := Real.sq_sqrt (by linarith)
  have hs_le : s₂ ≤ s₁ := by
    nlinarith [Real.sqrt_nonneg ((1 + 3 * x - 4 * x ^ 2 - η₂) / 8),
      Real.sqrt_nonneg ((1 + 3 * x - 4 * x ^ 2 - η₁) / 8)]
  nlinarith

/-- Quadratic scaling identity for `directedSpreadEnvelope`: for `0 < s`,
`s ^ 2 * directedSpreadEnvelope (r / s) (γ / s ^ 2)` equals the unnormalized Perron–non-real
squared-distance upper bound. -/
theorem mul_sq_directedSpreadEnvelope_div {s r γ : ℝ} (hs : 0 < s) :
    s ^ 2 * directedSpreadEnvelope (r / s) (γ / s ^ 2) =
      r ^ 2 + 2 * r * Real.sqrt ((s ^ 2 + 3 * s * r - 4 * r ^ 2 - γ) / 8) +
        (s ^ 2 + s * r - 2 * r ^ 2 - γ) / 4 := by
  rw [directedSpreadEnvelope_def]
  have hs_ne : s ≠ 0 := hs.ne'
  have hrad_eq : (1 + 3 * (r / s) - 4 * (r / s) ^ 2 - γ / s ^ 2) / 8 =
      (s⁻¹) ^ 2 * ((s ^ 2 + 3 * s * r - 4 * r ^ 2 - γ) / 8) := by
    field_simp
  have hsqrt : Real.sqrt ((1 + 3 * (r / s) - 4 * (r / s) ^ 2 - γ / s ^ 2) / 8) =
      s⁻¹ * Real.sqrt ((s ^ 2 + 3 * s * r - 4 * r ^ 2 - γ) / 8) := by
    rw [hrad_eq, Real.sqrt_mul (sq_nonneg s⁻¹), Real.sqrt_sq (inv_nonneg.mpr hs.le)]
  rw [hsqrt]
  field_simp

/-- Global envelope bound at `η = 0`: for every `0 ≤ x` with `0 ≤ 1 + 3 * x - 4 * x ^ 2`,
`directedSpreadEnvelope x 0 < (1147 / 1000) ^ 2 = 1.315609`. -/
theorem directedSpreadEnvelope_zero_lt {x : ℝ} (hx : 0 ≤ x)
    (hrad : 0 ≤ 1 + 3 * x - 4 * x ^ 2) :
    directedSpreadEnvelope x 0 < (1147 / 1000 : ℝ) ^ 2 := by
  rw [directedSpreadEnvelope_def, sub_zero, sub_zero]
  have hx1 : x ≤ 1 := by
    have hfac : 1 + 3 * x - 4 * x ^ 2 = (1 - x) * (1 + 4 * x) := by ring
    nlinarith
  set s := Real.sqrt ((1 + 3 * x - 4 * x ^ 2) / 8)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (1 + 3 * x - 4 * x ^ 2) / 8 := Real.sq_sqrt (by linarith)
  have hgap : 0 < (1147 / 1000 : ℝ) ^ 2 - (x ^ 2 + (1 + x - 2 * x ^ 2) / 4) := by nlinarith
  have hpoly : (2 * x * s) ^ 2 <
      ((1147 / 1000 : ℝ) ^ 2 - (x ^ 2 + (1 + x - 2 * x ^ 2) / 4)) ^ 2 := by
    have hlhs : (2 * x * s) ^ 2 = x ^ 2 * (1 + 3 * x - 4 * x ^ 2) / 2 := by
      linear_combination 4 * x ^ 2 * hs_sq
    rw [hlhs]
    let sos := (3 / 2 * x ^ 2 - 5 / 12 * x - 157 / 200) ^ 2 +
      (9000000 / (4 * 6104519)) * (2 * (6104519 / 9000000) * x - 7121827 / 6000000) ^ 2 +
      (9000000 / (4 * 6104519)) * (3940704530971 / 250000000000000000)
    have hsos : ((1147 / 1000 : ℝ) ^ 2 - (x ^ 2 + (1 + x - 2 * x ^ 2) / 4)) ^ 2 -
        x ^ 2 * (1 + 3 * x - 4 * x ^ 2) / 2 = sos := by dsimp [sos]; ring
    have hpos : 0 < sos := by dsimp [sos]; positivity
    linarith
  nlinarith

/-- Global envelope bound at `η = 1 / 200`: for every `0 ≤ x` with
`0 ≤ 1 + 3 * x - 4 * x ^ 2 - 1 / 200`, `directedSpreadEnvelope x (1 / 200) < 21 / 16`. -/
theorem directedSpreadEnvelope_one_div_two_hundred_lt {x : ℝ} (hx : 0 ≤ x)
    (hrad : 0 ≤ 1 + 3 * x - 4 * x ^ 2 - 1 / 200) :
    directedSpreadEnvelope x (1 / 200) < 21 / 16 := by
  rw [directedSpreadEnvelope_def]
  have hx1 : x ≤ 1 := by
    have hfac : 1 + 3 * x - 4 * x ^ 2 = (1 - x) * (1 + 4 * x) := by ring
    nlinarith
  set s := Real.sqrt ((1 + 3 * x - 4 * x ^ 2 - 1 / 200) / 8)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (1 + 3 * x - 4 * x ^ 2 - 1 / 200) / 8 := Real.sq_sqrt (by linarith)
  have hgap : 0 < (21 / 16 : ℝ) - (x ^ 2 + (1 + x - 2 * x ^ 2 - 1 / 200) / 4) := by nlinarith
  have hpoly : (2 * x * s) ^ 2 <
      ((21 / 16 : ℝ) - (x ^ 2 + (1 + x - 2 * x ^ 2 - 1 / 200) / 4)) ^ 2 := by
    have hlhs : (2 * x * s) ^ 2 = x ^ 2 * (1 + 3 * x - 4 * x ^ 2 - 1 / 200) / 2 := by
      linear_combination 4 * x ^ 2 * hs_sq
    rw [hlhs]
    let sos := (3 / 2 * x ^ 2 - 5 / 12 * x - 11 / 14) ^ 2 +
      3067 / 4480 * (x - 13 / 15) ^ 2 + 37 / 201600 * x ^ 2 + 2201 / 282240000
    have hsos : ((21 / 16 : ℝ) - (x ^ 2 + (1 + x - 2 * x ^ 2 - 1 / 200) / 4)) ^ 2 -
        x ^ 2 * (1 + 3 * x - 4 * x ^ 2 - 1 / 200) / 2 = sos := by dsimp [sos]; ring
    have hpos : 0 < sos := by dsimp [sos]; positivity
    linarith
  nlinarith

/-- Superlevel-set localization of `directedSpreadEnvelope · 0` above `21 / 16`: if `0 ≤ x`,
`0 ≤ 1 + 3 * x - 4 * x ^ 2`, and `21 / 16 ≤ directedSpreadEnvelope x 0`, then
`x ∈ Set.Icc (17 / 20) (9 / 10)`. -/
theorem mem_Icc_of_twenty_one_div_sixteen_le_directedSpreadEnvelope_zero {x : ℝ} (hx : 0 ≤ x)
    (hrad : 0 ≤ 1 + 3 * x - 4 * x ^ 2) (hle : 21 / 16 ≤ directedSpreadEnvelope x 0) :
    x ∈ Set.Icc (17 / 20 : ℝ) (9 / 10) := by
  rw [directedSpreadEnvelope_def, sub_zero, sub_zero] at hle
  set s := Real.sqrt ((1 + 3 * x - 4 * x ^ 2) / 8)
  have hs_sq : s ^ 2 = (1 + 3 * x - 4 * x ^ 2) / 8 := Real.sq_sqrt (by linarith)
  have hsq_ge : ((21 / 16 : ℝ) - (x ^ 2 + (1 + x - 2 * x ^ 2) / 4)) ^ 2 ≤
      x ^ 2 * (1 + 3 * x - 4 * x ^ 2) / 2 := by
    have hlhs : (2 * x * s) ^ 2 = x ^ 2 * (1 + 3 * x - 4 * x ^ 2) / 2 := by
      linear_combination 4 * x ^ 2 * hs_sq
    rw [← hlhs]
    rcases le_or_gt 0 ((21 / 16 : ℝ) - (x ^ 2 + (1 + x - 2 * x ^ 2) / 4)) with hpos | hneg
    · nlinarith
    · have hfac : 1 + 3 * x - 4 * x ^ 2 = (1 - x) * (1 + 4 * x) := by ring
      have hx1 : x ≤ 1 := by nlinarith
      nlinarith
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    set u : ℝ := 17 / 20 - x
    have hu : 0 < u := sub_pos.mpr hlt
    have hid : ((21 / 16 : ℝ) - (x ^ 2 + (1 + x - 2 * x ^ 2) / 4)) ^ 2 -
        x ^ 2 * (1 + 3 * x - 4 * x ^ 2) / 2 =
        9 / 4 * (u ^ 2 - 64 / 45 * u) ^ 2 + 3709 / 7200 * u ^ 2 +
          527 / 2000 * u + 289 / 640000 := by dsimp [u]; ring
    nlinarith [sq_nonneg (u ^ 2 - 64 / 45 * u), sq_nonneg u]
  · by_contra! hgt
    set u : ℝ := x - 9 / 10
    have hu : 0 < u := sub_pos.mpr hgt
    let sos := 9 / 4 * u ^ 4 + 137 / 20 * u ^ 3 + 303 / 50 * u ^ 2 +
      1169 / 4000 * u + 121 / 160000
    have hid : ((21 / 16 : ℝ) - (x ^ 2 + (1 + x - 2 * x ^ 2) / 4)) ^ 2 -
        x ^ 2 * (1 + 3 * x - 4 * x ^ 2) / 2 = sos := by dsimp [u, sos]; ring
    have hpos : 0 < sos := by dsimp [sos]; positivity
    linarith

/-- For every `1 ≤ n`, `(1147 / 1000) * n < 2 * n / √3`. -/
theorem spread_coeff_lt_two_div_sqrt_three {n : ℕ} (hn : 1 ≤ n) :
    (1147 / 1000 : ℝ) * (n : ℝ) < 2 * (n : ℝ) / Real.sqrt 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hs3_pos]
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt : (1147 / 1000 : ℝ) * Real.sqrt 3 < 2 := by nlinarith [hs3_pos]
  nlinarith

/-- For every `7 ≤ n`, `(1147 / 1000) * n < 2 * n / √3 - 1 / (2 * √3 * n)`. -/
theorem spread_coeff_lt_symm_lower_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    (1147 / 1000 : ℝ) * (n : ℝ) <
      2 * (n : ℝ) / Real.sqrt 3 - 1 / (2 * Real.sqrt 3 * (n : ℝ)) := by
  have hn7 : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < 2 * Real.sqrt 3 * (n : ℝ) := by positivity
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt : (1147 / 500 : ℝ) * Real.sqrt 3 < 195 / 49 := by nlinarith [hs3_pos]
  refine lt_of_mul_lt_mul_right ?_ hden_pos.le
  have hrhs : (2 * (n : ℝ) / Real.sqrt 3 - 1 / (2 * Real.sqrt 3 * (n : ℝ))) *
      (2 * Real.sqrt 3 * (n : ℝ)) = 4 * (n : ℝ) ^ 2 - 1 := by
    have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    field_simp; ring
  rw [hrhs]; nlinarith [sq_nonneg ((n : ℝ) - 7)]

/-- At `n = 5`, `(1147 / 1000) * 5 < √33`. -/
theorem spread_coeff_five_lt_sqrt_thirty_three : (1147 / 1000 : ℝ) * 5 < Real.sqrt 33 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- For every `76 ≤ n`, `(1147 / 1000) * n < (2 * n - 1) / √3`. -/
theorem spread_coeff_lt_zeroDiag_lower_of_seventy_six_le {n : ℕ} (hn : 76 ≤ n) :
    (1147 / 1000 : ℝ) * (n : ℝ) < (2 * (n : ℝ) - 1) / Real.sqrt 3 := by
  have hn76 : (76 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hs3_pos]
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt : (1147 / 1000 : ℝ) * Real.sqrt 3 < 151 / 76 := by nlinarith [hs3_pos]
  nlinarith

/-- For every `4 ≤ n`, `n < 2 * n / √3 - 1 / (2 * √3 * n)`. -/
theorem natCast_lt_symm_lower_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) < 2 * (n : ℝ) / Real.sqrt 3 - 1 / (2 * Real.sqrt 3 * (n : ℝ)) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < 2 * Real.sqrt 3 * (n : ℝ) := by positivity
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 15 / 8 := by nlinarith [hs3_pos]
  refine lt_of_mul_lt_mul_right ?_ hden_pos.le
  have hrhs : (2 * (n : ℝ) / Real.sqrt 3 - 1 / (2 * Real.sqrt 3 * (n : ℝ))) *
      (2 * Real.sqrt 3 * (n : ℝ)) = 4 * (n : ℝ) ^ 2 - 1 := by
    have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    field_simp; ring
  rw [hrhs]; nlinarith [sq_nonneg ((n : ℝ) - 4)]

/-- For every `4 ≤ n`, `n < (2 * n - 1) / √3`. -/
theorem natCast_lt_zeroDiag_lower_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) < (2 * (n : ℝ) - 1) / Real.sqrt 3 := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hs3_pos]
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 7 / 4 := by nlinarith [hs3_pos]
  nlinarith

end DirectedSpreadEnvelope

/-! ### 4. Complete `n = 4` Symmetric-Minimum Rayleigh Contradiction -/

section FinFourContradiction

private lemma rayleigh_vec_of_symm_zero_one_sum_fourteen {H : Matrix (Fin 4) (Fin 4) ℝ}
    (hSymm : ∀ i j : Fin 4, H i j = H j i)
    (h01 : ∀ i j : Fin 4, H i j = 0 ∨ H i j = 1)
    (hDiag : ∀ i : Fin 4, H i i = 1)
    (hSum : (∑ i : Fin 4, ∑ j : Fin 4, H i j) = 14) :
    ∃ v : Fin 4 → ℝ, (∀ i : Fin 4, 0 ≤ v i ∧ v i ≤ 5) ∧
      dotProduct v v = 82 ∧ dotProduct v (H *ᵥ v) = 292 := by
  let z : Fin 4 → ℝ := fun i ↦ ∑ j : Fin 4, (1 - H i j)
  have h1H_01 : ∀ i j : Fin 4, 1 - H i j = 0 ∨ 1 - H i j = 1 := fun i j ↦ by
    rcases h01 i j with h | h <;> rw [h] <;> norm_num
  have h1H_nn : ∀ i j : Fin 4, 0 ≤ 1 - H i j := fun i j ↦ by
    rcases h1H_01 i j with h | h <;> linarith
  have hz_nn : ∀ i : Fin 4, 0 ≤ z i := fun i ↦ Finset.sum_nonneg fun j _ ↦ h1H_nn i j
  have hrowH : ∀ i : Fin 4, (∑ j : Fin 4, H i j) = 4 - z i := fun i ↦ by
    have h : z i + ∑ j : Fin 4, H i j = ∑ j : Fin 4, ((1 - H i j) + H i j) :=
      Finset.sum_add_distrib.symm
    have h4 : (∑ j : Fin 4, ((1 - H i j) + H i j)) = 4 := by norm_num
    linarith
  have hz_sum : (∑ i : Fin 4, z i) = 2 := by
    have h : (∑ i : Fin 4, z i) + (∑ i : Fin 4, ∑ j : Fin 4, H i j) =
        ∑ i : Fin 4, (z i + ∑ j : Fin 4, H i j) := Finset.sum_add_distrib.symm
    have hcongr : ∀ i : Fin 4, z i + ∑ j : Fin 4, H i j = 4 := fun i ↦ by linarith [hrowH i]
    have h16 : (∑ i : Fin 4, (z i + ∑ j : Fin 4, H i j)) = 16 := by
      simp only [hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    linarith
  have hz_01 : ∀ i : Fin 4, z i = 0 ∨ z i = 1 := fun i ↦ by
    by_cases hall : ∀ j : Fin 4, 1 - H i j = 0
    · exact Or.inl (Finset.sum_eq_zero fun j _ ↦ hall j)
    · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
      have hj₀_eq : 1 - H i j₀ = 1 := (h1H_01 i j₀).resolve_left hj₀
      have hij₀ : i ≠ j₀ := fun heq ↦ by subst heq; rw [hDiag i] at hj₀_eq; norm_num at hj₀_eq
      have hzi_ge : 1 ≤ z i :=
        hj₀_eq ▸ Finset.single_le_sum (fun j _ ↦ h1H_nn i j) (Finset.mem_univ j₀)
      have hsym : 1 - H j₀ i = 1 := by rw [hSymm j₀ i, hj₀_eq]
      have hzj₀_ge : 1 ≤ z j₀ :=
        hsym ▸ Finset.single_le_sum (fun j _ ↦ h1H_nn j₀ j) (Finset.mem_univ i)
      have hpair_le : z i + z j₀ ≤ ∑ k : Fin 4, z k := by
        rw [← Finset.sum_pair hij₀]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hz_nn k
      exact Or.inr (by linarith)
  have hz_sq : ∀ i : Fin 4, (z i) ^ 2 = z i := fun i ↦ by
    rcases hz_01 i with h | h <;> rw [h] <;> norm_num
  have h1H_mul_z : ∀ i j : Fin 4, (1 - H i j) * z j = 1 - H i j := fun i j ↦ by
    rcases h1H_01 i j with h0 | h1
    · rw [h0, zero_mul]
    · have hsym : 1 - H j i = 1 := by rw [hSymm j i, h1]
      have hzj_ge : 1 ≤ z j :=
        hsym ▸ Finset.single_le_sum (fun k _ ↦ h1H_nn j k) (Finset.mem_univ i)
      have hzj1 : z j = 1 := by rcases hz_01 j with h | h <;> linarith
      rw [h1, hzj1, mul_one]
  let v : Fin 4 → ℝ := fun i ↦ 5 - z i
  refine ⟨v, fun i ↦ ?_, ?_, ?_⟩
  · rcases hz_01 i with h | h <;> exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  · have hterm : ∀ i : Fin 4, v i * v i = 25 - 9 * z i := fun i ↦ by
      dsimp [v]; linear_combination 1 * hz_sq i
    simp only [dotProduct, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hz_sum]; norm_num
  · have hHv : ∀ i : Fin 4, (H *ᵥ v) i = 18 - 4 * z i := fun i ↦ by
      have hHz : (∑ j : Fin 4, H i j * z j) = 2 - z i := by
        have hcongr : (∑ j : Fin 4, H i j * z j) = ∑ j : Fin 4, (z j - (1 - H i j)) :=
          Finset.sum_congr rfl fun j _ ↦ by linear_combination -1 * h1H_mul_z i j
        rw [hcongr, Finset.sum_sub_distrib, hz_sum]
      rw [mulVec, dotProduct]
      have hlin : (∑ j : Fin 4, H i j * v j) =
          5 * (∑ j : Fin 4, H i j) - ∑ j : Fin 4, H i j * z j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [v]; ring
      rw [hlin, hrowH i, hHz]; ring
    have hterm2 : ∀ i : Fin 4, v i * (H *ᵥ v) i = 90 - 34 * z i := fun i ↦ by
      rw [hHv i]; dsimp [v]; linear_combination 4 * hz_sq i
    simp only [dotProduct, hterm2, Finset.sum_sub_distrib, ← Finset.mul_sum, hz_sum]; norm_num

private lemma min_quad_le_entryDeficit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    min a b * (1 - min a b) ≤ 1 + min a b - a ^ 2 - b ^ 2 := by
  have hsq : a ^ 2 + b ^ 2 = (min a b) ^ 2 + (max a b) ^ 2 := by
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle]; ring
  nlinarith [(le_max_of_le_left ha0 : 0 ≤ max a b), max_le ha1 hb1]

private lemma min_gap_and_round_err_le {m g : ℝ} [Decidable ((1 / 2 : ℝ) ≤ m)]
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hquad : m * (1 - m) ≤ g) (hlt : g < 2 / 25) :
    (m < 1 / 10 ∨ 9 / 10 < m) ∧
      |m - (if (1 / 2 : ℝ) ≤ m then (1 : ℝ) else 0)| ≤ (10 / 9 : ℝ) * g := by
  have hgap : m < 1 / 10 ∨ 9 / 10 < m := by by_contra! hmid; nlinarith [hmid.1, hmid.2]
  refine ⟨hgap, ?_⟩
  split_ifs with h12
  · rcases hgap with hlo | hhi
    · linarith
    · rw [abs_of_nonpos (by linarith)]; nlinarith [sub_nonneg.mpr hm1]
  · rcases hgap with hlo | hhi
    · rw [sub_zero, abs_of_nonneg hm0]; nlinarith
    · linarith

open scoped Matrix.Norms.Elementwise in
/-- **Unconditional `n = 4` symmetric-minimum Rayleigh contradiction**: no entrywise nonnegative
matrix `A : Matrix (Fin 4) (Fin 4) ℝ` with entrywise supremum norm `‖A‖ ≤ 1` and Perron root
`perronRoot A ∈ [17 / 5, 18 / 5]` can have total Frobenius–Rayleigh deficit
`γ = 4 * perronRoot A - ∑_{i,j} min(A_{ij}, A_{ji}) +
  ∑_{i,j} (1 + min(A_{ij}, A_{ji}) - A_{ij} ^ 2 - A_{ji} ^ 2)` strictly smaller than `2 / 25`. -/
theorem not_gamma_lt_two_div_twenty_five_of_perronRoot_mem_fin_four
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1)
    (hρ : perronRoot A ∈ Set.Icc (17 / 5 : ℝ) (18 / 5))
    (hγ : 4 * perronRoot A - (∑ i : Fin 4, ∑ j : Fin 4, min (A i j) (A j i)) +
      (∑ i : Fin 4, ∑ j : Fin 4,
        (1 + min (A i j) (A j i) - (A i j) ^ 2 - (A j i) ^ 2)) < 2 / 25) :
    False := by
  classical
  have hA1 : ∀ i j : Fin 4, A i j ≤ 1 := fun i j ↦ (le_abs_self _).trans <| by
    simpa only [Real.norm_eq_abs] using (Matrix.norm_apply_le_norm A (i := i) (j := j)).trans hnorm
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ min (A i j) (A j i)
  let g : Fin 4 → Fin 4 → ℝ := fun i j ↦ 1 + M i j - (A i j) ^ 2 - (A j i) ^ 2
  have hM_symm : M.IsSymm := by ext i j; simp [M, min_comm]
  have hM_nn : ∀ i j : Fin 4, 0 ≤ M i j := fun i j ↦ le_min (hnn i j) (hnn j i)
  have hM_le_one : ∀ i j : Fin 4, M i j ≤ 1 := fun i j ↦ (min_le_left _ _).trans (hA1 i j)
  have hρM_le_ρA : perronRoot M ≤ perronRoot A :=
    perronRoot_mono_of_nonneg hM_nn fun _ _ ↦ min_le_left _ _
  have hsumM_le_4ρA : (∑ i : Fin 4, ∑ j : Fin 4, M i j) ≤ 4 * perronRoot A := by
    have h4ρM : (∑ i : Fin 4, ∑ j : Fin 4, M i j) ≤ 4 * perronRoot M := by
      simpa using sum_entries_le_card_mul_perronRoot_of_isSymm_nonneg hM_symm hM_nn
    linarith
  have hg_quad : ∀ i j : Fin 4, M i j * (1 - M i j) ≤ g i j := fun i j ↦
    min_quad_le_entryDeficit (hnn i j) (hA1 i j) (hA1 j i)
  have hg_nn : ∀ i j : Fin 4, 0 ≤ g i j := fun i j ↦
    (mul_nonneg (hM_nn i j) (sub_nonneg.mpr (hM_le_one i j))).trans (hg_quad i j)
  change 4 * perronRoot A - (∑ p : Fin 4, ∑ q : Fin 4, M p q) +
    (∑ p : Fin 4, ∑ q : Fin 4, g p q) < 2 / 25 at hγ
  have hg_lt : ∀ i j : Fin 4, g i j < 2 / 25 := fun i j ↦ by
    have h1 : g i j ≤ ∑ q : Fin 4, g i q :=
      Finset.single_le_sum (fun q _ ↦ hg_nn i q) (Finset.mem_univ j)
    have h2 : (∑ q : Fin 4, g i q) ≤ ∑ p : Fin 4, ∑ q : Fin 4, g p q :=
      Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hg_nn p q) (Finset.mem_univ i)
    linarith
  let Hℤ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ if (1 / 2 : ℝ) ≤ M i j then 1 else 0
  let H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if (1 / 2 : ℝ) ≤ M i j then 1 else 0
  have hM_err := fun i j ↦ min_gap_and_round_err_le (hM_nn i j) (hM_le_one i j)
    (hg_quad i j) (hg_lt i j)
  let E₁ : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, |M i j - H i j|
  have hE₁_le_sumG : (9 / 10 : ℝ) * E₁ ≤ ∑ i : Fin 4, ∑ j : Fin 4, g i j := by
    dsimp [E₁]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp [H]; linarith [(hM_err i j).2]
  have habs_sum_diff :
      |(∑ i : Fin 4, ∑ j : Fin 4, H i j) - (∑ i : Fin 4, ∑ j : Fin 4, M i j)| ≤ E₁ := by
    simp_rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_sub_comm]
  have hsumH_eq_14 : (∑ i : Fin 4, ∑ j : Fin 4, H i j) = 14 := by
    have hcast : (((∑ i : Fin 4, ∑ j : Fin 4, Hℤ i j) : ℤ) : ℝ) =
        ∑ i : Fin 4, ∑ j : Fin 4, H i j := by
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [Hℤ, H]; split_ifs <;> norm_num
    have hsumG_nn : 0 ≤ ∑ p : Fin 4, ∑ q : Fin 4, g p q :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hg_nn p q
    have hlo : (13 : ℤ) < ∑ i : Fin 4, ∑ j : Fin 4, Hℤ i j := by
      exact_mod_cast (show (13 : ℝ) < (((∑ i, ∑ j, Hℤ i j) : ℤ) : ℝ) by
        rw [hcast]; linarith [hρ.1, (abs_le.mp habs_sum_diff).1])
    have hhi : (∑ i : Fin 4, ∑ j : Fin 4, Hℤ i j) < 15 := by
      exact_mod_cast (show (((∑ i, ∑ j, Hℤ i j) : ℤ) : ℝ) < 15 by
        rw [hcast]; linarith [hρ.2, (abs_le.mp habs_sum_diff).2])
    have heq_int : (∑ i : Fin 4, ∑ j : Fin 4, Hℤ i j) = 14 := by omega
    rw [← hcast, heq_int]; norm_num
  have hH_symm : ∀ i j : Fin 4, H i j = H j i := fun i j ↦ by
    simp only [H, M, of_apply, min_comm]; rfl
  have hH_01 : ∀ i j : Fin 4, H i j = 0 ∨ H i j = 1 := fun i j ↦ by
    dsimp [H]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hH_diag : ∀ i : Fin 4, H i i = 1 := fun i ↦ by
    dsimp [H]; split_ifs with h12
    · rfl
    · exfalso
      rcases (hM_err i i).1 with hlo | hhi
      · have hMii : M i i = A i i := min_self (A i i)
        have hAii_lt : A i i < 1 / 10 := by linarith
        have hgii : g i i = 1 + A i i - 2 * (A i i) ^ 2 := by dsimp [g]; rw [hMii]; ring
        nlinarith [hnn i i, hg_lt i i]
      · linarith
  obtain ⟨v, hv_bdd, hv_dot, hv_H⟩ :=
    rayleigh_vec_of_symm_zero_one_sum_fourteen hH_symm hH_01 hH_diag hsumH_eq_14
  have hray_M : dotProduct v (M *ᵥ v) ≤ 82 * perronRoot A := by
    have h1 := hM_symm.dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [← hM_symm.perronRoot_eq_maxEigenvalue_of_nonneg hM_nn, hv_dot] at h1
    linarith
  have hdiff_MH : 292 - 25 * E₁ ≤ dotProduct v (M *ᵥ v) := by
    have hexp : dotProduct v (M *ᵥ v) - dotProduct v (H *ᵥ v) =
        ∑ i : Fin 4, ∑ j : Fin 4, v i * v j * (M i j - H i j) := by
      simp only [dotProduct, mulVec, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm_ge : -(25 * E₁) ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * v j * (M i j - H i j) := by
      dsimp [E₁]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hvij_nn : 0 ≤ v i * v j := mul_nonneg (hv_bdd i).1 (hv_bdd j).1
      have hvij_le : v i * v j ≤ 25 := by
        nlinarith [(hv_bdd i).1, (hv_bdd i).2, (hv_bdd j).1, (hv_bdd j).2]
      nlinarith [abs_nonneg (M i j - H i j), neg_abs_le (M i j - H i j)]
    linarith
  linarith [(abs_le.mp habs_sum_diff).1]

end FinFourContradiction

end Papers.arxiv_2508_05760
