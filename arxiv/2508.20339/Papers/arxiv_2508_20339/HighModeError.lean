module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20339.DesignConditioning

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic OLS Error Decomposition and High-Mode Oscillatory Bounds

Formalizes the deterministic ordinary-least-squares error decomposition of Section 4
(`\label{sec: error decomp}`, lines 507–551 of `sub1.tex`) and the
high-mode oscillatory integral and equipartition discretization bounds of Supplementary Material
Section SM3 (equations `(SM3.1)–(SM3.12)` of
`supplementary_material.pdf`) of Kreider, Thomas, and Li
(`arXiv:2508.20339v1`) under standard Lean axioms:

1. **Deterministic error decomposition and mode-scale separation**: `highModeVec`, `mcNoiseVec`,
   `mcNoiseVec_eq_diagonal_mulVec`, `isLeastSquaresSol_lsqDesignMat_iff`,
   `lsq_error_decomposition`, `isUnit_det_gramMatrix_lsqDesignMat_iff_normDesignMat`,
   `multipleOlsEstimate_lsqDesignMat_eq_exp_neg_mul`, and `erratum_y_decomposition_transpose`.
2. **Oscillatory exponential integral, equipartition quadrature, and high-mode OLS bounds**:
   `abs_integral_exp_mul_cos_le`, `abs_integral_exp_trig_mul_cos_le`,
   `abs_equipartitionSum_sub_intervalIntegral_le`, `isUnit_det_normGramMat_of_lower_bound`,
   `multipleOlsEstimate_normDesignMat_eq_inv_normGramMat`, `sum_sq_inv_mulVec_le_of_lower_bound`,
   `inv_diag_bounds_of_symm_lower_bound`, and `highMode_ols_bound`.

## Source correspondence

Anchored to `sub1.tex` and
`supplementary_material.pdf` (`arXiv:2508.20339v1`):

- Section 4 least-squares setup and additive decomposition (`\label{sec: error decomp}`, lines
  515–551): `highModeVec`, `mcNoiseVec`,
  `isLeastSquaresSol_lsqDesignMat_iff`, `lsq_error_decomposition`,
  `multipleOlsEstimate_lsqDesignMat_eq_exp_neg_mul`, and `erratum_y_decomposition_transpose`.
- Supplementary Material Section SM3 oscillatory exponential integrals, Riemann-sum quadrature on
  `[T_s, T_s + L]`, normalized Gram-inverse bounds, and deterministic high-mode error bound
  (equations `(SM3.1)–(SM3.12)`): `abs_integral_exp_mul_cos_le`,
  `abs_integral_exp_trig_mul_cos_le`, `abs_equipartitionSum_sub_intervalIntegral_le`,
  `isUnit_det_normGramMat_of_lower_bound`, `multipleOlsEstimate_normDesignMat_eq_inv_normGramMat`,
  `sum_sq_inv_mulVec_le_of_lower_bound`, `inv_diag_bounds_of_symm_lower_bound`, and
  `highMode_ols_bound`.

## Formalization Notes

One statement discrepancy in `sub1.tex` (`arXiv:2508.20339v1`,
Section 4, line 544):

- Equation `\eqref{y-decomposition}` writes $\mathscr{Y} = \mathscr{X}^T \beta_0 + \mathscr{Y}_m +
  \mathscr{Y}_h$, whereas $\mathscr{X} \in \mathbb{R}^{N \times 2M}$ and
  $\beta_0 \in \mathbb{R}^{2M}$ require the un-transposed forward product $\mathscr{X} \beta_0$
  matching `\eqref{eqn:LSQ}` ($\min_\beta \|\mathscr{X}\beta - \mathscr{Y}\|^2$). Even in the
  square case $N = 2M = 2$ ($M = 1, N = 2$), $\mathscr{X}^T \beta_0 \neq \mathscr{X} \beta_0$ and
  the ordinary-least-squares estimator applied to $\mathscr{X}^T \beta_0$ does not recover
  $\beta_0$, whereas `lsq_error_decomposition` holds for $\mathscr{X} \beta_0$
  (`erratum_y_decomposition_transpose`).
-/

public section

namespace Papers.arxiv_2508_20339

open MeasureTheory
open scoped Matrix

/-! ### High-Mode Vector, Monte Carlo Noise Vector, and Exact OLS Error Decomposition -/

section DeterministicErrorDecomposition

/-- Sampled high-order eigenmode vector
$j \mapsto C_1 e^{\hat\mu t_j} \cos(\hat\omega t_j + \phi)$ on a time grid `ts : Fin N → ℝ`. -/
noncomputable def highModeVec {N : ℕ} (C₁ μ_hat ω_hat φ : ℝ) (ts : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ C₁ * Real.exp (μ_hat * ts j) * Real.cos (ω_hat * ts j + φ)

/-- Function-level definitional equation for `highModeVec`. -/
theorem highModeVec_def {N : ℕ} (C₁ μ_hat ω_hat φ : ℝ) (ts : Fin N → ℝ) :
    highModeVec C₁ μ_hat ω_hat φ ts =
      fun j ↦ C₁ * Real.exp (μ_hat * ts j) * Real.cos (ω_hat * ts j + φ) := by rfl

/-- Pointwise evaluation of `highModeVec`. -/
@[simp, grind =] theorem highModeVec_apply {N : ℕ} (C₁ μ_hat ω_hat φ : ℝ) (ts : Fin N → ℝ)
    (j : Fin N) :
    highModeVec C₁ μ_hat ω_hat φ ts j =
      C₁ * Real.exp (μ_hat * ts j) * Real.cos (ω_hat * ts j + φ) := by rfl

/-- Sampled Monte Carlo noise vector $j \mapsto d_j \varepsilon_j$ with diagonal amplitude `d`. -/
noncomputable def mcNoiseVec {N : ℕ} (d ε : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ d j * ε j

/-- Function-level definitional equation for `mcNoiseVec`. -/
theorem mcNoiseVec_def {N : ℕ} (d ε : Fin N → ℝ) :
    mcNoiseVec d ε = fun j ↦ d j * ε j := by rfl

/-- Pointwise evaluation of `mcNoiseVec`. -/
@[simp, grind =] theorem mcNoiseVec_apply {N : ℕ} (d ε : Fin N → ℝ) (j : Fin N) :
    mcNoiseVec d ε j = d j * ε j := by rfl

/-- Diagonal matrix-vector representation `mcNoiseVec d ε = Matrix.diagonal d *ᵥ ε`. -/
theorem mcNoiseVec_eq_diagonal_mulVec {N : ℕ} (d ε : Fin N → ℝ) :
    mcNoiseVec d ε = Matrix.diagonal d *ᵥ ε := by
  ext j; simp [Matrix.mulVec_diagonal]

/-- When `(gramMatrix (lsqDesignMat μ ω ts)).det` is a unit, `multipleOlsEstimate` characterizes
the unique Euclidean least-squares solution of `lsqDesignMat μ ω ts`. -/
theorem isLeastSquaresSol_lsqDesignMat_iff {M N : ℕ} (μ ω : Fin M → ℝ) (ts : Fin N → ℝ)
    (hX : IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det)
    (Y : Fin N → ℝ) (β : Fin M × Fin 2 → ℝ) :
    (lsqDesignMat μ ω ts).IsLeastSquaresSol (WithLp.toLp 2 Y) (WithLp.toLp 2 β) ↔
      β = ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) Y := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, ← ProbabilityTheory.gramMatrix_def]
  rw [← ProbabilityTheory.isMinOn_olsObjective_iff_normalEq,
    ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hX]

/-- Exact ordinary-least-squares error decomposition: when the Gram matrix of `lsqDesignMat` is
invertible and `Y = X *ᵥ β₀ + mcNoiseVec d ε + highModeVec C₁ μ_hat ω_hat φ ts`, the estimation
error `multipleOlsEstimate X Y - β₀` splits additively into Monte Carlo and high-mode terms. -/
theorem lsq_error_decomposition {M N : ℕ} (μ ω : Fin M → ℝ) (ts : Fin N → ℝ)
    (hX : IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det)
    (β₀ : Fin M × Fin 2 → ℝ) (d ε : Fin N → ℝ) (C₁ μ_hat ω_hat φ : ℝ) {Y : Fin N → ℝ}
    (hY : Y = lsqDesignMat μ ω ts *ᵥ β₀ + mcNoiseVec d ε + highModeVec C₁ μ_hat ω_hat φ ts) :
    ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) Y - β₀ =
      ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) (mcNoiseVec d ε) +
        ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
          (highModeVec C₁ μ_hat ω_hat φ ts) := by
  rw [hY, add_assoc, ProbabilityTheory.multipleOlsEstimate_mulVec_add hX,
    ProbabilityTheory.multipleOlsEstimate_add, add_sub_cancel_left]

/-- Equivalence of Gram determinant invertibility between `lsqDesignMat` and `normDesignMat`. -/
theorem isUnit_det_gramMatrix_lsqDesignMat_iff_normDesignMat {M N : ℕ} (μ ω : Fin M → ℝ)
    (T_s : ℝ) (ts : Fin N → ℝ) :
    IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det ↔
      IsUnit (ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts)).det := by
  have hgram : ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts) =
      (scaleDiag μ T_s)ᵀ * ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts) *
        scaleDiag μ T_s := by
    simp only [ProbabilityTheory.gramMatrix_def,
      lsqDesignMat_eq_normDesignMat_mul_scaleDiag μ ω T_s ts, Matrix.transpose_mul,
      Matrix.mul_assoc]
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hscale := isUnit_det_scaleDiag μ T_s
  exact ⟨fun h ↦ ((IsUnit.mul_iff.mp (IsUnit.mul_iff.mp h).1).2),
    fun h ↦ (hscale.mul h).mul hscale⟩

/-- Exact mode-wise exponential scale separation for `multipleOlsEstimate`: the `(k, s)` entry of
the unnormalized OLS estimate equals $e^{-\mu_k T_s}$ times the shift-normalized OLS estimate. -/
theorem multipleOlsEstimate_lsqDesignMat_eq_exp_neg_mul {M N : ℕ} (μ ω : Fin M → ℝ) (T_s : ℝ)
    (ts : Fin N → ℝ) (hX : IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det)
    (Z : Fin N → ℝ) (p : Fin M × Fin 2) :
    ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) Z p =
      Real.exp (-μ p.1 * T_s) *
        ProbabilityTheory.multipleOlsEstimate (normDesignMat μ ω T_s ts) Z p := by
  have hXn := (isUnit_det_gramMatrix_lsqDesignMat_iff_normDesignMat μ ω T_s ts).mp hX
  rw [lsqDesignMat_eq_normDesignMat_mul_scaleDiag μ ω T_s ts, scaleDiag_def,
    ProbabilityTheory.multipleOlsEstimate_mul_diagonal (fun _ ↦ Real.exp_ne_zero _) hXn Z p,
    neg_mul, Real.exp_neg]

/-- Concrete square-case (`M = 1, N = 2`) witness that `Xᵀ *ᵥ β₀` disagrees with the true forward
model `X *ᵥ β₀` and fails to recover `β₀` under `multipleOlsEstimate`, whereas `X *ᵥ β₀` recovers
`β₀` identically. -/
theorem erratum_y_decomposition_transpose :
    let μ : Fin 1 → ℝ := ![-1]
    let ω : Fin 1 → ℝ := ![1]
    let ts : Fin 2 → ℝ := equipartitionTime 2 0 1
    let e : Fin 1 × Fin 2 ≃ Fin 2 :=
      ⟨fun p ↦ p.2, fun j ↦ (0, j), fun ⟨k, _⟩ ↦ by fin_cases k; rfl, fun _ ↦ rfl⟩
    let X_sq : Matrix (Fin 2) (Fin 2) ℝ := (lsqDesignMat μ ω ts).submatrix id e.symm
    let β₀ : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 0 else 1
    X_sqᵀ *ᵥ (β₀ ∘ e.symm) ≠ X_sq *ᵥ (β₀ ∘ e.symm) ∧
      ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
        (lsqDesignMat μ ω ts *ᵥ β₀) = β₀ ∧
      ProbabilityTheory.multipleOlsEstimate X_sq (X_sqᵀ *ᵥ (β₀ ∘ e.symm)) ≠ β₀ ∘ e.symm := by
  intro μ ω ts e X_sq β₀
  have hunit : IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det :=
    lsqDesignMat_fin_one_two_witness.1
  have hrec := ProbabilityTheory.multipleOlsEstimate_mulVec hunit β₀
  have hcos_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hne : X_sqᵀ *ᵥ (β₀ ∘ e.symm) ≠ X_sq *ᵥ (β₀ ∘ e.symm) := fun heq ↦ by
    have h0 := congrFun heq 0
    simp only [X_sq, ts, μ, ω, β₀, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Equiv.coe_fn_symm_mk,
      Function.comp_apply, Fin.isValue, ite_true, one_ne_zero, ite_false, mul_zero, mul_one,
      zero_add, lsqDesignMat_apply, equipartitionTime_apply, modeBasis_apply_zero,
      modeBasis_apply_one, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero] at h0
    norm_num at h0
    exact hcos_pos.ne' h0
  refine ⟨hne, hrec, fun hest ↦ hne ?_⟩
  have hgram_sq : IsUnit (ProbabilityTheory.gramMatrix X_sq).det := by
    have h1 : (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).reindex e e =
        ProbabilityTheory.gramMatrix X_sq := by
      ext i j; simp [X_sq, ProbabilityTheory.gramMatrix_apply, Matrix.reindex_apply]
    rwa [← h1, Matrix.det_reindex_self]
  have h_inj := (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X_sqᵀ).mp (by
    have hdet : (ProbabilityTheory.gramMatrix X_sq).det = X_sq.det * X_sq.det := by
      rw [ProbabilityTheory.gramMatrix_def, Matrix.det_mul, Matrix.det_transpose]
    have hx : IsUnit X_sq.det := (IsUnit.mul_iff.mp (hdet ▸ hgram_sq)).1
    rw [ProbabilityTheory.gramMatrix_def, Matrix.transpose_transpose, Matrix.det_mul,
      Matrix.det_transpose]
    exact hx.mul hx)
  have hnormal := ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate hgram_sq
    (X_sqᵀ *ᵥ (β₀ ∘ e.symm))
  rw [hest, ProbabilityTheory.gramMatrix_def, ← Matrix.mulVec_mulVec] at hnormal
  exact (h_inj hnormal).symm

end DeterministicErrorDecomposition

/-! ### Oscillatory Exponential Integral Bounds and High-Mode OLS Error Bound -/

section OscillatoryIntegralAndHighModeBound

private noncomputable def expCosAntideriv (a b ψ u : ℝ) : ℝ :=
  Real.exp (a * u) * (a * Real.cos (b * u + ψ) + b * Real.sin (b * u + ψ)) / (a ^ 2 + b ^ 2)

private theorem hasDerivAt_expCosAntideriv {a : ℝ} (ha : a ≠ 0) (b ψ u : ℝ) :
    HasDerivAt (expCosAntideriv a b ψ) (Real.exp (a * u) * Real.cos (b * u + ψ)) u := by
  have hden : a ^ 2 + b ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha)
    (sq_nonneg b)).ne'
  have hexp : HasDerivAt (fun x ↦ Real.exp (a * x)) (Real.exp (a * u) * a) u := by
    simpa [mul_comm] using ((hasDerivAt_id u).const_mul a).exp
  have hlin : HasDerivAt (fun x ↦ b * x + ψ) b u := by
    simpa using ((hasDerivAt_id u).const_mul b).add_const ψ
  have htrig : HasDerivAt (fun x ↦ a * Real.cos (b * x + ψ) + b * Real.sin (b * x + ψ))
      (a * (-Real.sin (b * u + ψ) * b) + b * (Real.cos (b * u + ψ) * b)) u :=
    (hlin.cos.const_mul a).add (hlin.sin.const_mul b)
  change HasDerivAt (fun x ↦ Real.exp (a * x) *
      (a * Real.cos (b * x + ψ) + b * Real.sin (b * x + ψ)) / (a ^ 2 + b ^ 2)) _ u
  convert (hexp.fun_mul htrig).div_const (a ^ 2 + b ^ 2) using 1
  field_simp [hden]; ring

private theorem abs_expCosAntideriv_le {a : ℝ} (ha : a < 0) (b ψ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    |expCosAntideriv a b ψ u| ≤ |a|⁻¹ := by
  have ha_abs : 0 < |a| := abs_pos.mpr ha.ne
  have hden : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha.ne) (sq_nonneg b)
  let X := a * Real.cos (b * u + ψ) + b * Real.sin (b * u + ψ)
  have hX_sq : X ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq (b * u + ψ)
    have hlag := sq_nonneg (a * Real.sin (b * u + ψ) - b * Real.cos (b * u + ψ))
    dsimp [X]; nlinarith
  have hprod_sq : (|a| * |X|) ^ 2 ≤ (a ^ 2 + b ^ 2) ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hprod : |a| * |X| ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (|a| * |X|), sq_nonneg (a ^ 2 + b ^ 2), abs_nonneg a, abs_nonneg X]
  have hquot : |X| / (a ^ 2 + b ^ 2) ≤ |a|⁻¹ := by
    rw [div_le_iff₀ hden, inv_mul_eq_div, le_div_iff₀ ha_abs, mul_comm]; exact hprod
  have hexp_le : Real.exp (a * u) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    ha.le hu)
  dsimp [expCosAntideriv]
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right hexp_le (div_nonneg (abs_nonneg X) hden.le)).trans
    (by simpa only [one_mul] using hquot)

/-- Uniform integral bound `|∫ u in 0..L, e^{a u} cos(b u + ψ)| ≤ 2 / |a|` for `a < 0` and
`0 ≤ L`, independent of the frequency `b`, phase `ψ`, and horizon `L`. -/
theorem abs_integral_exp_mul_cos_le {a L : ℝ} (ha : a < 0) (hL : 0 ≤ L) (b ψ : ℝ) :
    |∫ u in (0 : ℝ)..L, Real.exp (a * u) * Real.cos (b * u + ψ)| ≤ 2 / |a| := by
  have hint : IntervalIntegrable (fun u ↦ Real.exp (a * u) * Real.cos (b * u + ψ))
      MeasureTheory.volume 0 L := (by fun_prop : Continuous _).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_expCosAntideriv ha.ne b ψ u) hint]
  calc |expCosAntideriv a b ψ L - expCosAntideriv a b ψ 0|
      ≤ |expCosAntideriv a b ψ L| + |expCosAntideriv a b ψ 0| := abs_sub _ _
    _ ≤ |a|⁻¹ + |a|⁻¹ := add_le_add (abs_expCosAntideriv_le ha b ψ hL)
          (abs_expCosAntideriv_le ha b ψ le_rfl)
    _ = 2 / |a| := by ring

/-- Uniform damped product-of-trigonometrics integral bounds on `[0, L]` (`a < 0`, `0 ≤ L`) for
both cosine-cosine and sine-cosine mode products. -/
theorem abs_integral_exp_trig_mul_cos_le {a L : ℝ} (ha : a < 0) (hL : 0 ≤ L)
    (ω_i ω_hat θ₁ θ₂ : ℝ) :
    |∫ u in (0 : ℝ)..L,
        Real.exp (a * u) * Real.cos (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂)| ≤ 2 / |a| ∧
      |∫ u in (0 : ℝ)..L,
        Real.exp (a * u) * Real.sin (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂)| ≤ 2 / |a| := by
  have h1 : ∀ b₁ ψ₁ b₂ ψ₂ : ℝ,
      |∫ u in (0 : ℝ)..L, (2⁻¹ : ℝ) * (Real.exp (a * u) * Real.cos (b₁ * u + ψ₁) +
          Real.exp (a * u) * Real.cos (b₂ * u + ψ₂))| ≤ 2 / |a| := fun b₁ ψ₁ b₂ ψ₂ ↦ by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable 0 L)
      ((by fun_prop : Continuous _).intervalIntegrable 0 L), abs_mul, abs_of_pos (by positivity)]
    have hb1 := abs_integral_exp_mul_cos_le ha hL b₁ ψ₁
    have hb2 := abs_integral_exp_mul_cos_le ha hL b₂ ψ₂
    linarith [abs_add_le (∫ u in (0 : ℝ)..L, Real.exp (a * u) * Real.cos (b₁ * u + ψ₁))
      (∫ u in (0 : ℝ)..L, Real.exp (a * u) * Real.cos (b₂ * u + ψ₂))]
  refine ⟨?_, ?_⟩
  · have hcc : (fun u ↦ Real.exp (a * u) * Real.cos (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂)) =
        fun u ↦ (2⁻¹ : ℝ) * (Real.exp (a * u) * Real.cos ((ω_i - ω_hat) * u + (θ₁ - θ₂)) +
          Real.exp (a * u) * Real.cos ((ω_i + ω_hat) * u + (θ₁ + θ₂))) := by
      ext u
      have hsub := Real.cos_sub (ω_i * u + θ₁) (ω_hat * u + θ₂)
      have hadd := Real.cos_add (ω_i * u + θ₁) (ω_hat * u + θ₂)
      rw [show (ω_i - ω_hat) * u + (θ₁ - θ₂) = (ω_i * u + θ₁) - (ω_hat * u + θ₂) by ring,
        show (ω_i + ω_hat) * u + (θ₁ + θ₂) = (ω_i * u + θ₁) + (ω_hat * u + θ₂) by ring,
        hsub, hadd]
      ring
    rw [hcc]; exact h1 _ _ _ _
  · have hsc : (fun u ↦ Real.exp (a * u) * Real.sin (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂)) =
        fun u ↦ (2⁻¹ : ℝ) *
          (Real.exp (a * u) * Real.cos ((ω_i - ω_hat) * u + (θ₁ - θ₂ - Real.pi / 2)) +
            Real.exp (a * u) * Real.cos ((ω_i + ω_hat) * u + (θ₁ + θ₂ - Real.pi / 2))) := by
      ext u
      have hcos_shift : ∀ z : ℝ, Real.cos (z - Real.pi / 2) = Real.sin z := fun z ↦ by
        rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      have hsub := Real.sin_sub (ω_i * u + θ₁) (ω_hat * u + θ₂)
      have hadd := Real.sin_add (ω_i * u + θ₁) (ω_hat * u + θ₂)
      rw [show (ω_i - ω_hat) * u + (θ₁ - θ₂ - Real.pi / 2) =
            ((ω_i * u + θ₁) - (ω_hat * u + θ₂)) - Real.pi / 2 by ring,
        show (ω_i + ω_hat) * u + (θ₁ + θ₂ - Real.pi / 2) =
            ((ω_i * u + θ₁) + (ω_hat * u + θ₂)) - Real.pi / 2 by ring,
        hcos_shift, hcos_shift, hsub, hadd]
      ring
    rw [hsc]; exact h1 _ _ _ _

/-- Non-asymptotic `O(1 / N)` discretization bound between the `N`-point `equipartitionTime`
average on `[0, L]` (`2 ≤ N`, `0 < L`) and `L⁻¹ * ∫ u in 0..L, g u` for a `C¹` function `g`. -/
theorem abs_equipartitionSum_sub_intervalIntegral_le {N : ℕ} (hN : 2 ≤ N) {L : ℝ} (hL : 0 < L)
    {g g' : ℝ → ℝ} (hg_deriv : ∀ x, HasDerivAt g (g' x) x) (hg'_cont : Continuous g')
    {M_bd K_lip : ℝ} (hK_nn : 0 ≤ K_lip)
    (hg_bd : ∀ u ∈ Set.Icc 0 L, |g u| ≤ M_bd) (hg'_bd : ∀ u ∈ Set.Icc 0 L, |g' u| ≤ K_lip) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, g (equipartitionTime N 0 L j) - L⁻¹ * ∫ u in (0 : ℝ)..L, g u| ≤
      (2 * M_bd + 2 * K_lip * L) / (N : ℝ) := by
  have hg_cont : Continuous g :=
    Differentiable.continuous fun x ↦ (hg_deriv x).differentiableAt
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, N = K + 1 := ⟨N - 1, by omega⟩
  have hK_pos_nat : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos_nat
  have hN_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let h : ℝ := L / (K : ℝ)
  have hh_pos : 0 < h := div_pos hL hK_pos
  have hKh : (K : ℝ) * h = L := mul_div_cancel₀ L hK_pos.ne'
  have hcell_sub : ∀ i < K, Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) ⊆ Set.Icc 0 L :=
    fun i hi ↦ Set.Icc_subset_Icc (by positivity)
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) hh_pos.le).trans_eq hKh)
  have hint_eq : ∑ i ∈ Finset.range K, ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), g u =
      ∫ u in (0 : ℝ)..L, g u := by
    simpa only [Nat.cast_zero, zero_mul, hKh] using
      intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
        (a := fun k : ℕ ↦ (k : ℝ) * h) (f := g) (n := K) fun _ _ ↦
        hg_cont.intervalIntegrable _ _
  let S_K : ℝ := (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, g ((i : ℝ) * h)
  have hleft_err : |S_K - L⁻¹ * ∫ u in (0 : ℝ)..L, g u| ≤ K_lip * L / (K : ℝ) := by
    have hSK_eq : S_K = L⁻¹ * ∑ i ∈ Finset.range K,
        ∫ _ in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), g ((i : ℝ) * h) := by
      dsimp [S_K]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((i + 1 : ℕ) : ℝ) * h - (i : ℝ) * h = h by push_cast; ring]
      dsimp [h]; field_simp [hL.ne', hK_pos.ne']
    rw [hSK_eq, ← hint_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr hL)]
    have hcell : ∀ i ∈ Finset.range K,
        |(∫ _ in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), g ((i : ℝ) * h)) -
          ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), g u| ≤ (K_lip * h) * h := fun i hi ↦ by
      have hi_lt := Finset.mem_range.mp hi
      have hle : (i : ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h := by push_cast; linarith
      rw [← intervalIntegral.integral_sub intervalIntegrable_const
        (hg_cont.intervalIntegrable _ _)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K_lip * h)
        (a := (i : ℝ) * h) (b := ((i + 1 : ℕ) : ℝ) * h)
        (f := fun u ↦ g ((i : ℝ) * h) - g u) fun u hu ↦ by
        rw [Set.uIoc_of_le hle] at hu
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := g) (f' := g') (a := (i : ℝ) * h) (b := u)
          (fun x _ ↦ hg_deriv x) (hg'_cont.intervalIntegrable _ _)
        have hftc_bd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K_lip)
          (a := (i : ℝ) * h) (b := u) (f := g') fun x hx ↦ by
          rw [Set.uIoc_of_le hu.1.le] at hx
          simpa [Real.norm_eq_abs] using hg'_bd x (hcell_sub i hi_lt ⟨hx.1.le, hx.2.trans hu.2⟩)
        rw [hftc, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu.1)] at hftc_bd
        have hu_le : u - (i : ℝ) * h ≤ h := by
          have h2 := hu.2; push_cast at h2; linarith
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hftc_bd.trans (mul_le_mul_of_nonneg_left hu_le hK_nn)
      rwa [Real.norm_eq_abs, show |(((i + 1 : ℕ) : ℝ) * h) - (i : ℝ) * h| = h by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left,
          abs_of_pos hh_pos]] at hbd
    calc L⁻¹ * |∑ i ∈ Finset.range K, _|
        ≤ L⁻¹ * ∑ _ ∈ Finset.range K, (K_lip * h) * h := mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)) (inv_pos.mpr hL).le
      _ = K_lip * L / (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [h]; field_simp [hL.ne', hK_pos.ne']
  have hSK_abs : |S_K| ≤ M_bd := by
    dsimp [S_K]; rw [abs_mul, abs_of_pos (inv_pos.mpr hK_pos)]
    calc (K : ℝ)⁻¹ * |∑ i ∈ Finset.range K, g ((i : ℝ) * h)|
        ≤ (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, M_bd := mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
              hg_bd _ (hcell_sub i (Finset.mem_range.mp hi) ⟨le_rfl, by push_cast; linarith⟩)))
            (inv_pos.mpr hK_pos).le
      _ = M_bd := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hK_pos.ne']
  have hsplit :
      ((K + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (K + 1), g (equipartitionTime (K + 1) 0 L j) - S_K =
        ((K + 1 : ℕ) : ℝ)⁻¹ * (g L - S_K) := by
    rw [Fin.sum_univ_castSucc]
    have hsum_eq : (∑ i : Fin K, g (equipartitionTime (K + 1) 0 L i.castSucc)) =
        (K : ℝ) * S_K := by
      dsimp [S_K]; rw [← Fin.sum_univ_eq_sum_range, mul_inv_cancel_left₀ hK_pos.ne']
      refine Finset.sum_congr rfl fun i _ ↦ congrArg g ?_
      simp only [equipartitionTime_apply, zero_add, Fin.val_castSucc, Nat.add_sub_cancel, h]
      ring
    have hlast : equipartitionTime (K + 1) 0 L (Fin.last K) = L := by
      simpa using equipartitionTime_last hN 0 L
    rw [hsum_eq, hlast]; push_cast; field_simp [hN_pos.ne']; ring
  have hshift_err : |((K + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (K + 1),
        g (equipartitionTime (K + 1) 0 L j) - S_K| ≤ 2 * M_bd / ((K + 1 : ℕ) : ℝ) := by
    rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hN_pos), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have hgL : |g L| ≤ M_bd := hg_bd L ⟨hL.le, le_rfl⟩
    linarith [abs_sub (g L) S_K]
  have hK_two : K_lip * L / (K : ℝ) ≤ 2 * K_lip * L / ((K + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hK_pos hN_pos]
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos_nat
    push_cast; nlinarith [mul_nonneg hK_nn hL.le]
  calc |((K + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (K + 1), g (equipartitionTime (K + 1) 0 L j) -
          L⁻¹ * ∫ u in (0 : ℝ)..L, g u|
      ≤ |((K + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (K + 1), g (equipartitionTime (K + 1) 0 L j) - S_K| +
          |S_K - L⁻¹ * ∫ u in (0 : ℝ)..L, g u| := abs_sub_le _ _ _
    _ ≤ 2 * M_bd / ((K + 1 : ℕ) : ℝ) + 2 * K_lip * L / ((K + 1 : ℕ) : ℝ) :=
          add_le_add hshift_err (hleft_err.trans hK_two)
    _ = (2 * M_bd + 2 * K_lip * L) / ((K + 1 : ℕ) : ℝ) := by ring

/-- Positive quadratic lower bound on `normGramMat` implies `IsUnit (normGramMat ...).det` when
`0 < N`. -/
theorem isUnit_det_normGramMat_of_lower_bound {M N : ℕ} (hN : 0 < N) (μ ω : Fin M → ℝ)
    (T_s : ℝ) (ts : Fin N → ℝ) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ v, c * ∑ p, v p ^ 2 ≤ v ⬝ᵥ (normGramMat μ ω T_s ts *ᵥ v)) :
    IsUnit (normGramMat μ ω T_s ts).det := by
  have hX := isUnit_det_gramMatrix_lsqDesignMat_of_lower_bound μ ω T_s ts hc hlb
  have hXn := (isUnit_det_gramMatrix_lsqDesignMat_iff_normDesignMat μ ω T_s ts).mp hX
  rw [normGramMat_def, Matrix.det_smul]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')))).mul
    hXn

/-- Expresses `multipleOlsEstimate (normDesignMat ...)` via `(normGramMat ...)⁻¹` and the sample
average `(N : ℝ)⁻¹ • (X_normᵀ *ᵥ Z)` when `0 < N` and `(normGramMat ...).det` is a unit. -/
theorem multipleOlsEstimate_normDesignMat_eq_inv_normGramMat {M N : ℕ} (hN : 0 < N)
    (μ ω : Fin M → ℝ) (T_s : ℝ) (ts : Fin N → ℝ)
    (hG : IsUnit (normGramMat μ ω T_s ts).det) (Z : Fin N → ℝ) :
    ProbabilityTheory.multipleOlsEstimate (normDesignMat μ ω T_s ts) Z =
      (normGramMat μ ω T_s ts)⁻¹ *ᵥ ((N : ℝ)⁻¹ • ((normDesignMat μ ω T_s ts)ᵀ *ᵥ Z)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hgram_eq : ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts) =
      (N : ℝ) • normGramMat μ ω T_s ts := by
    rw [normGramMat_def, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
  have hgram_unit : IsUnit (ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts)).det := by
    rw [hgram_eq, Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hN_ne)).mul hG
  have hinv_eq : (ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts))⁻¹ =
      (N : ℝ)⁻¹ • (normGramMat μ ω T_s ts)⁻¹ := by
    let A := ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts)
    have hmul : A * ((N : ℝ)⁻¹ • (normGramMat μ ω T_s ts)⁻¹) = 1 := by
      dsimp [A]
      rw [hgram_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hN_ne, one_smul,
        Matrix.mul_nonsing_inv _ hG]
    calc A⁻¹ = A⁻¹ * (A * ((N : ℝ)⁻¹ • (normGramMat μ ω T_s ts)⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = (N : ℝ)⁻¹ • (normGramMat μ ω T_s ts)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hgram_unit, Matrix.one_mul]
  rw [ProbabilityTheory.multipleOlsEstimate_def, hinv_eq, Matrix.smul_mulVec, Matrix.mulVec_smul]

/-- Euclidean operator-norm bound `∑ p, (G⁻¹ *ᵥ w) p ^ 2 ≤ c⁻² * ∑ p, w p ^ 2` for any coerced
matrix `G` (`c > 0`, `∀ v, c * ∑ p, v p ^ 2 ≤ v ⬝ᵥ (G *ᵥ v)`). -/
theorem sum_sq_inv_mulVec_le_of_lower_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix κ κ ℝ} (hG : IsUnit G.det) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ v : κ → ℝ, c * ∑ p, v p ^ 2 ≤ v ⬝ᵥ (G *ᵥ v)) (w : κ → ℝ) :
    ∑ p, (G⁻¹ *ᵥ w) p ^ 2 ≤ c⁻¹ ^ 2 * ∑ p, w p ^ 2 := by
  let u := G⁻¹ *ᵥ w
  have hGu : G *ᵥ u = w := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  have hquad : c * ∑ p, u p ^ 2 ≤ u ⬝ᵥ w := by simpa only [hGu] using hlb u
  have hsq_nn : 0 ≤ ∑ p : κ, (c * u p - w p) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ p : κ, (c * u p - w p) ^ 2) =
      c ^ 2 * (∑ p, u p ^ 2) - 2 * c * (u ⬝ᵥ w) + ∑ p, w p ^ 2 := by
    simp only [dotProduct, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hc2 : c ^ 2 * ∑ p, u p ^ 2 ≤ ∑ p, w p ^ 2 := by
    rw [hexp] at hsq_nn; nlinarith [mul_le_mul_of_nonneg_left hquad hc.le]
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ hc2_pos, mul_comm]
  exact hc2

/-- Diagonal upper and Schur-type lower bounds on `G⁻¹ p p` for any symmetric coerced matrix `G`. -/
theorem inv_diag_bounds_of_symm_lower_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix κ κ ℝ} (hSymm : Gᵀ = G) (hG : IsUnit G.det) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ v : κ → ℝ, c * ∑ q, v q ^ 2 ≤ v ⬝ᵥ (G *ᵥ v)) (p : κ) :
    0 < G⁻¹ p p ∧ G⁻¹ p p ≤ c⁻¹ ∧ 1 ≤ G⁻¹ p p * G p p := by
  let ep : κ → ℝ := Pi.single p 1
  let u : κ → ℝ := G⁻¹ *ᵥ ep
  have hGu : G *ᵥ u = ep := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  have hup_eq : u p = G⁻¹ p p := by simp [u, ep]
  have hudot : u ⬝ᵥ ep = G⁻¹ p p := by simp [ep, hup_eq]
  have hu_ne : ∃ q, u q ≠ 0 := by
    by_contra hnot; push Not at hnot
    have hu0 : u = 0 := funext hnot
    have : (1 : ℝ) = 0 := by have := congrFun hGu p; simp [hu0, ep] at this
    norm_num at this
  obtain ⟨q₀, hq₀⟩ := hu_ne
  have hsum_pos : 0 < ∑ q, u q ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hq₀)
    (Finset.single_le_sum (fun q _ ↦ sq_nonneg (u q)) (Finset.mem_univ q₀))
  have hquad_u : c * ∑ q, u q ^ 2 ≤ G⁻¹ p p := by
    have := hlb u; rwa [hGu, hudot] at this
  have hpos : 0 < G⁻¹ p p := (mul_pos hc hsum_pos).trans_le hquad_u
  have hup_sq : c * (G⁻¹ p p) ^ 2 ≤ G⁻¹ p p :=
    (mul_le_mul_of_nonneg_left (by
      rw [← hup_eq]; exact Finset.single_le_sum (fun q _ ↦ sq_nonneg (u q)) (Finset.mem_univ p))
      hc.le).trans hquad_u
  have hle_inv : G⁻¹ p p ≤ c⁻¹ := by
    have hcu : G⁻¹ p p * c ≤ 1 := by nlinarith
    calc G⁻¹ p p = (G⁻¹ p p * c) * c⁻¹ := by field_simp [hc.ne']
      _ ≤ 1 * c⁻¹ := mul_le_mul_of_nonneg_right hcu (inv_pos.mpr hc).le
      _ = c⁻¹ := one_mul _
  let a := G⁻¹ p p
  let v : κ → ℝ := a • ep - u
  have hv_nn : 0 ≤ v ⬝ᵥ (G *ᵥ v) := (mul_nonneg hc.le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hlb v)
  have huGep : u ⬝ᵥ (G *ᵥ ep) = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm, hGu]
    simp [ep]
  have hepGep : ep ⬝ᵥ (G *ᵥ ep) = G p p := by simp [ep, Matrix.mulVec_single]
  have hv_eq : v ⬝ᵥ (G *ᵥ v) = a * (a * G p p - 1) := by
    dsimp [v, a]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hGu, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_smul, hepGep, huGep, hudot]
    simp only [ep, Pi.smul_apply, smul_eq_mul, dotProduct_single, Pi.single_eq_same, mul_one]
    ring
  rw [hv_eq] at hv_nn
  have hschur : 1 ≤ a * G p p := by
    have : 0 ≤ a * G p p - 1 := nonneg_of_mul_nonneg_right hv_nn hpos
    linarith
  exact ⟨hpos, hle_inv, hschur⟩

private theorem abs_equipartition_exp_cos_prod_le {N : ℕ} (hN : 2 ≤ N) {L a : ℝ} (hL : 0 < L)
    (ha : a < 0) (ω_i ω_hat θ₁ θ₂ : ℝ) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, Real.exp (a * equipartitionTime N 0 L j) *
        Real.cos (ω_i * equipartitionTime N 0 L j + θ₁) *
        Real.cos (ω_hat * equipartitionTime N 0 L j + θ₂)| ≤
      (2 * L⁻¹) / |a| + (2 + 2 * (|a| + |ω_i| + |ω_hat|) * L) / (N : ℝ) := by
  let K_lip := |a| + |ω_i| + |ω_hat|
  let g : ℝ → ℝ := fun u ↦ Real.exp (a * u) * Real.cos (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂)
  let g' : ℝ → ℝ := fun u ↦ Real.exp (a * u) * (a * Real.cos (ω_i * u + θ₁) *
    Real.cos (ω_hat * u + θ₂) - ω_i * Real.sin (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂) -
    ω_hat * Real.cos (ω_i * u + θ₁) * Real.sin (ω_hat * u + θ₂))
  have hderiv : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
    have he : HasDerivAt (fun u ↦ Real.exp (a * u)) (Real.exp (a * x) * a) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).exp
    have hc1 :
        HasDerivAt (fun u ↦ Real.cos (ω_i * u + θ₁)) (-Real.sin (ω_i * x + θ₁) * ω_i) x := by
      simpa using (((hasDerivAt_id x).const_mul ω_i).add_const θ₁).cos
    have hc2 : HasDerivAt (fun u ↦ Real.cos (ω_hat * u + θ₂))
        (-Real.sin (ω_hat * x + θ₂) * ω_hat) x := by
      simpa using (((hasDerivAt_id x).const_mul ω_hat).add_const θ₂).cos
    change HasDerivAt (fun u ↦ Real.exp (a * u) * Real.cos (ω_i * u + θ₁) *
      Real.cos (ω_hat * u + θ₂)) _ x
    convert ((he.fun_mul hc1).fun_mul hc2) using 1; dsimp [g']; ring
  have hg_bd : ∀ u ∈ Set.Icc 0 L, |g u| ≤ 1 := fun u hu ↦ by
    dsimp [g]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (a * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha.le hu.1)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hexp1 (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_one) (abs_nonneg _)).trans
      (by simpa using Real.abs_cos_le_one (ω_hat * u + θ₂))
  have hg'_bd : ∀ u ∈ Set.Icc 0 L, |g' u| ≤ K_lip := fun u hu ↦ by
    dsimp [g']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (a * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha.le hu.1)
    have t1 : |a * Real.cos (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂)| ≤ |a| := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans
        (by simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg a))
    have t2 : |ω_i * Real.sin (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂)| ≤ |ω_i| := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans
        (by simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg ω_i))
    have t3 : |ω_hat * Real.cos (ω_i * u + θ₁) * Real.sin (ω_hat * u + θ₂)| ≤ |ω_hat| := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans
        (by simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg ω_hat))
    have htri : |a * Real.cos (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂) -
        ω_i * Real.sin (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂) -
        ω_hat * Real.cos (ω_i * u + θ₁) * Real.sin (ω_hat * u + θ₂)| ≤ K_lip := by
      dsimp [K_lip]
      linarith [abs_sub (a * Real.cos (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂) -
          ω_i * Real.sin (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂))
        (ω_hat * Real.cos (ω_i * u + θ₁) * Real.sin (ω_hat * u + θ₂)),
        abs_sub (a * Real.cos (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂))
          (ω_i * Real.sin (ω_i * u + θ₁) * Real.cos (ω_hat * u + θ₂))]
    exact (mul_le_mul hexp1 htri (abs_nonneg _) zero_le_one).trans (by simp)
  have hdisc := abs_equipartitionSum_sub_intervalIntegral_le hN hL hderiv
    (by dsimp [g']; fun_prop) (by dsimp [K_lip]; positivity) hg_bd hg'_bd
  have hint_bd : |L⁻¹ * ∫ u in (0 : ℝ)..L, g u| ≤ (2 * L⁻¹) / |a| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hL)]
    calc L⁻¹ * |∫ u in (0 : ℝ)..L, g u|
        ≤ L⁻¹ * (2 / |a|) := mul_le_mul_of_nonneg_left
            (abs_integral_exp_trig_mul_cos_le ha hL.le ω_i ω_hat θ₁ θ₂).1 (inv_pos.mpr hL).le
      _ = (2 * L⁻¹) / |a| := by ring
  let S := (N : ℝ)⁻¹ * ∑ j : Fin N, g (equipartitionTime N 0 L j)
  let I := L⁻¹ * ∫ u in (0 : ℝ)..L, g u
  calc |S| = |(S - I) + I| := by ring_nf
    _ ≤ |S - I| + |I| := abs_add_le _ _
    _ ≤ (2 * 1 + 2 * K_lip * L) / (N : ℝ) + (2 * L⁻¹) / |a| := add_le_add hdisc hint_bd
    _ = (2 * L⁻¹) / |a| + (2 + 2 * (|a| + |ω_i| + |ω_hat|) * L) / (N : ℝ) := by
        dsimp [K_lip]; ring

/-- **Deterministic High-Mode OLS Error Bound**: under negative decay rates bounded by `μ ⟨0, hM⟩`,
nonzero frequencies, and pairwise distinct `(μ k, |ω k|)`, there exist `N₀ ≥ 2` and positive
constants `C_int, C_disc` (independent of `μ_hat, ω_hat, φ, N, T_s`) bounding every mode `k` of
the high-mode OLS estimate by
$(C_{\mathrm{int}} / |\mu_1 + \hat\mu| + C_{\mathrm{disc}}(|\hat\mu| + |\hat\omega| + 1)/N)
e^{(\hat\mu - \mu_k) T_s}$. -/
theorem highMode_ols_bound {M : ℕ} (hM : 0 < M) (μ ω : Fin M → ℝ) {L : ℝ} (hL : 0 < L)
    (hμ_neg : ∀ k, μ k < 0) (hμ_le : ∀ k, μ k ≤ μ ⟨0, hM⟩) (hω : ∀ k, ω k ≠ 0)
    (hpair : ∀ k₁ k₂, k₁ ≠ k₂ → (μ k₁, |ω k₁|) ≠ (μ k₂, |ω k₂|)) (C₁ : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ C_int C_disc : ℝ, 0 < C_int ∧ 0 < C_disc ∧
      ∀ {μ_hat ω_hat : ℝ}, μ_hat < 0 → (∀ k, |μ k| < |μ_hat|) → (∀ k, |ω k| < |ω_hat|) →
      ∀ (φ : ℝ) ⦃N : ℕ⦄, N₀ ≤ N → ∀ (T_s : ℝ) (k : Fin M),
        let ts := equipartitionTime N T_s L
        let β_h := ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
          (highModeVec C₁ μ_hat ω_hat φ ts)
        Real.sqrt (β_h (k, 0) ^ 2 + β_h (k, 1) ^ 2) ≤
          (C_int / |μ ⟨0, hM⟩ + μ_hat| + C_disc * (|μ_hat| + |ω_hat| + 1) / (N : ℝ)) *
            Real.exp ((μ_hat - μ k) * T_s) := by
  obtain ⟨c, hc_pos, N₀, hN₀_ge, hgram_bd⟩ :=
    exists_uniform_normGramMat_lower_bound μ ω hL hω hpair
  let factor : ℝ := c⁻¹ * Real.sqrt (2 * (M : ℝ)) * (|C₁| + 1)
  have hfactor_pos : 0 < factor := by
    dsimp [factor]
    exact mul_pos (mul_pos (inv_pos.mpr hc_pos) (Real.sqrt_pos.mpr (by positivity))) (by positivity)
  refine ⟨N₀, hN₀_ge, factor * (2 * L⁻¹), factor * (4 * L + 2),
    mul_pos hfactor_pos (by positivity), mul_pos hfactor_pos (by positivity),
    fun {μ_hat ω_hat} hμ_hat_neg hμ_hat_gt hω_hat_gt φ N hN T_s k ↦ ?_⟩
  have hN2 : 2 ≤ N := le_trans hN₀_ge hN
  have hN_pos : 0 < N := by omega
  obtain ⟨hlb, hdet_X⟩ := hgram_bd N hN T_s
  let ts := equipartitionTime N T_s L
  have hdet_G := isUnit_det_normGramMat_of_lower_bound hN_pos μ ω T_s ts hc_pos hlb
  let w : Fin M × Fin 2 → ℝ :=
    (N : ℝ)⁻¹ • ((normDesignMat μ ω T_s ts)ᵀ *ᵥ highModeVec C₁ μ_hat ω_hat φ ts)
  have hμ0_sum_neg : μ ⟨0, hM⟩ + μ_hat < 0 := add_neg (hμ_neg ⟨0, hM⟩) hμ_hat_neg
  have habs_μ0_pos : 0 < |μ ⟨0, hM⟩ + μ_hat| := abs_pos.mpr hμ0_sum_neg.ne
  let B_raw : ℝ := (2 * L⁻¹) / |μ ⟨0, hM⟩ + μ_hat| +
    (4 * L + 2) * (|μ_hat| + |ω_hat| + 1) / (N : ℝ)
  have hB_raw_nn : 0 ≤ B_raw := by dsimp [B_raw]; positivity
  have hw_bd : ∀ p : Fin M × Fin 2, |w p| ≤ (|C₁| + 1) * Real.exp (μ_hat * T_s) * B_raw := by
    rintro ⟨i, s⟩
    have hai_neg : μ i + μ_hat < 0 := add_neg (hμ_neg i) hμ_hat_neg
    have habs_le : |μ ⟨0, hM⟩ + μ_hat| ≤ |μ i + μ_hat| := by
      rw [abs_of_neg hμ0_sum_neg, abs_of_neg hai_neg]; linarith [hμ_le i]
    have hint_le : (2 * L⁻¹) / |μ i + μ_hat| ≤ (2 * L⁻¹) / |μ ⟨0, hM⟩ + μ_hat| :=
      div_le_div_of_nonneg_left (by positivity) habs_μ0_pos habs_le
    have hK_le : 2 + 2 * (|μ i + μ_hat| + |ω i| + |ω_hat|) * L ≤
        (4 * L + 2) * (|μ_hat| + |ω_hat| + 1) := by
      have h1 : |μ i + μ_hat| ≤ |μ i| + |μ_hat| := abs_add_le (μ i) μ_hat
      have h2 := (hμ_hat_gt i).le
      have h3 := (hω_hat_gt i).le
      nlinarith [abs_nonneg μ_hat, abs_nonneg ω_hat]
    fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · have hw_eq : w (i, 0) = C₁ * Real.exp (μ_hat * T_s) *
          ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.exp ((μ i + μ_hat) * equipartitionTime N 0 L j) *
            Real.cos (ω i * equipartitionTime N 0 L j + ω i * T_s) *
            Real.cos (ω_hat * equipartitionTime N 0 L j + (ω_hat * T_s + φ))) := by
        simp only [w, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, normDesignMat_apply_zero, highModeVec_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hts : ts j = T_s + equipartitionTime N 0 L j := equipartitionTime_eq_add N T_s L j
        rw [hts, add_sub_cancel_left, show μ_hat * (T_s + equipartitionTime N 0 L j) =
          μ_hat * T_s + μ_hat * equipartitionTime N 0 L j by ring, Real.exp_add,
          show (μ i + μ_hat) * equipartitionTime N 0 L j =
            μ i * equipartitionTime N 0 L j + μ_hat * equipartitionTime N 0 L j by ring,
          Real.exp_add,
          show ω i * (T_s + equipartitionTime N 0 L j) =
            ω i * equipartitionTime N 0 L j + ω i * T_s by ring,
          show ω_hat * (T_s + equipartitionTime N 0 L j) + φ =
            ω_hat * equipartitionTime N 0 L j + (ω_hat * T_s + φ) by ring]
        ring
      have hbd := (abs_equipartition_exp_cos_prod_le hN2 hL hai_neg (ω i) ω_hat (ω i * T_s)
        (ω_hat * T_s + φ)).trans (add_le_add hint_le
          (div_le_div_of_nonneg_right hK_le (Nat.cast_nonneg N)))
      rw [hw_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hbd
        (abs_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
    · have hw_eq : w (i, 1) = C₁ * Real.exp (μ_hat * T_s) *
          ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.exp ((μ i + μ_hat) * equipartitionTime N 0 L j) *
            Real.cos (ω i * equipartitionTime N 0 L j + (ω i * T_s - Real.pi / 2)) *
            Real.cos (ω_hat * equipartitionTime N 0 L j + (ω_hat * T_s + φ))) := by
        simp only [w, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, normDesignMat_apply_one, highModeVec_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hts : ts j = T_s + equipartitionTime N 0 L j := equipartitionTime_eq_add N T_s L j
        have hcs : Real.cos (ω i * equipartitionTime N 0 L j + (ω i * T_s - Real.pi / 2)) =
            Real.sin (ω i * (T_s + equipartitionTime N 0 L j)) := by
          rw [show ω i * equipartitionTime N 0 L j + (ω i * T_s - Real.pi / 2) =
            ω i * (T_s + equipartitionTime N 0 L j) - Real.pi / 2 by ring,
            Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
          ring
        rw [hcs, hts, add_sub_cancel_left, show μ_hat * (T_s + equipartitionTime N 0 L j) =
          μ_hat * T_s + μ_hat * equipartitionTime N 0 L j by ring, Real.exp_add,
          show (μ i + μ_hat) * equipartitionTime N 0 L j =
            μ i * equipartitionTime N 0 L j + μ_hat * equipartitionTime N 0 L j by ring,
          Real.exp_add,
          show ω_hat * (T_s + equipartitionTime N 0 L j) + φ =
            ω_hat * equipartitionTime N 0 L j + (ω_hat * T_s + φ) by ring]
        ring
      have hbd := (abs_equipartition_exp_cos_prod_le hN2 hL hai_neg (ω i) ω_hat
        (ω i * T_s - Real.pi / 2) (ω_hat * T_s + φ)).trans (add_le_add hint_le
          (div_le_div_of_nonneg_right hK_le (Nat.cast_nonneg N)))
      rw [hw_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hbd
        (abs_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
  let β_norm := ProbabilityTheory.multipleOlsEstimate (normDesignMat μ ω T_s ts)
    (highModeVec C₁ μ_hat ω_hat φ ts)
  have hβ_norm_eq : β_norm = (normGramMat μ ω T_s ts)⁻¹ *ᵥ w :=
    multipleOlsEstimate_normDesignMat_eq_inv_normGramMat hN_pos μ ω T_s ts hdet_G _
  have hsum_w : ∑ p, w p ^ 2 ≤
      (2 * (M : ℝ)) * ((|C₁| + 1) * Real.exp (μ_hat * T_s) * B_raw) ^ 2 := by
    calc ∑ p : Fin M × Fin 2, w p ^ 2
        ≤ ∑ _ : Fin M × Fin 2, ((|C₁| + 1) * Real.exp (μ_hat * T_s) * B_raw) ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hw_bd p) 2
      _ = (2 * (M : ℝ)) * ((|C₁| + 1) * Real.exp (μ_hat * T_s) * B_raw) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm (M : ℝ) 2]
  have hβ_norm_sq : β_norm (k, 0) ^ 2 + β_norm (k, 1) ^ 2 ≤
      (factor * B_raw * Real.exp (μ_hat * T_s)) ^ 2 := by
    have hmode_le :
        β_norm (k, 0) ^ 2 + β_norm (k, 1) ^ 2 ≤ ∑ p : Fin M × Fin 2, β_norm p ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two]
      exact Finset.single_le_sum (f := fun i : Fin M ↦ β_norm (i, 0) ^ 2 + β_norm (i, 1) ^ 2)
        (fun i _ ↦ by positivity) (Finset.mem_univ k)
    have hinv_bd := sum_sq_inv_mulVec_le_of_lower_bound hdet_G hc_pos hlb w
    rw [← hβ_norm_eq] at hinv_bd
    calc β_norm (k, 0) ^ 2 + β_norm (k, 1) ^ 2
        ≤ c⁻¹ ^ 2 * ((2 * (M : ℝ)) * ((|C₁| + 1) * Real.exp (μ_hat * T_s) * B_raw) ^ 2) :=
          hmode_le.trans (hinv_bd.trans (mul_le_mul_of_nonneg_left hsum_w (sq_nonneg _)))
      _ = (factor * B_raw * Real.exp (μ_hat * T_s)) ^ 2 := by
          dsimp [factor]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
  intro ts' β_h
  have hβ0 := multipleOlsEstimate_lsqDesignMat_eq_exp_neg_mul μ ω T_s ts hdet_X
    (highModeVec C₁ μ_hat ω_hat φ ts) (k, 0)
  have hβ1 := multipleOlsEstimate_lsqDesignMat_eq_exp_neg_mul μ ω T_s ts hdet_X
    (highModeVec C₁ μ_hat ω_hat φ ts) (k, 1)
  change Real.sqrt (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
      (highModeVec C₁ μ_hat ω_hat φ ts) (k, 0) ^ 2 +
    ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
      (highModeVec C₁ μ_hat ω_hat φ ts) (k, 1) ^ 2) ≤ _
  rw [hβ0, hβ1]
  change Real.sqrt ((Real.exp (-μ k * T_s) * β_norm (k, 0)) ^ 2 +
      (Real.exp (-μ k * T_s) * β_norm (k, 1)) ^ 2) ≤ _
  rw [show (Real.exp (-μ k * T_s) * β_norm (k, 0)) ^ 2 +
      (Real.exp (-μ k * T_s) * β_norm (k, 1)) ^ 2 =
      Real.exp (-μ k * T_s) ^ 2 * (β_norm (k, 0) ^ 2 + β_norm (k, 1) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hsqrt_le : Real.sqrt (β_norm (k, 0) ^ 2 + β_norm (k, 1) ^ 2) ≤
      factor * B_raw * Real.exp (μ_hat * T_s) :=
    (Real.sqrt_le_sqrt hβ_norm_sq).trans_eq (Real.sqrt_sq (by positivity))
  calc Real.exp (-μ k * T_s) * Real.sqrt (β_norm (k, 0) ^ 2 + β_norm (k, 1) ^ 2)
      ≤ Real.exp (-μ k * T_s) * (factor * B_raw * Real.exp (μ_hat * T_s)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos _).le
    _ = (factor * (2 * L⁻¹) / |μ ⟨0, hM⟩ + μ_hat| +
          factor * (4 * L + 2) * (|μ_hat| + |ω_hat| + 1) / (N : ℝ)) *
          Real.exp ((μ_hat - μ k) * T_s) := by
        dsimp [B_raw]
        rw [show (μ_hat - μ k) * T_s = -μ k * T_s + μ_hat * T_s by ring, Real.exp_add]
        ring

end OscillatoryIntegralAndHighModeBound

end Papers.arxiv_2508_20339
