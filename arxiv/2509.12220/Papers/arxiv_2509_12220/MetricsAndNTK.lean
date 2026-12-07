module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu
   Ren, Alec Dektor, Michael W. Mahoney, Harish S. Bhat, Chao Yang, "RELift: Learned
   Coarse-to-Fine Propagators for Time-Dependent PDEs with Applications to Electron Dynamics",
   arXiv:2509.12220, https://arxiv.org/abs/2509.12220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Evaluation Metrics and Layer-Restricted Neural Tangent Kernel Diagnostics

Formalizes relative $L_2$ error, single-scale SSIM ($\mathrm{SSIM} \in [-1, 1]$ and
$\mathrm{SSIM} = 1 \iff u = v$), spectral MSE, spatial Pearson correlation via
`ProbabilityTheory.pearsonCorr`, and layer-restricted Neural Tangent Kernel ($K = J J^\top$)
symmetry, positive semidefiniteness, positive definiteness characterization, rank-collapse theorem
`not_layerNTK_posDef_of_lt`, eigenvalue trace identity `sum_eigenvalues_layerNTK`, diagonal
orthogonality, and nullspace equivalence for `arXiv:2509.12220` (`2026-03-13` revision) under
standard Lean axioms.

## Source correspondence

- `arXiv:2509.12220` (`2026-03-13` revision): Section IV.B (`main.tex:641--655`), Appendix D
  (`main.tex:3112--3155`, Eq. (28)), and Appendix H.2 (`main.tex:3555--3617`, Fig. 19).
-/

public section

namespace Papers.arxiv_2509_12220

open scoped BigOperators Matrix ProbabilityTheory

/-! ## Evaluation Metrics: Relative $L_2$, SSIM, Spectral MSE, and Grid Pearson Correlation -/

/-- Relative $L_2$ error $\|\tilde{u} - u\|_2 / \|u\|_2$ on an $N$-point spatial grid. -/
@[expose] noncomputable def relativeL2Error {N : ℕ} (u_tilde u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖u_tilde - u‖ / ‖u‖

/-- Definitional unfolding of `relativeL2Error`. -/
theorem relativeL2Error_def {N : ℕ} (u_tilde u : EuclideanSpace ℝ (Fin N)) :
    relativeL2Error u_tilde u = ‖u_tilde - u‖ / ‖u‖ := by rfl

/-- Nonnegativity of the relative $L_2$ error. -/
theorem relativeL2Error_nonneg {N : ℕ} (u_tilde u : EuclideanSpace ℝ (Fin N)) :
    0 ≤ relativeL2Error u_tilde u := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For $u \ne 0$, the relative $L_2$ error vanishes if and only if $\tilde{u} = u$. -/
theorem relativeL2Error_eq_zero_iff {N : ℕ} {u_tilde u : EuclideanSpace ℝ (Fin N)} (hu : u ≠ 0) :
    relativeL2Error u_tilde u = 0 ↔ u_tilde = u := by
  rw [relativeL2Error, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hu, Or.inl⟩

/-- Positive global scale invariance of the relative $L_2$ error for nonzero reference fields. -/
theorem relativeL2Error_smul_pos {N : ℕ} (u_tilde : EuclideanSpace ℝ (Fin N))
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ≠ 0) {c : ℝ} (hc : 0 < c) :
    relativeL2Error (c • u_tilde) (c • u) = relativeL2Error u_tilde u := by
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [relativeL2Error, relativeL2Error, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
    div_eq_div_iff (mul_ne_zero hc.ne' hu_ne) hu_ne]
  ring

/-- Sample mean $\mu_u = N^{-1} \sum_i u_i$ of a flattened $N$-pixel spatial field. -/
@[expose] noncomputable def gridMean {N : ℕ} (u : Fin N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ i, u i

/-- Sample variance $\sigma_u^2 = N^{-1} \sum_i (u_i - \mu_u)^2$ of a flattened $N$-pixel field. -/
@[expose] noncomputable def gridVar {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, (u i - gridMean u) ^ 2

/-- Sample covariance $\sigma_{uv} = N^{-1} \sum_i (u_i - \mu_u)(v_i - \mu_v)$ on `Fin N`. -/
@[expose] noncomputable def gridCov {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, (u i - gridMean u) * (v i - gridMean v)

/-- Single-scale Structural Similarity Index Measure (SSIM) between two $N$-pixel spatial fields. -/
@[expose] noncomputable def ssim {N : ℕ} (C₁ C₂ : ℝ) (u v : Fin N → ℝ) : ℝ :=
  ((2 * gridMean u * gridMean v + C₁) * (2 * gridCov u v + C₂)) /
    ((gridMean u ^ 2 + gridMean v ^ 2 + C₁) * (gridVar u + gridVar v + C₂))

/-- Definitional unfolding of `ssim`. -/
theorem ssim_def {N : ℕ} (C₁ C₂ : ℝ) (u v : Fin N → ℝ) :
    ssim C₁ C₂ u v =
      ((2 * gridMean u * gridMean v + C₁) * (2 * gridCov u v + C₂)) /
        ((gridMean u ^ 2 + gridMean v ^ 2 + C₁) * (gridVar u + gridVar v + C₂)) := by rfl

/-- Symmetry of single-scale SSIM in its two field arguments. -/
theorem ssim_symm {N : ℕ} (C₁ C₂ : ℝ) (u v : Fin N → ℝ) : ssim C₁ C₂ u v = ssim C₁ C₂ v u := by
  have hcov : gridCov u v = gridCov v u := by
    simp only [gridCov]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [ssim, hcov]; ring

private theorem gridVar_nonneg {N : ℕ} (u : Fin N → ℝ) : 0 ≤ gridVar u :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem gridVar_add_sub_two_gridCov {N : ℕ} (u v : Fin N → ℝ) :
    gridVar u + gridVar v - 2 * gridCov u v =
      (N : ℝ)⁻¹ * ∑ i, ((u i - gridMean u) - (v i - gridMean v)) ^ 2 := by
  simp only [gridVar, gridCov]
  have h2 : 2 * ((N : ℝ)⁻¹ * ∑ i, (u i - gridMean u) * (v i - gridMean v)) =
      (N : ℝ)⁻¹ * ∑ i, 2 * ((u i - gridMean u) * (v i - gridMean v)) := by
    rw [← mul_assoc, mul_comm 2 (N : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
  rw [← mul_add, h2, ← mul_sub]; congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem gridVar_add_add_two_gridCov {N : ℕ} (u v : Fin N → ℝ) :
    gridVar u + gridVar v + 2 * gridCov u v =
      (N : ℝ)⁻¹ * ∑ i, ((u i - gridMean u) + (v i - gridMean v)) ^ 2 := by
  simp only [gridVar, gridCov]
  have h2 : 2 * ((N : ℝ)⁻¹ * ∑ i, (u i - gridMean u) * (v i - gridMean v)) =
      (N : ℝ)⁻¹ * ∑ i, 2 * ((u i - gridMean u) * (v i - gridMean v)) := by
    rw [← mul_assoc, mul_comm 2 (N : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
  rw [← mul_add, h2, ← mul_add]; congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Single-scale SSIM takes values in $[-1, 1]$ for all $C_1, C_2 > 0$. -/
theorem ssim_mem_Icc {N : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (u v : Fin N → ℝ) :
    ssim C₁ C₂ u v ∈ Set.Icc (-1) 1 := by
  rw [Set.mem_Icc, ← abs_le, ssim]
  have hA : 0 < gridMean u ^ 2 + gridMean v ^ 2 + C₁ := by
    nlinarith [sq_nonneg (gridMean u), sq_nonneg (gridMean v)]
  have hB : 0 < gridVar u + gridVar v + C₂ := by linarith [gridVar_nonneg u, gridVar_nonneg v]
  have hX : |2 * gridMean u * gridMean v + C₁| ≤ gridMean u ^ 2 + gridMean v ^ 2 + C₁ :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (gridMean u + gridMean v)],
      by nlinarith [sq_nonneg (gridMean u - gridMean v)]⟩
  have hdiff : 0 ≤ gridVar u + gridVar v - 2 * gridCov u v := by
    rw [gridVar_add_sub_two_gridCov]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum : 0 ≤ gridVar u + gridVar v + 2 * gridCov u v := by
    rw [gridVar_add_add_two_gridCov]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hY : |2 * gridCov u v + C₂| ≤ gridVar u + gridVar v + C₂ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_mul, abs_of_pos (mul_pos hA hB), div_le_one (mul_pos hA hB)]
  exact mul_le_mul hX hY (abs_nonneg _) hA.le

/-- On a nonempty grid with $C_1, C_2 > 0$, single-scale SSIM equals $1$ iff $u = v$. -/
theorem ssim_eq_one_iff {N : ℕ} (hN : 0 < N) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (u v : Fin N → ℝ) : ssim C₁ C₂ u v = 1 ↔ u = v := by
  set A := gridMean u ^ 2 + gridMean v ^ 2 + C₁
  set B := gridVar u + gridVar v + C₂
  have hA : 0 < A := by nlinarith [sq_nonneg (gridMean u), sq_nonneg (gridMean v)]
  have hB : 0 < B := by linarith [gridVar_nonneg u, gridVar_nonneg v]
  refine ⟨fun h1 ↦ ?_, fun h ↦ ?_⟩
  · rw [ssim, div_eq_one_iff_eq (mul_pos hA hB).ne'] at h1
    set X := 2 * gridMean u * gridMean v + C₁
    set Y := 2 * gridCov u v + C₂
    have hX_gt : -A < X := by nlinarith [sq_nonneg (gridMean u + gridMean v)]
    have habsX : |X| ≤ A :=
      abs_le.mpr ⟨hX_gt.le, by nlinarith [sq_nonneg (gridMean u - gridMean v)]⟩
    have hdiff : 0 ≤ gridVar u + gridVar v - 2 * gridCov u v := by
      rw [gridVar_add_sub_two_gridCov]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum : 0 ≤ gridVar u + gridVar v + 2 * gridCov u v := by
      rw [gridVar_add_add_two_gridCov]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have habsY : |Y| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs_prod : |X| * |Y| = A * B :=
      le_antisymm (mul_le_mul habsX habsY (abs_nonneg _) hA.le)
        (by rw [← abs_mul, ← h1]; exact le_abs_self _)
    have habsX_eq : |X| = A := by
      by_contra hne
      have hlt : |X| < A := lt_of_le_of_ne habsX hne
      nlinarith [abs_nonneg X, abs_nonneg Y]
    have habsY_eq : |Y| = B := by nlinarith
    have hX_eq : X = A := (eq_or_eq_neg_of_abs_eq habsX_eq).resolve_right (by linarith)
    have hY_eq : Y = B := (eq_or_eq_neg_of_abs_eq habsY_eq).resolve_right (by linarith)
    have hmean_eq : gridMean u = gridMean v :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by dsimp [X, A] at hX_eq; nlinarith))
    have hvar_zero : (N : ℝ)⁻¹ * ∑ i, ((u i - gridMean u) - (v i - gridMean v)) ^ 2 = 0 := by
      rw [← gridVar_add_sub_two_gridCov]; dsimp [Y, B] at hY_eq; linarith
    have hsum_zero : ∑ i, ((u i - gridMean u) - (v i - gridMean v)) ^ 2 = 0 :=
      (mul_eq_zero.mp hvar_zero).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne'))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero
    ext i
    have hi := sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    linarith [hmean_eq]
  · subst h
    have hcov_self : gridCov u u = gridVar u := by simp only [gridCov, gridVar, sq]
    rw [ssim, div_eq_one_iff_eq (mul_pos hA hB).ne', hcov_self]; dsimp [A, B]; ring

/-- Spectral mean-squared error $N_f^{-2} \sum_{k,\ell} (\|\widehat{\tilde{u}}_{k,\ell}\| -
\|\widehat{u}_{k,\ell}\|)^2$ across two-dimensional Fourier amplitudes. -/
@[expose] noncomputable def spectralMSE {N_f : ℕ} (u_hat_tilde u_hat : Fin N_f → Fin N_f → ℂ) : ℝ :=
  ((N_f : ℝ) ^ 2)⁻¹ * ∑ k, ∑ l, (‖u_hat_tilde k l‖ - ‖u_hat k l‖) ^ 2

/-- Definitional unfolding of `spectralMSE`. -/
theorem spectralMSE_def {N_f : ℕ} (u_hat_tilde u_hat : Fin N_f → Fin N_f → ℂ) :
    spectralMSE u_hat_tilde u_hat =
      ((N_f : ℝ) ^ 2)⁻¹ * ∑ k, ∑ l, (‖u_hat_tilde k l‖ - ‖u_hat k l‖) ^ 2 := by rfl

/-- Nonnegativity of spectral MSE. -/
theorem spectralMSE_nonneg {N_f : ℕ} (u_hat_tilde u_hat : Fin N_f → Fin N_f → ℂ) :
    0 ≤ spectralMSE u_hat_tilde u_hat :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Symmetry of spectral MSE. -/
theorem spectralMSE_symm {N_f : ℕ} (u_hat_tilde u_hat : Fin N_f → Fin N_f → ℂ) :
    spectralMSE u_hat_tilde u_hat = spectralMSE u_hat u_hat_tilde := by
  simp only [spectralMSE]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On a nonempty Fourier grid, spectral MSE vanishes iff all modal magnitudes match. -/
theorem spectralMSE_eq_zero_iff {N_f : ℕ} (hN : 0 < N_f)
    (u_hat_tilde u_hat : Fin N_f → Fin N_f → ℂ) :
    spectralMSE u_hat_tilde u_hat = 0 ↔ ∀ k l, ‖u_hat_tilde k l‖ = ‖u_hat k l‖ := by
  have hinv_ne : ((N_f : ℝ) ^ 2)⁻¹ ≠ 0 := by
    have : (N_f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; positivity
  rw [spectralMSE, mul_eq_zero]; simp only [hinv_ne, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h k l ↦ ?_, fun h k _ ↦ Finset.sum_eq_zero fun l _ ↦ by simp [h k l]⟩
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (h k (Finset.mem_univ k))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hk l (Finset.mem_univ l)))

/-- Uniform probability measure on an $N$-point spatial grid `Fin N`. -/
@[expose] noncomputable def gridUniformMeasure (N : ℕ) : MeasureTheory.Measure (Fin N) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))

local instance instNonemptyFinOfFactPos (N : ℕ) [Fact (0 < N)] : Nonempty (Fin N) :=
  ⟨⟨0, Fact.out⟩⟩

local instance instIsProbabilityMeasureGridUniform (N : ℕ) [Fact (0 < N)] :
    MeasureTheory.IsProbabilityMeasure (gridUniformMeasure N) := by
  rw [gridUniformMeasure]; infer_instance

/-- Spatial Pearson linear correlation coefficient on `Fin N` via canonical
`ProbabilityTheory.pearsonCorr` under `gridUniformMeasure N`. -/
@[expose] noncomputable def gridPearsonCorr {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  ProbabilityTheory.pearsonCorr u v (gridUniformMeasure N)

/-- Definitional unfolding of `gridPearsonCorr`. -/
theorem gridPearsonCorr_def {N : ℕ} (u v : Fin N → ℝ) :
    gridPearsonCorr u v = ProbabilityTheory.pearsonCorr u v (gridUniformMeasure N) := by rfl

/-- Expectation under `gridUniformMeasure N` equals the pixel sample mean `gridMean`. -/
theorem integral_gridUniformMeasure {N : ℕ} [Fact (0 < N)] (u : Fin N → ℝ) :
    ∫ i, u i ∂gridUniformMeasure N = gridMean u := by
  have hint : MeasureTheory.Integrable u (gridUniformMeasure N) :=
    (MeasureTheory.MemLp.of_discrete (p := 1)).integrable le_rfl
  rw [MeasureTheory.integral_fintype hint, gridMean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmeas : (gridUniformMeasure N).real {i} = (N : ℝ)⁻¹ := by
    rw [MeasureTheory.measureReal_def, gridUniformMeasure, ProbabilityTheory.uniformOn_univ,
      MeasureTheory.Measure.count_singleton, Fintype.card_fin, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  rw [hmeas, smul_eq_mul]

/-- Variance under `gridUniformMeasure N` equals `gridVar`. -/
theorem variance_gridUniformMeasure {N : ℕ} [Fact (0 < N)] (u : Fin N → ℝ) :
    ProbabilityTheory.variance u (gridUniformMeasure N) = gridVar u := by
  rw [ProbabilityTheory.variance_eq_integral (Measurable.of_discrete.aemeasurable),
    integral_gridUniformMeasure, integral_gridUniformMeasure, gridVar, gridMean]

private theorem covariance_gridUniformMeasure {N : ℕ} [Fact (0 < N)] (u v : Fin N → ℝ) :
    ProbabilityTheory.covariance u v (gridUniformMeasure N) = gridCov u v := by
  have hu : MeasureTheory.MemLp u 2 (gridUniformMeasure N) := MeasureTheory.MemLp.of_discrete
  have hv : MeasureTheory.MemLp v 2 (gridUniformMeasure N) := MeasureTheory.MemLp.of_discrete
  rw [ProbabilityTheory.covariance_eq_sub hu hv]
  change (∫ i, u i * v i ∂gridUniformMeasure N) -
      (∫ i, u i ∂gridUniformMeasure N) * (∫ i, v i ∂gridUniformMeasure N) = gridCov u v
  rw [integral_gridUniformMeasure, integral_gridUniformMeasure, integral_gridUniformMeasure]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : 0 < N).ne'
  have hsum_u : ∑ i : Fin N, u i = (N : ℝ) * gridMean u := by
    simp [gridMean, ← mul_assoc, mul_inv_cancel₀ hN]
  have hsum_v : ∑ i : Fin N, v i = (N : ℝ) * gridMean v := by
    simp [gridMean, ← mul_assoc, mul_inv_cancel₀ hN]
  have hexpand : ∑ i : Fin N, (u i - gridMean u) * (v i - gridMean v) =
      (∑ i : Fin N, u i * v i) - (N : ℝ) * gridMean u * gridMean v := by
    have h1 : ∀ i : Fin N, (u i - gridMean u) * (v i - gridMean v) =
        u i * v i - gridMean v * u i - gridMean u * v i + gridMean u * gridMean v := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_u, hsum_v]; ring
  rw [gridCov, hexpand, mul_sub, gridMean]; congr 1; field_simp [hN]

/-- Equivalence between `gridPearsonCorr` and the centered sample sum formula. -/
theorem gridPearsonCorr_eq_centered_sum {N : ℕ} [Fact (0 < N)] (u v : Fin N → ℝ) :
    gridPearsonCorr u v =
      (∑ i, (u i - gridMean u) * (v i - gridMean v)) /
        (Real.sqrt (∑ i, (u i - gridMean u) ^ 2) * Real.sqrt (∑ i, (v i - gridMean v) ^ 2)) := by
  rw [gridPearsonCorr, ProbabilityTheory.pearsonCorr_def, covariance_gridUniformMeasure,
    variance_gridUniformMeasure, variance_gridUniformMeasure, gridCov, gridVar, gridVar]
  have hN_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fact.out)
  rw [Real.sqrt_mul hN_pos.le, Real.sqrt_mul hN_pos.le]
  have hden :
      Real.sqrt (N : ℝ)⁻¹ * Real.sqrt (∑ i, (u i - gridMean u) ^ 2) *
          (Real.sqrt (N : ℝ)⁻¹ * Real.sqrt (∑ i, (v i - gridMean v) ^ 2)) =
        (N : ℝ)⁻¹ *
          (Real.sqrt (∑ i, (u i - gridMean u) ^ 2) * Real.sqrt (∑ i, (v i - gridMean v) ^ 2)) := by
    calc
      Real.sqrt (N : ℝ)⁻¹ * Real.sqrt (∑ i, (u i - gridMean u) ^ 2) *
            (Real.sqrt (N : ℝ)⁻¹ * Real.sqrt (∑ i, (v i - gridMean v) ^ 2)) =
          (Real.sqrt (N : ℝ)⁻¹ * Real.sqrt (N : ℝ)⁻¹) *
            (Real.sqrt (∑ i, (u i - gridMean u) ^ 2) *
              Real.sqrt (∑ i, (v i - gridMean v) ^ 2)) := by ring
      _ = (N : ℝ)⁻¹ *
            (Real.sqrt (∑ i, (u i - gridMean u) ^ 2) *
              Real.sqrt (∑ i, (v i - gridMean v) ^ 2)) := by rw [Real.mul_self_sqrt hN_pos.le]
  rw [hden, mul_div_mul_left _ _ hN_pos.ne']

/-- Symmetry of spatial Pearson correlation. -/
theorem gridPearsonCorr_symm {N : ℕ} (u v : Fin N → ℝ) :
    gridPearsonCorr u v = gridPearsonCorr v u :=
  ProbabilityTheory.pearsonCorr_comm u v (gridUniformMeasure N)

/-- Spatial Pearson correlation lies in $[-1, 1]$. -/
theorem gridPearsonCorr_mem_Icc {N : ℕ} [Fact (0 < N)] (u v : Fin N → ℝ) :
    gridPearsonCorr u v ∈ Set.Icc (-1) 1 :=
  ProbabilityTheory.pearsonCorr_mem_Icc MeasureTheory.MemLp.of_discrete
    MeasureTheory.MemLp.of_discrete

/-- Positive affine invariance of spatial Pearson correlation. -/
theorem gridPearsonCorr_affine_pos {N : ℕ} [Fact (0 < N)] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c d : ℝ) (u v : Fin N → ℝ) :
    gridPearsonCorr (fun i ↦ a * u i + c) (fun i ↦ b * v i + d) = gridPearsonCorr u v :=
  ProbabilityTheory.pearsonCorr_affine_pos MeasureTheory.MemLp.of_discrete
    MeasureTheory.MemLp.of_discrete ha hb c d

/-- Two non-constant spatial fields differing by a positive global multiplicative factor achieve
perfect linear correlation $r = 1$. -/
theorem gridPearsonCorr_smul_self_eq_one {N : ℕ} [Fact (0 < N)] {a : ℝ} (ha : 0 < a)
    {u : Fin N → ℝ} (hu : 0 < gridVar u) :
    gridPearsonCorr u (a • u) = 1 := by
  have haff := gridPearsonCorr_affine_pos zero_lt_one ha 0 0 u u
  simp only [one_mul, add_zero] at haff
  refine haff.trans (ProbabilityTheory.pearsonCorr_self MeasureTheory.MemLp.of_discrete ?_)
  rwa [variance_gridUniformMeasure]

/-! ## Layer-Restricted Neural Tangent Kernel (NTK) -/

/-- Layer-restricted Neural Tangent Kernel $K = J J^\top \in \mathbb{R}^{N \times N}$ formed from
the row-stacked snapshot parameter-gradient Jacobian $J \in \mathbb{R}^{N \times P}$. -/
@[expose] def layerNTK {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  J * J.transpose

/-- Definitional unfolding of `layerNTK`. -/
theorem layerNTK_def {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) :
    layerNTK J = J * J.transpose := by rfl

/-- Entrywise Euclidean inner-product formula $K_{ij} = \sum_p J_{ip} J_{jp}$. -/
@[simp]
theorem layerNTK_apply {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) (i j : Fin N) :
    layerNTK J i j = ∑ p : Fin P, J i p * J j p := by
  simp [layerNTK, Matrix.mul_apply]

/-- Symmetry of the layer-restricted NTK matrix. -/
theorem layerNTK_isSymm {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) : (layerNTK J).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, layerNTK_apply, mul_comm]

/-- Quadratic-form representation $x^\top K x = \|J^\top x\|_2^2$ measuring snapshot-combination
parameter update energy. -/
theorem layerNTK_quadraticForm {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) (x : Fin N → ℝ) :
    x ⬝ᵥ (layerNTK J *ᵥ x) = ∑ p : Fin P, (∑ i : Fin N, x i * J i p) ^ 2 := by
  calc
    x ⬝ᵥ (layerNTK J *ᵥ x)
        = ∑ i : Fin N, x i * ∑ j : Fin N, (∑ p : Fin P, J i p * J j p) * x j := by
      simp only [dotProduct, Matrix.mulVec, layerNTK_apply]
    _ = ∑ i : Fin N, ∑ p : Fin P, ∑ j : Fin N, (x i * J i p) * (x j * J j p) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      have h1 : ∀ j : Fin N, x i * ((∑ p : Fin P, J i p * J j p) * x j) =
          ∑ p : Fin P, (x i * J i p) * (x j * J j p) := fun j ↦ by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      simp_rw [h1]
      exact Finset.sum_comm
    _ = ∑ p : Fin P, ∑ i : Fin N, ∑ j : Fin N, (x i * J i p) * (x j * J j p) := Finset.sum_comm
    _ = ∑ p : Fin P, (∑ i : Fin N, x i * J i p) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Positive semidefiniteness of the layer-restricted NTK matrix. -/
theorem layerNTK_posSemidef {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) :
    (layerNTK J).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact layerNTK_isSymm J
  · rw [star_trivial, layerNTK_quadraticForm]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The layer-restricted NTK is strictly positive definite (all $N$ eigenvalues strictly positive)
if and only if the $N$ snapshot parameter gradients $g_i = J_i \in \mathbb{R}^P$ are linearly
independent. -/
theorem layerNTK_posDef_iff_linearIndependent {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) :
    (layerNTK J).PosDef ↔ LinearIndependent ℝ (fun i : Fin N ↦ J i) := by
  change (layerNTK J).PosDef ↔ LinearIndependent ℝ J.row
  rw [← Matrix.vecMul_injective_iff]
  refine ⟨fun hpd x y hxy ↦ ?_, fun hinj ↦ ?_⟩
  · apply hpd.mulVec_injective
    dsimp only at hxy
    rw [layerNTK, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
      Matrix.mulVec_transpose, hxy]
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (layerNTK_posSemidef J).isHermitian fun x hx ↦ ?_
    rw [star_trivial, layerNTK_quadraticForm]
    by_contra hle
    have hzero : ∑ p : Fin P, (∑ i : Fin N, x i * J i p) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero
    have hvec : J.vecMul x = J.vecMul 0 := by
      ext p
      simpa [Matrix.vecMul, dotProduct] using sq_eq_zero_iff.mp (hall p (Finset.mem_univ p))
    exact hx (hinj hvec)

/-- Diagonal characterization of `layerNTK`: the kernel matrix $K = J J^\top$ is diagonal if and
only if distinct snapshot parameter gradients are pairwise orthogonal. -/
theorem layerNTK_isDiag_iff_pairwise_ortho {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) :
    (layerNTK J).IsDiag ↔ Pairwise fun i j ↦ J i ⬝ᵥ J j = 0 := by
  simp only [Matrix.IsDiag, Pairwise, layerNTK_apply, dotProduct]

/-- Nullspace characterization $\ker(J J^\top) = \ker(J^\top)$: a combination $x \in \mathbb{R}^N$
lies in the zero-eigenvalue subspace of `layerNTK J` iff $\sum_i x_i g_i = 0$. -/
theorem mulVec_layerNTK_eq_zero_iff {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) (x : Fin N → ℝ) :
    layerNTK J *ᵥ x = 0 ↔ J.vecMul x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hq := layerNTK_quadraticForm J x
    rw [hx, dotProduct_zero, eq_comm,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hq
    ext p
    simpa [Matrix.vecMul, dotProduct] using sq_eq_zero_iff.mp (hq p (Finset.mem_univ p))
  · rw [layerNTK, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, hx, Matrix.mulVec_zero]


/-- Two-dimensional spatial spectral mean-squared error computed from `Matrix.unitaryDFT2D`
amplitudes of real $N_f \times N_f$ fields. -/
@[expose] noncomputable def spatialSpectralMSE {N_f : ℕ}
    (u_tilde u : Fin N_f → Fin N_f → ℝ) : ℝ :=
  spectralMSE
    (fun k l ↦ (Matrix.unitaryDFT2D N_f N_f *ᵥ (fun p ↦ (u_tilde p.1 p.2 : ℂ))) (k, l))
    (fun k l ↦ (Matrix.unitaryDFT2D N_f N_f *ᵥ (fun p ↦ (u p.1 p.2 : ℂ))) (k, l))

/-- Definitional unfolding of `spatialSpectralMSE`. -/
theorem spatialSpectralMSE_def {N_f : ℕ} (u_tilde u : Fin N_f → Fin N_f → ℝ) :
    spatialSpectralMSE u_tilde u =
      spectralMSE
        (fun k l ↦ (Matrix.unitaryDFT2D N_f N_f *ᵥ (fun p ↦ (u_tilde p.1 p.2 : ℂ))) (k, l))
        (fun k l ↦ (Matrix.unitaryDFT2D N_f N_f *ᵥ (fun p ↦ (u p.1 p.2 : ℂ))) (k, l)) := by rfl

/-- Nonnegativity of `spatialSpectralMSE`. -/
theorem spatialSpectralMSE_nonneg {N_f : ℕ} (u_tilde u : Fin N_f → Fin N_f → ℝ) :
    0 ≤ spatialSpectralMSE u_tilde u :=
  spectralMSE_nonneg _ _

/-- Parseval upper bound: `spatialSpectralMSE` is bounded above by the pixelwise MSE
$N_f^{-2} \sum_{i,j} (\tilde{u}_{i,j} - u_{i,j})^2$ by unitarity of `Matrix.unitaryDFT2D` and
the reverse triangle inequality. -/
theorem spatialSpectralMSE_le_gridMSE {N_f : ℕ} [NeZero N_f] (u_tilde u : Fin N_f → Fin N_f → ℝ) :
    spatialSpectralMSE u_tilde u ≤
      ((N_f : ℝ) ^ 2)⁻¹ * ∑ i : Fin N_f, ∑ j : Fin N_f, (u_tilde i j - u i j) ^ 2 := by
  rw [spatialSpectralMSE_def, spectralMSE_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
  let F_tilde := Matrix.unitaryDFT2D N_f N_f *ᵥ (fun p : Fin N_f × Fin N_f ↦ (u_tilde p.1 p.2 : ℂ))
  let F_ref := Matrix.unitaryDFT2D N_f N_f *ᵥ (fun p : Fin N_f × Fin N_f ↦ (u p.1 p.2 : ℂ))
  let F_diff := Matrix.unitaryDFT2D N_f N_f *ᵥ
    (fun p : Fin N_f × Fin N_f ↦ ((u_tilde p.1 p.2 - u p.1 p.2 : ℝ) : ℂ))
  have hdiff : ∀ p : Fin N_f × Fin N_f, F_diff p = F_tilde p - F_ref p := fun p ↦ by
    dsimp only [F_diff, F_tilde, F_ref]
    have hv : (fun p : Fin N_f × Fin N_f ↦ ((u_tilde p.1 p.2 - u p.1 p.2 : ℝ) : ℂ)) =
        (fun p ↦ (u_tilde p.1 p.2 : ℂ)) - (fun p ↦ (u p.1 p.2 : ℂ)) := by
      ext q; push_cast; rfl
    rw [hv, Matrix.mulVec_sub, Pi.sub_apply]
  have htri : (∑ k : Fin N_f, ∑ l : Fin N_f, (‖F_tilde (k, l)‖ - ‖F_ref (k, l)‖) ^ 2) ≤
      ∑ k : Fin N_f, ∑ l : Fin N_f, ‖F_diff (k, l)‖ ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    rw [hdiff (k, l)]
    exact sq_le_sq.mpr (by simpa only [abs_norm] using abs_norm_sub_norm_le _ _)
  have hparseval :=
    Matrix.sum_norm_sq_unitaryDFT2D_mulVec_real (nr := N_f) (nc := N_f)
      (fun p ↦ u_tilde p.1 p.2 - u p.1 p.2)
  simp_rw [Fintype.sum_prod_type] at hparseval
  exact htri.trans hparseval.le

/-- Trace-Frobenius identity for the layer-restricted NTK: $\mathrm{tr}(K) =
\sum_{i,p} J_{ip}^2 = \sum_i \|g_i\|_2^2$. -/
theorem trace_layerNTK {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) :
    Matrix.trace (layerNTK J) = ∑ i : Fin N, ∑ p : Fin P, J i p ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, layerNTK_apply, sq]

/-- Every eigenvalue of the layer-restricted NTK $K = J J^\top$ is nonnegative. -/
theorem layerNTK_eigenvalues_nonneg {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) (i : Fin N) :
    0 ≤ (layerNTK_posSemidef J).isHermitian.eigenvalues i :=
  (layerNTK_posSemidef J).eigenvalues_nonneg i

/-- Low-rank collapse when the snapshot count exceeds the parameter count ($P < N$): the
layer-restricted NTK $K = J J^\top \in \mathbb{R}^{N \times N}$ cannot be strictly positive
definite. -/
theorem not_layerNTK_posDef_of_lt {N P : ℕ} (h : P < N)
    (J : Matrix (Fin N) (Fin P) ℝ) : ¬ (layerNTK J).PosDef := by
  intro hpd
  have hli : LinearIndependent ℝ (fun i : Fin N ↦ J i) :=
    (layerNTK_posDef_iff_linearIndependent J).mp hpd
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
  omega

/-- The sum of all eigenvalues of the layer-restricted NTK equals the total squared gradient norm
$\sum_{i,p} J_{ip}^2$. -/
theorem sum_eigenvalues_layerNTK {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) :
    ∑ i : Fin N, (layerNTK_posSemidef J).isHermitian.eigenvalues i =
      ∑ i : Fin N, ∑ p : Fin P, J i p ^ 2 := by
  simpa using (layerNTK_posSemidef J).isHermitian.trace_eq_sum_eigenvalues.symm.trans
    (trace_layerNTK J)

end Papers.arxiv_2509_12220
