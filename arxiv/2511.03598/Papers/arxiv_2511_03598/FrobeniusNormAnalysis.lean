module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussam Al Daas, Grey Ballard, Laura
   Grigori, Mariana Martinez Aguilar, Arvind K. Saibaba, Bhisham Dev Verma, "Adaptive Randomized
   Tensor Train Rounding Using Khatri–Rao Products", arXiv:2511.03598,
   https://arxiv.org/abs/2511.03598, DOI: https://doi.org/10.1137/25m181708x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03598.ClassicalRounding
public import PaperLib.LinearAlgebra.Matrix.KhatriRaoCalculus
public import PaperLib.Probability.Concentration.GaussianMultilinearForm
public import PaperLib.Probability.Concentration.SubWeibullSum
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Frobenius Norm Estimation via Khatri–Rao Product Sketches

Probabilistic analysis of Frobenius norm and residual error estimation using Khatri–Rao products of
independent standard Gaussian factor matrices from Sections 3.3–3.4 of Al Daas, Ballard, Grigori,
Martinez Aguilar, Saibaba, and Verma (`arXiv:2511.03598`), proved under standard Lean axioms.

## Main declarations

- `KRPSampleSpace`, `krpGaussianMeasure`, `krpFactorMat`, `krpFlatMeasurableEquiv`,
  `measurePreserving_krpFlatMeasurableEquiv`, `krpSketchMatrix`, `krpSketchMatrixReindex`:
  product Gaussian Khatri–Rao sketch model and flat entrywise i.i.d. `𝒩(0, 1)` equivalence.
- `krp_frobenius_sq_unbiased`, `krp_col_inner_lp_le`, `krpColDev`, `iIndepFun_krpColDev`,
  `integral_krpColDev_eq_zero`, `krpColDev_lp_le`, `krpOrliczConst`, `memOrliczPsi_krpColDev`,
  `psiOrliczNorm_krpColDev_le`: unbiasedness, multilinear `L^p` decoupling, and `ψ_{1/d}` Orlicz
  norm bounds for normalized column deviations.
- `krpNormConstRawPrime`, `krpNormConstPrime`, `krpNormConstDoublePrime`,
  `krp_frobenius_tail_gt_le`, `thm_frobenius_preservation`, `thm_frobenius_preservation_reindex`,
  `cor_frobenius_norm_preservation`, `cor_frobenius_norm_preservation_reindex`: relative and
  order-of-magnitude Frobenius norm preservation guarantees.
- `ttSuffixDims`, `frobenius_norm_coreVertUnfold_zero_mul_suffixHorizUnfold`,
  `rem_input_norm_sq_unbiased`, `rem_input_norm_preservation`, `rem_input_norm_order_preservation`,
  `modeResidualMat`, `mode_residual_norm_sq_unbiased`, `mode_residual_frobenius_preservation`,
  `mode_residual_frobenius_norm_preservation`, `krp_frobenius_tt_fin_three_witness`: input TT norm
  estimation, modewise adaptive residual error estimation, and concrete `d = 3` non-vacuity witness.

## Source correspondence

- `main.tex` lines 378–386 and lines 408–495.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2511_03598
open Matrix ProbabilityTheory MeasureTheory TensorTrain
open scoped Kronecker Matrix.Norms.Frobenius ENNReal NNReal InnerProductSpace

/-! ### 1. Product Gaussian Khatri–Rao sketch model -/

section KRPSketchModel

/-- Sample space `Fin ℓ → (k : Fin d) → Fin (n k) → ℝ` of `ℓ` independent columns across `d`
standard Gaussian factor matrices of row dimensions `n : Fin d → ℕ`. -/
@[nolint defsWithUnderscore]
abbrev KRPSampleSpace {d : ℕ} (n : Fin d → ℕ) (ℓ : ℕ) : Type :=
  Fin ℓ → (k : Fin d) → Fin (n k) → ℝ

/-- Product standard Gaussian measure on `KRPSampleSpace n ℓ`, assigning i.i.d. `𝒩(0, 1)` entries
across all columns `i : Fin ℓ`, modes `k : Fin d`, and row indices `j : Fin (n k)`. -/
@[nolint defsWithUnderscore]
noncomputable def krpGaussianMeasure {d : ℕ} (n : Fin d → ℕ) (ℓ : ℕ) :
    Measure (KRPSampleSpace n ℓ) :=
  Measure.pi fun _ : Fin ℓ ↦ Measure.pi fun k : Fin d ↦ Measure.pi fun _ : Fin (n k) ↦
    gaussianReal 0 1

theorem krpGaussianMeasure_def {d : ℕ} (n : Fin d → ℕ) (ℓ : ℕ) :
    krpGaussianMeasure n ℓ = Measure.pi fun _ : Fin ℓ ↦ Measure.pi fun k : Fin d ↦
      Measure.pi fun _ : Fin (n k) ↦ gaussianReal 0 1 := by rfl

/-- `krpGaussianMeasure n ℓ` is a probability measure for all dimensions `n` and sample sizes
`ℓ`. -/
instance instIsProbabilityMeasureKrpGaussianMeasure {d : ℕ} (n : Fin d → ℕ) (ℓ : ℕ) :
    IsProbabilityMeasure (krpGaussianMeasure n ℓ) := by
  rw [krpGaussianMeasure_def]; infer_instance

/-- The `k`-th random factor matrix `Ω_k : Matrix (Fin (n k)) (Fin ℓ) ℝ` of a sample `ω`. -/
@[nolint defsWithUnderscore]
def krpFactorMat {d : ℕ} {n : Fin d → ℕ} {ℓ : ℕ} (ω : KRPSampleSpace n ℓ) (k : Fin d) :
    Matrix (Fin (n k)) (Fin ℓ) ℝ :=
  of fun j i ↦ ω i k j

theorem krpFactorMat_def {d : ℕ} {n : Fin d → ℕ} {ℓ : ℕ} (ω : KRPSampleSpace n ℓ) (k : Fin d) :
    krpFactorMat ω k = of fun j i ↦ ω i k j := by rfl

@[simp, grind =] theorem krpFactorMat_apply {d : ℕ} {n : Fin d → ℕ} {ℓ : ℕ}
    (ω : KRPSampleSpace n ℓ) (k : Fin d) (j : Fin (n k)) (i : Fin ℓ) :
    krpFactorMat ω k j i = ω i k j := by rfl

/-- Measurable equivalence flattening `KRPSampleSpace n ℓ` to entrywise `(k, j, i)` coordinates
across all factor matrices `Ω_1, …, Ω_d`. -/
@[nolint defsWithUnderscore]
def krpFlatMeasurableEquiv {d : ℕ} (n : Fin d → ℕ) (ℓ : ℕ) :
    KRPSampleSpace n ℓ ≃ᵐ (((k : Fin d) × Fin (n k) × Fin ℓ) → ℝ) where
  toFun ω p := ω p.2.2 p.1 p.2.1
  invFun f i k j := f ⟨k, (j, i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun p ↦
    ((measurable_pi_apply p.2.1 : Measurable fun f : Fin (n p.1) → ℝ ↦ f p.2.1).comp
      ((measurable_pi_apply p.1 :
        Measurable fun f : (k : Fin d) → Fin (n k) → ℝ ↦ f p.1).comp
        (measurable_pi_apply p.2.2 : Measurable fun ω : KRPSampleSpace n ℓ ↦ ω p.2.2)))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
    measurable_pi_iff.mpr fun j ↦
      measurable_pi_apply (⟨k, (j, i)⟩ : (k : Fin d) × Fin (n k) × Fin ℓ)

@[simp, grind =] theorem krpFlatMeasurableEquiv_apply {d : ℕ} (n : Fin d → ℕ) (ℓ : ℕ)
    (ω : KRPSampleSpace n ℓ) (p : (k : Fin d) × Fin (n k) × Fin ℓ) :
    krpFlatMeasurableEquiv n ℓ ω p = ω p.2.2 p.1 p.2.1 := by rfl

@[simp, grind =] theorem krpFlatMeasurableEquiv_symm_apply {d : ℕ} (n : Fin d → ℕ) (ℓ : ℕ)
    (f : ((k : Fin d) × Fin (n k) × Fin ℓ) → ℝ) (i : Fin ℓ) (k : Fin d) (j : Fin (n k)) :
    (krpFlatMeasurableEquiv n ℓ).symm f i k j = f ⟨k, (j, i)⟩ := by rfl

/-- `krpFlatMeasurableEquiv n ℓ` carries `krpGaussianMeasure n ℓ` to the flat i.i.d.
`𝒩(0, 1)` product measure across all factor-matrix entries `(k, j, i)`. -/
theorem measurePreserving_krpFlatMeasurableEquiv {d : ℕ} (n : Fin d → ℕ) (ℓ : ℕ) :
    MeasurePreserving (krpFlatMeasurableEquiv n ℓ) (krpGaussianMeasure n ℓ)
      (Measure.pi fun _ : (k : Fin d) × Fin (n k) × Fin ℓ ↦ gaussianReal 0 1) := by
  refine ⟨(krpFlatMeasurableEquiv n ℓ).measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : krpFlatMeasurableEquiv n ℓ ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i : Fin ℓ ↦ Set.univ.pi fun k : Fin d ↦
        Set.univ.pi fun j : Fin (n k) ↦ s ⟨k, (j, i)⟩ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      krpFlatMeasurableEquiv_apply]
    exact ⟨fun h i k j ↦ h ⟨k, (j, i)⟩, fun h p ↦ h p.2.2 p.1 p.2.1⟩
  rw [MeasurableEquiv.map_apply, hpre, krpGaussianMeasure_def, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Finset.prod_comm]
  calc ∏ k : Fin d, ∏ i : Fin ℓ, ∏ j : Fin (n k), gaussianReal 0 1 (s ⟨k, (j, i)⟩)
      = ∏ k : Fin d, ∏ p : Fin (n k) × Fin ℓ, gaussianReal 0 1 (s ⟨k, p⟩) :=
        Finset.prod_congr rfl fun k _ ↦ by
          rw [Finset.prod_comm, ← Finset.univ_product_univ, Finset.prod_product]
    _ = ∏ p : (k : Fin d) × Fin (n k) × Fin ℓ, gaussianReal 0 1 (s p) := by
        rw [← Finset.univ_sigma_univ, Finset.prod_sigma]

/-- Khatri–Rao product sketch matrix `piKhatriRao (krpFactorMat ω)` of dimensions
`((k : Fin d) → Fin (n k)) × Fin ℓ`. -/
@[nolint defsWithUnderscore]
def krpSketchMatrix {d : ℕ} {n : Fin d → ℕ} {ℓ : ℕ} (ω : KRPSampleSpace n ℓ) :
    Matrix ((k : Fin d) → Fin (n k)) (Fin ℓ) ℝ :=
  piKhatriRao (krpFactorMat ω)

theorem krpSketchMatrix_def {d : ℕ} {n : Fin d → ℕ} {ℓ : ℕ} (ω : KRPSampleSpace n ℓ) :
    krpSketchMatrix ω = piKhatriRao (krpFactorMat ω) := by rfl

@[simp, grind =] theorem krpSketchMatrix_apply {d : ℕ} {n : Fin d → ℕ} {ℓ : ℕ}
    (ω : KRPSampleSpace n ℓ) (idx : (k : Fin d) → Fin (n k)) (i : Fin ℓ) :
    krpSketchMatrix ω idx i = ∏ k : Fin d, ω i k (idx k) := by rfl

/-- Reindexed Khatri–Rao product sketch matrix `(krpSketchMatrix ω).submatrix e id` along an
arbitrary row equivalence `e : N_idx ≃ ((k : Fin d) → Fin (n k))` (covering reversed-mode
`Ω_d ⊙ ⋯ ⊙ Ω_1` and `TTSuffixIdx` unfoldings). -/
@[nolint defsWithUnderscore]
def krpSketchMatrixReindex {d : ℕ} {n : Fin d → ℕ} {ℓ : ℕ} {N_idx : Type*}
    (e : N_idx ≃ ((k : Fin d) → Fin (n k))) (ω : KRPSampleSpace n ℓ) :
    Matrix N_idx (Fin ℓ) ℝ :=
  (krpSketchMatrix ω).submatrix e id

theorem krpSketchMatrixReindex_def {d : ℕ} {n : Fin d → ℕ} {ℓ : ℕ} {N_idx : Type*}
    (e : N_idx ≃ ((k : Fin d) → Fin (n k))) (ω : KRPSampleSpace n ℓ) :
    krpSketchMatrixReindex e ω = (krpSketchMatrix ω).submatrix e id := by rfl

@[simp, grind =] theorem krpSketchMatrixReindex_apply {d : ℕ} {n : Fin d → ℕ} {ℓ : ℕ}
    {N_idx : Type*} (e : N_idx ≃ ((k : Fin d) → Fin (n k))) (ω : KRPSampleSpace n ℓ)
    (idx : N_idx) (i : Fin ℓ) :
    krpSketchMatrixReindex e ω idx i = ∏ k : Fin d, ω i k (e idx k) := by rfl

end KRPSketchModel

/-! ### 2. Unbiasedness, multilinear `L^p` bounds, and `ψ_{1/d}` Orlicz norm bounds -/

section UnbiasedAndOrliczBounds

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (∑ i ∈ s, f i) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Marginal measure on a single KRP column `ω i : (k : Fin d) → Fin (n k) → ℝ`. -/
private noncomputable def krpColMeasure {d : ℕ} (n : Fin d → ℕ) :
    Measure ((k : Fin d) → Fin (n k) → ℝ) :=
  Measure.pi fun k : Fin d ↦ Measure.pi fun _ : Fin (n k) ↦ gaussianReal 0 1

private instance instIsProbabilityMeasureKrpColMeasure {d : ℕ} (n : Fin d → ℕ) :
    IsProbabilityMeasure (krpColMeasure n) := by
  dsimp [krpColMeasure]; infer_instance

private lemma measurePreserving_krpEval {d : ℕ} (n : Fin d → ℕ) (ℓ : ℕ) (i : Fin ℓ) :
    MeasurePreserving (fun ω : KRPSampleSpace n ℓ ↦ ω i) (krpGaussianMeasure n ℓ)
      (krpColMeasure n) := by
  rw [krpGaussianMeasure_def]
  exact measurePreserving_eval (fun _ : Fin ℓ ↦ krpColMeasure n) i

private lemma iIndepFun_krpEval {d : ℕ} (n : Fin d → ℕ) (ℓ : ℕ) :
    iIndepFun (fun (i : Fin ℓ) (ω : KRPSampleSpace n ℓ) ↦ ω i) (krpGaussianMeasure n ℓ) := by
  rw [krpGaussianMeasure_def]
  exact iIndepFun_pi (μ := fun _ : Fin ℓ ↦ krpColMeasure n) fun _ ↦ aemeasurable_id

private lemma measurable_krpEval {d : ℕ} (n : Fin d → ℕ) (ℓ : ℕ) (i : Fin ℓ) :
    Measurable (fun ω : KRPSampleSpace n ℓ ↦ ω i) :=
  measurable_pi_apply i

private lemma measurable_rowInner_sq {d : ℕ} {n : Fin d → ℕ}
    (y : ((k : Fin d) → Fin (n k)) → ℝ) :
    Measurable (fun f : (k : Fin d) → Fin (n k) → ℝ ↦
      (∑ idx : ((k : Fin d) → Fin (n k)), y idx * ∏ k : Fin d, f k (idx k)) ^ 2) :=
  (Finset.measurable_sum Finset.univ fun idx _ ↦ measurable_const.mul
    (Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_pi_apply (idx k)).comp (measurable_pi_apply k))).pow_const 2

private lemma integrable_rowInner_sq_col {d : ℕ} {n : Fin d → ℕ}
    (y : ((k : Fin d) → Fin (n k)) → ℝ) :
    Integrable (fun f : (k : Fin d) → Fin (n k) → ℝ ↦
      (∑ idx : ((k : Fin d) → Fin (n k)), y idx * ∏ k : Fin d, f k (idx k)) ^ 2)
      (krpColMeasure n) := by
  refine (integrable_abs_rpow_multilinear_gaussian y zero_le_two).congr (ae_of_all _ fun f ↦ ?_)
  change |∑ idx, y idx * ∏ k, f k (idx k)| ^ (2 : ℝ) = (∑ idx, y idx * ∏ k, f k (idx k)) ^ 2
  rw [Real.rpow_two, sq_abs]

/-- **Unbiasedness in Theorem 3.4 (`main.tex:410, 421`)**: for any `d`, `n`, `[Fintype m]`,
`A : Matrix m ((k : Fin d) → Fin (n k)) ℝ`, and `1 ≤ ℓ`,
`∫ ω, (1 / ℓ) * ‖A * krpSketchMatrix ω‖_F^2 = ‖A‖_F^2`. -/
theorem krp_frobenius_sq_unbiased {d ℓ : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (hℓ : 1 ≤ ℓ) (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) :
    ∫ ω, (1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 ∂(krpGaussianMeasure n ℓ) = ‖A‖ ^ 2 := by
  classical
  let μ := krpGaussianMeasure n ℓ
  let colSq (i : Fin ℓ) (ω : KRPSampleSpace n ℓ) : ℝ :=
    ∑ j : m, (∑ idx : ((k : Fin d) → Fin (n k)), A j idx * ∏ k : Fin d, ω i k (idx k)) ^ 2
  have hcol_int : ∀ i : Fin ℓ, Integrable (colSq i) μ := fun i ↦
    integrable_sum_finset Finset.univ fun j _ ↦
      (measurePreserving_krpEval n ℓ i).integrable_comp_of_integrable
        (integrable_rowInner_sq_col (A j))
  have hcol_eval : ∀ i : Fin ℓ, ∫ ω, colSq i ω ∂μ = ‖A‖ ^ 2 := fun i ↦ by
    have hmp := measurePreserving_krpEval n ℓ i
    have hsum : ∫ ω, colSq i ω ∂μ = ∑ j : m, ∫ ω,
        (∑ idx : ((k : Fin d) → Fin (n k)), A j idx * ∏ k : Fin d, ω i k (idx k)) ^ 2 ∂μ :=
      integral_finsetSum Finset.univ fun j _ ↦
        hmp.integrable_comp_of_integrable (integrable_rowInner_sq_col (A j))
    rw [hsum]
    have hterm : ∀ j : m, ∫ ω,
        (∑ idx : ((k : Fin d) → Fin (n k)), A j idx * ∏ k : Fin d, ω i k (idx k)) ^ 2 ∂μ =
        ∑ idx : ((k : Fin d) → Fin (n k)), (A j idx) ^ 2 := fun j ↦ by
      let g : ((k : Fin d) → Fin (n k) → ℝ) → ℝ := fun f ↦
        (∑ idx : ((k : Fin d) → Fin (n k)), A j idx * ∏ k : Fin d, f k (idx k)) ^ 2
      have hg : ∫ ω, g (ω i) ∂μ = ∫ f, g f ∂(krpColMeasure n) := by
        rw [← integral_map (measurable_krpEval n ℓ i).aemeasurable
          (measurable_rowInner_sq (A j)).aestronglyMeasurable, hmp.map_eq]
      exact hg.trans (integral_sq_multilinear_gaussian (A j))
    simp_rw [hterm]
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [sq]
  have heq : (fun ω : KRPSampleSpace n ℓ ↦ (1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2) =
      fun ω ↦ (1 / (ℓ : ℝ)) * ∑ i : Fin ℓ, colSq i ω := by
    ext ω
    congr 1
    rw [krpSketchMatrix_def, frobenius_norm_sq_mul_piKhatriRao]
    rfl
  rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcol_int i]
  simp_rw [hcol_eval]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hℓ_ne]

private lemma mul_krpSketchMatrixReindex_eq {d ℓ : ℕ} {n : Fin d → ℕ} {m N_idx : Type*}
    [Fintype N_idx] (e : N_idx ≃ ((k : Fin d) → Fin (n k))) (A : Matrix m N_idx ℝ)
    (ω : KRPSampleSpace n ℓ) :
    A * krpSketchMatrixReindex e ω = A.submatrix id e.symm * krpSketchMatrix ω := by
  ext j c
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, krpSketchMatrixReindex_apply,
    krpSketchMatrix_apply]
  exact Fintype.sum_equiv e _ _ fun idx ↦ by simp

private lemma frobenius_norm_sq_submatrix_right {m N₁ N₂ : Type*} [Fintype m] [Fintype N₁]
    [Fintype N₂] (e : N₁ ≃ N₂) (A : Matrix m N₂ ℝ) :
    ‖A.submatrix id e‖ ^ 2 = ‖A‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Reindexed unbiasedness of `(1 / ℓ) * ‖A * krpSketchMatrixReindex e ω‖_F^2` for any
equivalence `e : N_idx ≃ ((k : Fin d) → Fin (n k))`. -/
theorem krp_frobenius_sq_unbiased_reindex {d ℓ : ℕ} {n : Fin d → ℕ} {m N_idx : Type*}
    [Fintype m] [Fintype N_idx] (hℓ : 1 ≤ ℓ) (e : N_idx ≃ ((k : Fin d) → Fin (n k)))
    (A : Matrix m N_idx ℝ) :
    ∫ ω, (1 / (ℓ : ℝ)) * ‖A * krpSketchMatrixReindex e ω‖ ^ 2 ∂(krpGaussianMeasure n ℓ) =
      ‖A‖ ^ 2 := by
  simp_rw [mul_krpSketchMatrixReindex_eq e A]
  rw [krp_frobenius_sq_unbiased hℓ, frobenius_norm_sq_submatrix_right]

/-- **Equation (3.8) (`main.tex:433`)**: for any row vector
`y : ((k : Fin d) → Fin (n k)) → ℝ`, column `i : Fin ℓ`, and real `1 ≤ p`,
`(∫ ω, |∑ idx, y idx * ∏ k, ω i k (idx k)| ^ p ∂μ) ^ (1 / p) ≤ (C * √p)^d * ‖y‖_2`. -/
theorem krp_col_inner_lp_le {d ℓ : ℕ} {n : Fin d → ℕ}
    (y : ((k : Fin d) → Fin (n k)) → ℝ) (i : Fin ℓ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, |∑ idx : ((k : Fin d) → Fin (n k)), y idx * ∏ k : Fin d, ω i k (idx k)| ^ p
        ∂(krpGaussianMeasure n ℓ)) ^ (1 / p) ≤
      (gaussianSubgaussianConst * Real.sqrt p) ^ d *
        Real.sqrt (∑ idx : ((k : Fin d) → Fin (n k)), (y idx) ^ 2) := by
  have hmp := measurePreserving_krpEval n ℓ i
  let g : ((k : Fin d) → Fin (n k) → ℝ) → ℝ := fun f ↦
    |∑ idx : ((k : Fin d) → Fin (n k)), y idx * ∏ k : Fin d, f k (idx k)| ^ p
  have hg_meas : Measurable g :=
    (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun idx _ ↦
      measurable_const.mul (Finset.measurable_prod Finset.univ fun k _ ↦
        (measurable_pi_apply (idx k)).comp (measurable_pi_apply k)))).pow_const p
  have hint : ∫ ω, g (ω i) ∂(krpGaussianMeasure n ℓ) = ∫ f, g f ∂(krpColMeasure n) := by
    rw [← integral_map (measurable_krpEval n ℓ i).aemeasurable hg_meas.aestronglyMeasurable,
      hmp.map_eq]
  change (∫ ω, g (ω i) ∂(krpGaussianMeasure n ℓ)) ^ (1 / p) ≤ _
  rw [hint]
  exact rpow_integral_abs_multilinear_gaussian_le y hp

/-- Centered normalized `i`-th column squared-norm deviation (`main.tex:425`):
`X_i(ω) = (1 / ‖A‖^2) * (∑ j, ((A * krpSketchMatrix ω) j i)^2 - ‖A‖^2)`. -/
@[nolint defsWithUnderscore]
noncomputable def krpColDev {d ℓ : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (i : Fin ℓ) (ω : KRPSampleSpace n ℓ) : ℝ :=
  (1 / ‖A‖ ^ 2) * ((∑ j : m, ((A * krpSketchMatrix ω) j i) ^ 2) - ‖A‖ ^ 2)

theorem krpColDev_def {d ℓ : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (i : Fin ℓ) (ω : KRPSampleSpace n ℓ) :
    krpColDev A i ω =
      (1 / ‖A‖ ^ 2) * ((∑ j : m, ((A * krpSketchMatrix ω) j i) ^ 2) - ‖A‖ ^ 2) := by rfl

@[simp, grind =] theorem krpColDev_apply {d ℓ : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (i : Fin ℓ) (ω : KRPSampleSpace n ℓ) :
    krpColDev A i ω =
      (1 / ‖A‖ ^ 2) * ((∑ j : m, ((A * krpSketchMatrix ω) j i) ^ 2) - ‖A‖ ^ 2) := by rfl

private noncomputable def krpColForm {d : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (f : (k : Fin d) → Fin (n k) → ℝ) : ℝ :=
  (1 / ‖A‖ ^ 2) * ((∑ j : m, (∑ idx : ((k : Fin d) → Fin (n k)),
    A j idx * ∏ k : Fin d, f k (idx k)) ^ 2) - ‖A‖ ^ 2)

private lemma krpColDev_eq_comp_eval {d ℓ : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (i : Fin ℓ) :
    krpColDev A i = (krpColForm A) ∘ (fun ω : KRPSampleSpace n ℓ ↦ ω i) := by
  ext ω
  simp [krpColForm, krpSketchMatrix_def, mul_piKhatriRao_apply, krpFactorMat_apply]

private lemma measurable_krpColForm {d : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) :
    Measurable (krpColForm A) := by
  refine measurable_const.mul ((Finset.measurable_sum Finset.univ fun j _ ↦ ?_).sub_const _)
  refine (Finset.measurable_sum Finset.univ fun idx _ ↦ measurable_const.mul
    (Finset.measurable_prod Finset.univ fun k _ ↦ ?_)).pow_const 2
  exact (measurable_pi_apply (idx k)).comp (measurable_pi_apply k)

private lemma measurable_krpColDev {d ℓ : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (i : Fin ℓ) :
    Measurable (krpColDev A i) := by
  rw [krpColDev_eq_comp_eval A i]
  exact (measurable_krpColForm A).comp (measurable_krpEval n ℓ i)

/-- Mutual independence of the column deviations `krpColDev A i` across `i : Fin ℓ`. -/
theorem iIndepFun_krpColDev {d ℓ : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) :
    iIndepFun (krpColDev A) (krpGaussianMeasure n ℓ) := by
  have hcomp : (krpColDev (ℓ := ℓ) A) = fun i ω ↦ krpColForm A (ω i) := by
    ext i ω; exact congr_fun (krpColDev_eq_comp_eval A i) ω
  rw [hcomp]
  exact (iIndepFun_krpEval n ℓ).comp (fun _ ↦ krpColForm A) fun _ ↦ measurable_krpColForm A

private lemma avg_krpColDev_eq {d ℓ : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    {A : Matrix m ((k : Fin d) → Fin (n k)) ℝ} (hA : ‖A‖ ≠ 0) (ω : KRPSampleSpace n ℓ)
    (hℓ : 1 ≤ ℓ) :
    ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, krpColDev A i ω =
      (1 / ‖A‖ ^ 2) * ((1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 - ‖A‖ ^ 2) := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm_ne : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have hsum : ∑ i : Fin ℓ, ∑ j : m, ((A * krpSketchMatrix ω) j i) ^ 2 =
      ‖A * krpSketchMatrix ω‖ ^ 2 := by
    rw [krpSketchMatrix_def, frobenius_norm_sq_mul_piKhatriRao]
    simp [mul_piKhatriRao_apply]
  simp only [krpColDev_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hℓ_ne, hnorm_ne]

/-- Each centered normalized column deviation `krpColDev A i` has mean zero (`main.tex:425`). -/
theorem integral_krpColDev_eq_zero {d ℓ : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (i : Fin ℓ) :
    ∫ ω, krpColDev A i ω ∂(krpGaussianMeasure n ℓ) = 0 := by
  have hmp := measurePreserving_krpEval n ℓ i
  let ν := krpColMeasure n
  have hsum_int : Integrable (fun f : (k : Fin d) → Fin (n k) → ℝ ↦
      ∑ j : m, (∑ idx : ((k : Fin d) → Fin (n k)),
        A j idx * ∏ k : Fin d, f k (idx k)) ^ 2) ν :=
    integrable_sum_finset Finset.univ fun j _ ↦ integrable_rowInner_sq_col (A j)
  have hsum_val : ∫ f : (k : Fin d) → Fin (n k) → ℝ,
      ∑ j : m, (∑ idx : ((k : Fin d) → Fin (n k)),
        A j idx * ∏ k : Fin d, f k (idx k)) ^ 2 ∂ν = ‖A‖ ^ 2 := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_rowInner_sq_col (A j)]
    have hrow : ∀ j : m, ∫ f : (k : Fin d) → Fin (n k) → ℝ,
        (∑ idx : ((k : Fin d) → Fin (n k)), A j idx * ∏ k : Fin d, f k (idx k)) ^ 2 ∂ν =
        ∑ idx : ((k : Fin d) → Fin (n k)), (A j idx) ^ 2 := fun j ↦
      integral_sq_multilinear_gaussian (A j)
    trans ∑ j : m, ∑ idx : ((k : Fin d) → Fin (n k)), (A j idx) ^ 2
    · exact Finset.sum_congr rfl fun j _ ↦ hrow j
    · rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
      simp only [sq]
  have hint_comp : ∫ ω, (krpColForm A ∘ fun ω : KRPSampleSpace n ℓ ↦ ω i) ω
      ∂(krpGaussianMeasure n ℓ) = ∫ f, krpColForm A f ∂ν := by
    change ∫ ω, krpColForm A (ω i) ∂(krpGaussianMeasure n ℓ) = ∫ f, krpColForm A f ∂ν
    rw [← integral_map (measurable_krpEval n ℓ i).aemeasurable
      (measurable_krpColForm A).aestronglyMeasurable, hmp.map_eq]
  rw [krpColDev_eq_comp_eval A i, hint_comp]
  change ∫ f, (1 / ‖A‖ ^ 2) * ((∑ j : m, (∑ idx : ((k : Fin d) → Fin (n k)),
      A j idx * ∏ k : Fin d, f k (idx k)) ^ 2) - ‖A‖ ^ 2) ∂ν = 0
  rw [integral_const_mul, integral_sub hsum_int (integrable_const _), integral_const,
    probReal_univ, one_smul, hsum_val, sub_self, mul_zero]

private noncomputable def rowSqCol {d : ℕ} {n : Fin d → ℕ} {m : Type*}
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (j : m)
    (f : (k : Fin d) → Fin (n k) → ℝ) : ℝ :=
  (∑ idx : ((k : Fin d) → Fin (n k)), A j idx * ∏ k : Fin d, f k (idx k)) ^ 2

private lemma memLp_rowSqCol {d : ℕ} {n : Fin d → ℕ} {m : Type*}
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (j : m) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (rowSqCol A j) (ENNReal.ofReal p) (krpColMeasure n) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmeas : Measurable (rowSqCol A j) := measurable_rowInner_sq (A j)
  rw [← integrable_norm_rpow_iff hmeas.aestronglyMeasurable
    (by simp [hp0]) ENNReal.ofReal_ne_top]
  refine (integrable_abs_rpow_multilinear_gaussian (A j) (p := 2 * p) (by linarith)).congr
    (ae_of_all _ fun f ↦ ?_)
  let s : ℝ := ∑ idx : ((k : Fin d) → Fin (n k)), A j idx * ∏ k : Fin d, f k (idx k)
  change |s| ^ (2 * p) = ‖s ^ 2‖ ^ (ENNReal.ofReal p).toReal
  rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, abs_sq, ← sq_abs,
    ← Real.rpow_natCast |s| 2, ← Real.rpow_mul (abs_nonneg _),
    show ((2 : ℕ) : ℝ) * p = 2 * p by norm_num]

private lemma integrable_abs_rpow_krpColDev {d ℓ : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (i : Fin ℓ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |krpColDev A i ω| ^ p) (krpGaussianMeasure n ℓ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsum_mem : MemLp (krpColForm A) (ENNReal.ofReal p) (krpColMeasure n) := by
    have hsumZ : MemLp (∑ j : m, rowSqCol A j) (ENNReal.ofReal p) (krpColMeasure n) :=
      memLp_sum_finset Finset.univ fun j _ ↦ memLp_rowSqCol A j hp
    have hsumZ' : MemLp (fun f ↦ ∑ j : m, rowSqCol A j f) (ENNReal.ofReal p) (krpColMeasure n) := by
      convert hsumZ using 1
      ext f; simp
    exact (hsumZ'.sub (memLp_const _)).const_mul (1 / ‖A‖ ^ 2)
  have hmem_dev : MemLp (krpColDev A i) (ENNReal.ofReal p) (krpGaussianMeasure n ℓ) := by
    rw [krpColDev_eq_comp_eval A i]
    exact hsum_mem.comp_measurePreserving (measurePreserving_krpEval n ℓ i)
  exact (hmem_dev.integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top).congr
    (ae_of_all _ fun ω ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs])

private lemma krpColForm_eq_const_mul_sum_sub_mean {d : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (f : (k : Fin d) → Fin (n k) → ℝ) :
    krpColForm A f =
      (1 / ‖A‖ ^ 2) * ∑ j : m, (rowSqCol A j f - ∫ x, rowSqCol A j x ∂(krpColMeasure n)) := by
  have hmean : ∀ j : m, ∫ x, rowSqCol A j x ∂(krpColMeasure n) =
      ∑ idx : ((k : Fin d) → Fin (n k)), (A j idx) ^ 2 := fun j ↦
    integral_sq_multilinear_gaussian (A j)
  have hnormA : ‖A‖ ^ 2 = ∑ j : m, ∑ idx : ((k : Fin d) → Fin (n k)), (A j idx) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [sq]
  rw [Finset.sum_sub_distrib]
  simp_rw [hmean]
  rw [← hnormA]
  rfl

private lemma rowSqCol_sub_mean_lp_le {d : ℕ} {n : Fin d → ℕ} {m : Type*}
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (j : m) {p : ℝ} (hp : 1 ≤ p) :
    (∫ f, |rowSqCol A j f - ∫ x, rowSqCol A j x ∂(krpColMeasure n)| ^ p ∂(krpColMeasure n)) ^
        (1 / p) ≤
      2 * (gaussianSubgaussianConst * Real.sqrt (2 * p)) ^ (2 * d) *
        (∑ idx : ((k : Fin d) → Fin (n k)), (A j idx) ^ 2) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p1 : 1 ≤ 2 * p := by linarith
  have hcent := rpow_integral_abs_sub_integral_rpow_le hp (memLp_rowSqCol A j hp)
  have h2p := rpow_integral_abs_multilinear_gaussian_le (A j) h2p1
  have hsq2p : (∫ f, |rowSqCol A j f| ^ p ∂(krpColMeasure n)) ^ (1 / p) =
      ((∫ f, |∑ idx : ((k : Fin d) → Fin (n k)),
        A j idx * ∏ k : Fin d, f k (idx k)| ^ (2 * p) ∂(krpColMeasure n)) ^ (1 / (2 * p))) ^ 2 := by
    have hZ_eq : ∀ f, |rowSqCol A j f| ^ p =
        |∑ idx : ((k : Fin d) → Fin (n k)), A j idx * ∏ k : Fin d, f k (idx k)| ^ (2 * p) :=
      fun f ↦ by
        dsimp [rowSqCol]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast |∑ idx, _| 2,
          ← Real.rpow_mul (abs_nonneg _), show ((2 : ℕ) : ℝ) * p = 2 * p by norm_num]
    simp_rw [hZ_eq]
    rw [← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      show (1 / (2 * p)) * ((2 : ℕ) : ℝ) = 1 / p by push_cast; field_simp [hp0.ne']]
  have hsq_bd : ((∫ f, |∑ idx : ((k : Fin d) → Fin (n k)),
      A j idx * ∏ k : Fin d, f k (idx k)| ^ (2 * p) ∂(krpColMeasure n)) ^ (1 / (2 * p))) ^ 2 ≤
      (gaussianSubgaussianConst * Real.sqrt (2 * p)) ^ (2 * d) *
        (∑ idx : ((k : Fin d) → Fin (n k)), (A j idx) ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) h2p 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← pow_mul, mul_comm d 2]
  exact hcent.trans (hsq2p ▸ (mul_le_mul_of_nonneg_left hsq_bd zero_le_two).trans_eq (by ring))

/-- **Polynomial $L^p$ moment bound (`main.tex:436-439`)**: for `‖A‖ ≠ 0`, `i : Fin ℓ`, and
`1 ≤ p`,
`(∫ ω, |krpColDev A i ω| ^ p ∂μ) ^ (1 / p) ≤ 2 * (gaussianSubgaussianConst * √2)^(2d) * p^d`. -/
theorem krpColDev_lp_le {d ℓ : ℕ} {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (hA : ‖A‖ ≠ 0) (i : Fin ℓ) {p : ℝ}
    (hp : 1 ≤ p) :
    (∫ ω, |krpColDev A i ω| ^ p ∂(krpGaussianMeasure n ℓ)) ^ (1 / p) ≤
      2 * (gaussianSubgaussianConst * Real.sqrt 2) ^ (2 * d) * p ^ d := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmp := measurePreserving_krpEval n ℓ i
  let ν := krpColMeasure n
  rw [krpColDev_eq_comp_eval A i]
  have hint_comp : ∫ ω, |(krpColForm A ∘ fun ω : KRPSampleSpace n ℓ ↦ ω i) ω| ^ p
      ∂(krpGaussianMeasure n ℓ) = ∫ f, |krpColForm A f| ^ p ∂ν := by
    let g : ((k : Fin d) → Fin (n k) → ℝ) → ℝ := fun f ↦ |krpColForm A f| ^ p
    have hg_meas : Measurable g :=
      (continuous_abs.measurable.comp (measurable_krpColForm A)).pow_const p
    change ∫ ω, g (ω i) ∂(krpGaussianMeasure n ℓ) = ∫ f, g f ∂ν
    rw [← integral_map (measurable_krpEval n ℓ i).aemeasurable hg_meas.aestronglyMeasurable,
      hmp.map_eq]
  change (∫ ω, |(krpColForm A ∘ fun ω : KRPSampleSpace n ℓ ↦ ω i) ω| ^ p
    ∂(krpGaussianMeasure n ℓ)) ^ (1 / p) ≤ _
  rw [hint_comp]
  let Y : m → ((k : Fin d) → Fin (n k) → ℝ) → ℝ :=
    fun j f ↦ rowSqCol A j f - ∫ x, rowSqCol A j x ∂ν
  have hY_mem : ∀ j : m, MemLp (Y j) (ENNReal.ofReal p) ν :=
    fun j ↦ (memLp_rowSqCol A j hp).sub (memLp_const _)
  have hsum_Y : (fun f ↦ ∑ j : m, Y j f) = ∑ j : m, Y j := by ext; simp
  have htri := MeasureTheory.lpNorm_sum_le (s := Finset.univ) (f := Y) (fun j _ ↦ hY_mem j)
    (ENNReal.one_le_ofReal.mpr hp)
  have hsum_Y_mem : MemLp (fun f ↦ ∑ j : m, Y j f) (ENNReal.ofReal p) ν :=
    hsum_Y ▸ memLp_sum_finset Finset.univ fun j _ ↦ hY_mem j
  rw [← hsum_Y, lpNorm_eq_integral_norm_rpow_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
    hsum_Y_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, ← one_div] at htri
  have hnorm_j : ∀ j : m, lpNorm (Y j) (ENNReal.ofReal p) ν =
      (∫ f, |Y j f| ^ p ∂ν) ^ (1 / p) := fun j ↦ by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
      (hY_mem j).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, ← one_div]
    simp [Real.norm_eq_abs]
  simp_rw [hnorm_j, Real.norm_eq_abs] at htri
  have hpull : (∫ f, |krpColForm A f| ^ p ∂ν) ^ (1 / p) =
      (1 / ‖A‖ ^ 2) * (∫ f, |∑ j : m, Y j f| ^ p ∂ν) ^ (1 / p) := by
    have hnonneg : 0 ≤ 1 / ‖A‖ ^ 2 := by positivity
    have hcongr : ∀ f, |krpColForm A f| ^ p = (1 / ‖A‖ ^ 2) ^ p * |∑ j : m, Y j f| ^ p :=
      fun f ↦ by
        rw [krpColForm_eq_const_mul_sum_sub_mean A f, abs_mul, abs_of_nonneg hnonneg,
          Real.mul_rpow hnonneg (abs_nonneg _)]
    simp_rw [hcongr]
    rw [integral_const_mul,
      Real.mul_rpow (Real.rpow_nonneg hnonneg p) (integral_nonneg fun _ ↦ by positivity),
      ← Real.rpow_mul hnonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hsum_bd : ∑ j : m, (∫ f, |Y j f| ^ p ∂ν) ^ (1 / p) ≤
      2 * (gaussianSubgaussianConst * Real.sqrt (2 * p)) ^ (2 * d) * ‖A‖ ^ 2 := by
    calc ∑ j : m, (∫ f, |Y j f| ^ p ∂ν) ^ (1 / p)
        ≤ ∑ j : m, 2 * (gaussianSubgaussianConst * Real.sqrt (2 * p)) ^ (2 * d) *
            (∑ idx : ((k : Fin d) → Fin (n k)), (A j idx) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ rowSqCol_sub_mean_lp_le A j hp
      _ = 2 * (gaussianSubgaussianConst * Real.sqrt (2 * p)) ^ (2 * d) *
            ∑ j : m, ∑ idx : ((k : Fin d) → Fin (n k)), (A j idx) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = 2 * (gaussianSubgaussianConst * Real.sqrt (2 * p)) ^ (2 * d) * ‖A‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
          simp only [sq]
  have hpow_rw : (gaussianSubgaussianConst * Real.sqrt (2 * p)) ^ (2 * d) =
      (gaussianSubgaussianConst * Real.sqrt 2) ^ (2 * d) * p ^ d := by
    rw [Real.sqrt_mul zero_le_two, ← mul_assoc, mul_pow, pow_mul (Real.sqrt p) 2 d,
      Real.sq_sqrt hp0.le]
  have hA2_ne : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero 2 hA
  calc (∫ f, |krpColForm A f| ^ p ∂ν) ^ (1 / p)
      = (1 / ‖A‖ ^ 2) * (∫ f, |∑ j : m, Y j f| ^ p ∂ν) ^ (1 / p) := hpull
    _ ≤ (1 / ‖A‖ ^ 2) * (2 * (gaussianSubgaussianConst * Real.sqrt (2 * p)) ^ (2 * d) * ‖A‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (htri.trans hsum_bd) (by positivity)
    _ = 2 * (gaussianSubgaussianConst * Real.sqrt 2) ^ (2 * d) * p ^ d := by
        rw [hpow_rw]; field_simp [hA2_ne]

/-- Universal `ψ_{1/d}` Orlicz norm bound constant `(2e)^d * 2 * (C_S √2)^(2d)` for
`krpColDev A i` (`main.tex:441`). -/
@[nolint defsWithUnderscore]
noncomputable def krpOrliczConst (d : ℕ) : ℝ :=
  (2 * Real.exp 1) ^ d * (2 * (gaussianSubgaussianConst * Real.sqrt 2) ^ (2 * d))

theorem krpOrliczConst_def (d : ℕ) :
    krpOrliczConst d =
      (2 * Real.exp 1) ^ d * (2 * (gaussianSubgaussianConst * Real.sqrt 2) ^ (2 * d)) := by rfl

theorem krpOrliczConst_pos (d : ℕ) : 0 < krpOrliczConst d := by
  rw [krpOrliczConst_def]
  have hcs : 0 < gaussianSubgaussianConst := gaussianSubgaussianConst_pos
  positivity

/-- Sub-Weibull `ψ_{1/d}` Orlicz membership for each column deviation `krpColDev A i`
(`main.tex:440-441`). -/
theorem memOrliczPsi_krpColDev {d ℓ : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (hA : ‖A‖ ≠ 0) (i : Fin ℓ) :
    MemOrliczPsi (1 / (d : ℝ)) (krpColDev A i) (krpGaussianMeasure n ℓ) :=
  memOrliczPsi_inv_nat_of_lp_moment_le hd (measurable_krpColDev A i).aestronglyMeasurable
    (by have := gaussianSubgaussianConst_pos; positivity)
    (fun _ hp ↦ integrable_abs_rpow_krpColDev A i hp)
    fun _ hp ↦ krpColDev_lp_le A hA i hp

/-- Quantitative `ψ_{1/d}` Orlicz norm bound `‖krpColDev A i‖_{ψ_{1/d}} ≤ krpOrliczConst d`
(`main.tex:441`). -/
theorem psiOrliczNorm_krpColDev_le {d ℓ : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) (hA : ‖A‖ ≠ 0) (i : Fin ℓ) :
    psiOrliczNorm (1 / (d : ℝ)) (krpColDev A i) (krpGaussianMeasure n ℓ) ≤ krpOrliczConst d :=
  psiOrliczNorm_inv_nat_le_of_lp_moment_le hd (measurable_krpColDev A i).aestronglyMeasurable
    (by have := gaussianSubgaussianConst_pos; positivity)
    (fun _ hp ↦ integrable_abs_rpow_krpColDev A i hp)
    fun _ hp ↦ krpColDev_lp_le A hA i hp

end UnbiasedAndOrliczBounds

/-! ### 3. Exponential tail bound and Theorem 3.4 -/

section Theorem34

/-- Gaussian-regime prefactor `C_1(1/d) * C_d` (`main.tex:444`). -/
@[nolint defsWithUnderscore]
noncomputable def krpNormConstRawPrime (d : ℕ) : ℝ :=
  subWeibullSumConst1 (1 / (d : ℝ)) * krpOrliczConst d

theorem krpNormConstRawPrime_def (d : ℕ) :
    krpNormConstRawPrime d = subWeibullSumConst1 (1 / (d : ℝ)) * krpOrliczConst d := by rfl

theorem krpNormConstRawPrime_pos {d : ℕ} (hd : 1 ≤ d) : 0 < krpNormConstRawPrime d := by
  rw [krpNormConstRawPrime_def]
  exact mul_pos (subWeibullSumConst1_pos (one_div_pos.mpr (mod_cast hd))) (krpOrliczConst_pos d)

/-- Sample-complexity Gaussian-regime constant `√2 * krpNormConstRawPrime d`. -/
@[nolint defsWithUnderscore]
noncomputable def krpNormConstPrime (d : ℕ) : ℝ :=
  Real.sqrt 2 * krpNormConstRawPrime d

theorem krpNormConstPrime_def (d : ℕ) :
    krpNormConstPrime d = Real.sqrt 2 * krpNormConstRawPrime d := by rfl

theorem krpNormConstPrime_pos {d : ℕ} (hd : 1 ≤ d) : 0 < krpNormConstPrime d := by
  rw [krpNormConstPrime_def]
  exact mul_pos (Real.sqrt_pos.mpr zero_lt_two) (krpNormConstRawPrime_pos hd)

/-- Heavy-tail-regime constant `C_2(1/d) * C_d` (`main.tex:444`). -/
@[nolint defsWithUnderscore]
noncomputable def krpNormConstDoublePrime (d : ℕ) : ℝ :=
  subWeibullSumConst2 (1 / (d : ℝ)) * krpOrliczConst d

theorem krpNormConstDoublePrime_def (d : ℕ) :
    krpNormConstDoublePrime d = subWeibullSumConst2 (1 / (d : ℝ)) * krpOrliczConst d := by rfl

theorem krpNormConstDoublePrime_pos {d : ℕ} (hd : 1 ≤ d) : 0 < krpNormConstDoublePrime d := by
  rw [krpNormConstDoublePrime_def]
  exact mul_pos (subWeibullSumConst2_pos (one_div_pos.mpr (mod_cast hd))) (krpOrliczConst_pos d)

/-- **Step 2 exponential tail inequality (`main.tex:444`)**: for `1 ≤ d`, `1 ≤ ℓ`, `0 ≤ t`, and
any `A : Matrix m ((k : Fin d) → Fin (n k)) ℝ` (including `‖A‖ = 0`),
`Pr(|(1/ℓ) ‖A Ω‖_F^2 - ‖A‖_F^2| > (C_1' √(t/ℓ) + C_2'' t^d / ℓ) ‖A‖_F^2) ≤ 2 e^{-t}`. -/
theorem krp_frobenius_tail_gt_le {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) {n : Fin d → ℕ}
    {m : Type*} [Fintype m] (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (krpGaussianMeasure n ℓ).real {ω |
        (krpNormConstRawPrime d * Real.sqrt (t / (ℓ : ℝ)) +
          krpNormConstDoublePrime d * t ^ d / (ℓ : ℝ)) * ‖A‖ ^ 2 <
        |(1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 - ‖A‖ ^ 2|} ≤
      2 * Real.exp (-t) := by
  by_cases hA : ‖A‖ = 0
  · have hAmat : A = 0 := norm_eq_zero.mp hA
    have hempty : {ω : KRPSampleSpace n ℓ |
        (krpNormConstRawPrime d * Real.sqrt (t / (ℓ : ℝ)) +
          krpNormConstDoublePrime d * t ^ d / (ℓ : ℝ)) * ‖A‖ ^ 2 <
        |(1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 - ‖A‖ ^ 2|} = ∅ := by
      ext ω; simp [hAmat]
    rw [hempty, measureReal_empty]
    positivity
  · have hnorm_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_ne_zero hA
    have htail := measureReal_abs_avg_subWeibull_gt_le hℓ hd (iIndepFun_krpColDev A)
      (fun i ↦ (measurable_krpColDev A i).aestronglyMeasurable)
      (fun i ↦ integral_krpColDev_eq_zero A i) (krpOrliczConst_pos d).le
      (fun i ↦ memOrliczPsi_krpColDev hd A hA i) (fun i ↦ psiOrliczNorm_krpColDev_le hd A hA i) ht
    refine htail.trans_eq' ?_
    congr 2; ext ω
    have hevent : subWeibullSumConst1 (1 / (d : ℝ)) * krpOrliczConst d * Real.sqrt (t / (ℓ : ℝ)) +
          subWeibullSumConst2 (1 / (d : ℝ)) * krpOrliczConst d * t ^ d / (ℓ : ℝ) <
          |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, krpColDev A i ω| ↔
        (krpNormConstRawPrime d * Real.sqrt (t / (ℓ : ℝ)) +
          krpNormConstDoublePrime d * t ^ d / (ℓ : ℝ)) * ‖A‖ ^ 2 <
          |(1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 - ‖A‖ ^ 2| := by
      rw [avg_krpColDev_eq hA ω hℓ, abs_mul, abs_of_pos (one_div_pos.mpr hnorm_pos),
        ← mul_lt_mul_iff_left₀ hnorm_pos, krpNormConstRawPrime_def, krpNormConstDoublePrime_def]
      constructor <;> intro h <;> linarith [show ‖A‖ ^ 2 *
        (subWeibullSumConst1 (1 / (d : ℝ)) * krpOrliczConst d * Real.sqrt (t / (ℓ : ℝ)) +
          subWeibullSumConst2 (1 / (d : ℝ)) * krpOrliczConst d * t ^ d / (ℓ : ℝ)) =
        (subWeibullSumConst1 (1 / (d : ℝ)) * krpOrliczConst d * Real.sqrt (t / (ℓ : ℝ)) +
          subWeibullSumConst2 (1 / (d : ℝ)) * krpOrliczConst d * t ^ d / (ℓ : ℝ)) * ‖A‖ ^ 2 by ring,
        show ‖A‖ ^ 2 * (1 / ‖A‖ ^ 2 * |(1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 - ‖A‖ ^ 2|) =
          |(1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 - ‖A‖ ^ 2| by field_simp [hnorm_pos.ne']]
    exact hevent

private lemma half_lt_log_two_div_of_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 / 2 : ℝ) < Real.log (2 / δ) := by
  have hhalf : (1 / 2 : ℝ) < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_log zero_lt_two]
    have h1 := Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  exact hhalf.trans_le (Real.log_le_log zero_lt_two (le_div_iff₀ hδ0 |>.mpr (by linarith)))

private lemma krp_quad_sample_bound {d ℓ : ℕ} (hd : 1 ≤ d) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hℓ_bd : 4 * max (ε⁻¹ * krpNormConstDoublePrime d * (Real.log (2 / δ)) ^ d)
      (ε⁻¹ ^ 2 * (krpNormConstPrime d) ^ 2 * (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ)) :
    1 ≤ ℓ ∧
      krpNormConstRawPrime d * Real.sqrt (Real.log (2 / δ) / (ℓ : ℝ)) +
        krpNormConstDoublePrime d * (Real.log (2 / δ)) ^ d / (ℓ : ℝ) ≤ ε := by
  have hlog_gt : (1 / 2 : ℝ) < Real.log (2 / δ) := half_lt_log_two_div_of_le_one hδ0 hδ1
  have hlog_pos : 0 < Real.log (2 / δ) := by linarith
  have hC1_pos : 0 < krpNormConstRawPrime d := krpNormConstRawPrime_pos hd
  have hC1p_pos : 0 < krpNormConstPrime d := krpNormConstPrime_pos hd
  have hC2_pos : 0 < krpNormConstDoublePrime d := krpNormConstDoublePrime_pos hd
  set β : ℝ := ε⁻¹ * krpNormConstDoublePrime d * (Real.log (2 / δ)) ^ d
  set γ : ℝ := ε⁻¹ * krpNormConstPrime d * Real.log (2 / δ)
  have hβ_pos : 0 < β := by positivity
  have hγ_pos : 0 < γ := by positivity
  have h4_pos : 0 < 4 * max β (γ ^ 2) := by positivity
  have hγ2_eq : γ ^ 2 = ε⁻¹ ^ 2 * (krpNormConstPrime d) ^ 2 * (Real.log (2 / δ)) ^ 2 := by
    dsimp [γ]; ring
  rw [← hγ2_eq] at hℓ_bd
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := h4_pos.trans_le hℓ_bd
  have hℓ_ge1 : 1 ≤ ℓ := by
    by_contra hlt
    have h0 : ℓ = 0 := by omega
    rw [h0, Nat.cast_zero] at hℓ_pos
    exact lt_irrefl 0 hℓ_pos
  have h4β : 4 * β ≤ (ℓ : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hℓ_bd
  have h4γ2 : 4 * γ ^ 2 ≤ (ℓ : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans hℓ_bd
  have h2γ_le : 2 * γ ≤ Real.sqrt (ℓ : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * γ)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hquad : β + γ * Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) := by
    have h1 : β ≤ (ℓ : ℝ) / 4 := by linarith
    have h2 : γ * Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right h2γ_le (Real.sqrt_nonneg (ℓ : ℝ))
      rw [Real.mul_self_sqrt hℓ_pos.le] at hmul
      linarith
    linarith
  have hsqrt_log : Real.sqrt (Real.log (2 / δ)) ≤ Real.sqrt 2 * Real.log (2 / δ) := by
    have h2l : (1 : ℝ) ≤ 2 * Real.log (2 / δ) := by linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * Real.log (2 / δ))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith
  have hterm1 : krpNormConstRawPrime d * Real.sqrt (Real.log (2 / δ) / (ℓ : ℝ)) ≤
      ε * (γ / Real.sqrt (ℓ : ℝ)) := by
    have hle : krpNormConstRawPrime d * Real.sqrt (Real.log (2 / δ)) ≤ ε * γ := by
      dsimp [γ]
      have h1 : ε * (ε⁻¹ * krpNormConstPrime d * Real.log (2 / δ)) =
          (Real.sqrt 2 * krpNormConstRawPrime d) * Real.log (2 / δ) := by
        rw [krpNormConstPrime_def]
        field_simp [hε.ne']
      rw [h1]
      calc krpNormConstRawPrime d * Real.sqrt (Real.log (2 / δ))
          ≤ krpNormConstRawPrime d * (Real.sqrt 2 * Real.log (2 / δ)) :=
            mul_le_mul_of_nonneg_left hsqrt_log hC1_pos.le
        _ = (Real.sqrt 2 * krpNormConstRawPrime d) * Real.log (2 / δ) := by ring
    rw [Real.sqrt_div hlog_pos.le, mul_div_assoc', mul_div_assoc']
    exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
  have hterm2 : krpNormConstDoublePrime d * (Real.log (2 / δ)) ^ d / (ℓ : ℝ) =
      ε * (β / (ℓ : ℝ)) := by
    dsimp [β]
    field_simp [hε.ne', hℓ_pos.ne']
  have hsum_le1 : γ / Real.sqrt (ℓ : ℝ) + β / (ℓ : ℝ) ≤ 1 := by
    have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ_pos
    have hmul_div : (γ * Real.sqrt (ℓ : ℝ)) / (ℓ : ℝ) = γ / Real.sqrt (ℓ : ℝ) := by
      rw [div_eq_div_iff hℓ_pos.ne' hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt hℓ_pos.le]
    calc γ / Real.sqrt (ℓ : ℝ) + β / (ℓ : ℝ)
        = (γ * Real.sqrt (ℓ : ℝ)) / (ℓ : ℝ) + β / (ℓ : ℝ) := by rw [hmul_div]
      _ = (γ * Real.sqrt (ℓ : ℝ) + β) / (ℓ : ℝ) := by rw [add_div]
      _ ≤ (ℓ : ℝ) / (ℓ : ℝ) := div_le_div_of_nonneg_right (by linarith) hℓ_pos.le
      _ = 1 := div_self hℓ_pos.ne'
  refine ⟨hℓ_ge1, ?_⟩
  calc krpNormConstRawPrime d * Real.sqrt (Real.log (2 / δ) / (ℓ : ℝ)) +
        krpNormConstDoublePrime d * (Real.log (2 / δ)) ^ d / (ℓ : ℝ)
      ≤ ε * (γ / Real.sqrt (ℓ : ℝ)) + ε * (β / (ℓ : ℝ)) := add_le_add hterm1 hterm2.le
    _ = ε * (γ / Real.sqrt (ℓ : ℝ) + β / (ℓ : ℝ)) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hsum_le1 hε.le
    _ = ε := mul_one ε

/-- **Theorem 3.4 (`main.tex:410-415`)**:
for any mode count `d ≥ 1` (generalizing `d > 1`), dimensions `n`, row index type `[Fintype m]`,
matrix `A : Matrix m ((k : Fin d) → Fin (n k)) ℝ`, tolerance `ε > 0`, failure probability
`0 < δ ≤ 1`, and sample size `ℓ` satisfying
`4 * max (ε⁻¹ * krpNormConstDoublePrime d * log(2/δ)^d)`
`  (ε⁻¹^2 * krpNormConstPrime d^2 * log(2/δ)^2) ≤ ℓ`,
the scaled KRP sketch satisfies
`|(1/ℓ) ‖A * krpSketchMatrix ω‖_F^2 - ‖A‖_F^2| ≤ ε ‖A‖_F^2` with probability at least `1 - δ`. -/
theorem thm_frobenius_preservation {d ℓ : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ} {m : Type*} [Fintype m]
    (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hℓ : 4 * max (ε⁻¹ * krpNormConstDoublePrime d * (Real.log (2 / δ)) ^ d)
      (ε⁻¹ ^ 2 * (krpNormConstPrime d) ^ 2 * (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ)) :
    1 - δ ≤ (krpGaussianMeasure n ℓ).real {ω |
      |(1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 - ‖A‖ ^ 2| ≤ ε * ‖A‖ ^ 2} := by
  let μ := krpGaussianMeasure n ℓ
  obtain ⟨hℓ_ge1, hthresh⟩ := krp_quad_sample_bound hd hε hδ0 hδ1 hℓ
  set t : ℝ := Real.log (2 / δ)
  have ht_pos : 0 < t := (half_lt_log_two_div_of_le_one hδ0 hδ1).trans_le' (by norm_num)
  have htail := krp_frobenius_tail_gt_le hd hℓ_ge1 A ht_pos.le
  have hexp : 2 * Real.exp (-t) = δ := by
    dsimp [t]
    rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ0), inv_div,
      mul_div_cancel₀ _ two_ne_zero]
  rw [hexp] at htail
  let E_good : Set (KRPSampleSpace n ℓ) :=
    {ω | |(1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 - ‖A‖ ^ 2| ≤ ε * ‖A‖ ^ 2}
  let E_bad : Set (KRPSampleSpace n ℓ) :=
    {ω | (krpNormConstRawPrime d * Real.sqrt (t / (ℓ : ℝ)) +
      krpNormConstDoublePrime d * t ^ d / (ℓ : ℝ)) * ‖A‖ ^ 2 <
      |(1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 - ‖A‖ ^ 2|}
  have hcompl_sub : E_goodᶜ ⊆ E_bad := fun ω hω ↦ by
    simp only [E_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    exact (mul_le_mul_of_nonneg_right hthresh (sq_nonneg _)).trans_lt hω
  have hgood_meas : MeasurableSet E_good := by
    have hfn : (fun ω : KRPSampleSpace n ℓ ↦
        |(1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 - ‖A‖ ^ 2|) =
        fun ω ↦ |(1 / (ℓ : ℝ)) * (∑ i : Fin ℓ, ∑ j : m,
          (∑ idx : ((k : Fin d) → Fin (n k)),
            A j idx * ∏ k : Fin d, ω i k (idx k)) ^ 2) - ‖A‖ ^ 2| := by
      ext ω
      rw [krpSketchMatrix_def, frobenius_norm_sq_mul_piKhatriRao]
      rfl
    have hm : Measurable (fun ω : KRPSampleSpace n ℓ ↦
        |(1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 - ‖A‖ ^ 2|) := by
      rw [hfn]
      refine continuous_abs.measurable.comp ((measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦
            (measurable_rowInner_sq (A j)).comp (measurable_krpEval n ℓ i))).sub_const _)
    exact hm measurableSet_Iic
  have hcompl_le : μ.real E_goodᶜ ≤ δ :=
    (measureReal_mono hcompl_sub (measure_ne_top μ _)).trans htail
  have hcompl_eq : μ.real E_goodᶜ = 1 - μ.real E_good := by
    rw [measureReal_compl hgood_meas, probReal_univ]
  linarith

/-- Reindexed **Theorem 3.4** for any matrix `A : Matrix m N_idx ℝ` and equivalence
`e : N_idx ≃ ((k : Fin d) → Fin (n k))`. -/
theorem thm_frobenius_preservation_reindex {d ℓ : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    {m N_idx : Type*} [Fintype m] [Fintype N_idx]
    (e : N_idx ≃ ((k : Fin d) → Fin (n k))) (A : Matrix m N_idx ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hℓ : 4 * max (ε⁻¹ * krpNormConstDoublePrime d * (Real.log (2 / δ)) ^ d)
      (ε⁻¹ ^ 2 * (krpNormConstPrime d) ^ 2 * (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ)) :
    1 - δ ≤ (krpGaussianMeasure n ℓ).real {ω |
      |(1 / (ℓ : ℝ)) * ‖A * krpSketchMatrixReindex e ω‖ ^ 2 - ‖A‖ ^ 2| ≤ ε * ‖A‖ ^ 2} := by
  simpa only [mul_krpSketchMatrixReindex_eq e A, frobenius_norm_sq_submatrix_right] using
    thm_frobenius_preservation hd (A.submatrix id e.symm) hε hδ0 hδ1 hℓ

end Theorem34

/-! ### 4. Corollary 3.5 (Order-of-magnitude Frobenius norm preservation) -/

section Corollary35

/-- **Corollary 3.5 (`main.tex:458-467`)**:
for any `d ≥ 1`, `ζ > 1`, `0 < δ ≤ 1`, and sample size `ℓ` satisfying
`4 * max (krpNormConstDoublePrime d * (ζ / (ζ - 1)) * log(2/δ)^d)`
`  ((ζ / (ζ - 1))^2 * krpNormConstPrime d^2 * log(2/δ)^2) ≤ ℓ`,
with probability at least `1 - δ`,
`(1 / ζ) * ‖A‖_F^2 ≤ (1 / ℓ) * ‖A * krpSketchMatrix ω‖_F^2 ≤ ζ * ‖A‖_F^2`. -/
theorem cor_frobenius_norm_preservation {d ℓ : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ} {m : Type*}
    [Fintype m] (A : Matrix m ((k : Fin d) → Fin (n k)) ℝ) {ζ δ : ℝ} (hζ : 1 < ζ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hℓ : 4 * max (krpNormConstDoublePrime d * (ζ / (ζ - 1)) * (Real.log (2 / δ)) ^ d)
      ((ζ / (ζ - 1)) ^ 2 * (krpNormConstPrime d) ^ 2 * (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ)) :
    1 - δ ≤ (krpGaussianMeasure n ℓ).real {ω |
      (1 / ζ) * ‖A‖ ^ 2 ≤ (1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 ∧
        (1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2 ≤ ζ * ‖A‖ ^ 2} := by
  set ε : ℝ := (ζ - 1) / ζ
  have hζ_pos : 0 < ζ := zero_lt_one.trans hζ
  have hζ1_pos : 0 < ζ - 1 := sub_pos.mpr hζ
  have hε_pos : 0 < ε := div_pos hζ1_pos hζ_pos
  have hε_inv : ε⁻¹ = ζ / (ζ - 1) := by dsimp [ε]; rw [inv_div]
  have hε_lt1 : ε < 1 := by
    rw [div_lt_one hζ_pos]
    linarith
  have hone_sub : 1 - ε = 1 / ζ := by
    dsimp [ε]
    field_simp [hζ_pos.ne']
    ring
  have hone_add_le : 1 + ε ≤ ζ := by
    have hmul : (1 + ε) * (1 - ε) = 1 - ε ^ 2 := by ring
    have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε_lt1
    have hle1 : (1 + ε) * (1 - ε) ≤ 1 := by
      rw [hmul]
      linarith [sq_nonneg ε]
    have hdiv := (le_div_iff₀ h1m_pos).mpr hle1
    rw [hone_sub, one_div_one_div] at hdiv
    exact hdiv
  have hℓ' : 4 * max (ε⁻¹ * krpNormConstDoublePrime d * (Real.log (2 / δ)) ^ d)
      (ε⁻¹ ^ 2 * (krpNormConstPrime d) ^ 2 * (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ) := by
    rw [hε_inv]
    simpa only [mul_comm (ζ / (ζ - 1)) (krpNormConstDoublePrime d)] using hℓ
  have hthm := thm_frobenius_preservation hd A hε_pos hδ0 hδ1 hℓ'
  refine hthm.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq, abs_le] at hω ⊢
  constructor
  · rw [← hone_sub]
    linarith [hω.1]
  · calc (1 / (ℓ : ℝ)) * ‖A * krpSketchMatrix ω‖ ^ 2
        ≤ (1 + ε) * ‖A‖ ^ 2 := by linarith [hω.2]
      _ ≤ ζ * ‖A‖ ^ 2 := mul_le_mul_of_nonneg_right hone_add_le (sq_nonneg _)

/-- Reindexed **Corollary 3.5** for any matrix `A : Matrix m N_idx ℝ` and equivalence
`e : N_idx ≃ ((k : Fin d) → Fin (n k))`. -/
theorem cor_frobenius_norm_preservation_reindex {d ℓ : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    {m N_idx : Type*} [Fintype m] [Fintype N_idx]
    (e : N_idx ≃ ((k : Fin d) → Fin (n k))) (A : Matrix m N_idx ℝ)
    {ζ δ : ℝ} (hζ : 1 < ζ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hℓ : 4 * max (krpNormConstDoublePrime d * (ζ / (ζ - 1)) * (Real.log (2 / δ)) ^ d)
      ((ζ / (ζ - 1)) ^ 2 * (krpNormConstPrime d) ^ 2 * (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ)) :
    1 - δ ≤ (krpGaussianMeasure n ℓ).real {ω |
      (1 / ζ) * ‖A‖ ^ 2 ≤ (1 / (ℓ : ℝ)) * ‖A * krpSketchMatrixReindex e ω‖ ^ 2 ∧
        (1 / (ℓ : ℝ)) * ‖A * krpSketchMatrixReindex e ω‖ ^ 2 ≤ ζ * ‖A‖ ^ 2} := by
  simpa only [mul_krpSketchMatrixReindex_eq e A, frobenius_norm_sq_submatrix_right] using
    cor_frobenius_norm_preservation hd (A.submatrix id e.symm) hζ hδ0 hδ1 hℓ

end Corollary35

/-! ### 5. Remark 3.1, mode-`k` residual estimation, and concrete `d = 3` non-vacuity witness -/

section ResidualErrorAndWitness

/-- Suffix mode dimensions `Fin (d - k) → ℕ` matching `Matrix.TTSuffixIdx n k` definitionally. -/
@[nolint defsWithUnderscore]
abbrev ttSuffixDims {d : ℕ} (n : Fin d → ℕ) (k : ℕ) : Fin (d - k) → ℕ :=
  fun j ↦ n ⟨k + j.1, by omega⟩

theorem ttSuffixDims_def {d : ℕ} (n : Fin d → ℕ) (k : ℕ) :
    ttSuffixDims n k = fun j : Fin (d - k) ↦ n ⟨k + j.1, by omega⟩ := by rfl

private lemma frobenius_norm_submatrix_left_local {α α' β : Type*} [Fintype α] [Fintype α']
    [Fintype β] (e : α' ≃ α) (A : Matrix α β ℝ) : ‖A.submatrix e id‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp_rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, submatrix_apply, id_eq]
    exact e.sum_comp fun i ↦ ∑ j, A i j * A i j)

/-- Exact Frobenius-norm identity for the mode-1 TT unfolding `V(X_1) * H(X_{2:d})`
(`main.tex:383`): `‖coreVertUnfold T 0 _ * suffixHorizUnfold T 1 _‖_F = frobeniusNorm T.eval`. -/
theorem frobenius_norm_coreVertUnfold_zero_mul_suffixHorizUnfold {d : ℕ} (hd : 2 ≤ d)
    {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (T : TTDecomposition d n r ℝ) :
    ‖coreVertUnfold T 0 (by omega) * suffixHorizUnfold T 1 (by omega)‖ =
      frobeniusNorm T.eval := by
  have hP0 : (prefixVertUnfold T 0 (Nat.zero_le d)).IsOrthonormalCols :=
    isOrthonormalCols_prefixVertUnfold hr0 T 0 (Nat.zero_le d) fun _ hj ↦ by omega
  rw [← frobeniusNorm_ttUnfold_eval T 1 (by omega),
    ttUnfold_eval_eq_multi_factors T 0 (by omega), frobenius_norm_submatrix_left_local,
    Matrix.mul_assoc, hP0.one_kronecker.frobenius_norm_mul_left]

private lemma tt_mode1_mul_krpSketchMatrix {d ℓ : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} (T : TTDecomposition d n r ℝ)
    (ω : KRPSampleSpace (ttSuffixDims n 1) ℓ) :
    coreVertUnfold T 0 (by omega) * (suffixHorizUnfold T 1 (by omega) * krpSketchMatrix ω) =
      (coreVertUnfold T 0 (by omega) * suffixHorizUnfold T 1 (by omega)) * krpSketchMatrix ω :=
  (Matrix.mul_assoc _ _ _).symm

/-- **Remark 3.1 unbiasedness (Equation (3.7), `main.tex:378-386`)**:
`(1 / ℓ) * ‖V(X_1) * (H(X_{2:d}) * Ω)‖_F^2` is an unbiased estimator of `‖X‖_F^2` when
`d ≥ 2` and `r 0 = 1`. -/
theorem rem_input_norm_sq_unbiased {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (T : TTDecomposition d n r ℝ) :
    ∫ ω : KRPSampleSpace (ttSuffixDims n 1) ℓ,
        (1 / (ℓ : ℝ)) *
          ‖coreVertUnfold T 0 (by omega) *
            (suffixHorizUnfold T 1 (by omega) * krpSketchMatrix ω)‖ ^ 2
        ∂(krpGaussianMeasure (ttSuffixDims n 1) ℓ) =
      frobeniusNorm T.eval ^ 2 := by
  simp_rw [tt_mode1_mul_krpSketchMatrix hd T]
  rw [krp_frobenius_sq_unbiased hℓ,
    frobenius_norm_coreVertUnfold_zero_mul_suffixHorizUnfold hd hr0 T]

/-- **Remark 3.1 relative preservation (Equation (3.7), `main.tex:378-386`)**: for `2 ≤ d`,
`r 0 = 1`, `0 < ε`, `0 < δ ≤ 1`, and `ℓ` satisfying the `(d - 1)`-mode Theorem 3.4 threshold, the
mode-1 KRP sketch estimates `‖T.eval‖_F^2` within factor `1 ± ε` with probability `≥ 1 - δ`. -/
theorem rem_input_norm_preservation {d ℓ : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (T : TTDecomposition d n r ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hℓ : 4 * max (ε⁻¹ * krpNormConstDoublePrime (d - 1) * (Real.log (2 / δ)) ^ (d - 1))
      (ε⁻¹ ^ 2 * (krpNormConstPrime (d - 1)) ^ 2 * (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ)) :
    1 - δ ≤ (krpGaussianMeasure (ttSuffixDims n 1) ℓ).real {ω |
      |(1 / (ℓ : ℝ)) *
          ‖coreVertUnfold T 0 (by omega) *
            (suffixHorizUnfold T 1 (by omega) * krpSketchMatrix ω)‖ ^ 2 -
          frobeniusNorm T.eval ^ 2| ≤
        ε * frobeniusNorm T.eval ^ 2} := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hfn := frobenius_norm_coreVertUnfold_zero_mul_suffixHorizUnfold hd hr0 T
  simpa only [tt_mode1_mul_krpSketchMatrix hd T, ← hfn] using thm_frobenius_preservation hd1
    (coreVertUnfold T 0 (by omega) * suffixHorizUnfold T 1 (by omega)) hε hδ0 hδ1 hℓ

/-- **Remark 3.1 order-of-magnitude preservation**: Corollary 3.5 applied to the mode-1 input
norm estimator (Equation (3.7), `main.tex:378-386`) with KRP order `d - 1`. -/
theorem rem_input_norm_order_preservation {d ℓ : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (T : TTDecomposition d n r ℝ) {ζ δ : ℝ} (hζ : 1 < ζ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hℓ : 4 * max (krpNormConstDoublePrime (d - 1) * (ζ / (ζ - 1)) * (Real.log (2 / δ)) ^ (d - 1))
      ((ζ / (ζ - 1)) ^ 2 * (krpNormConstPrime (d - 1)) ^ 2 * (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ)) :
    1 - δ ≤ (krpGaussianMeasure (ttSuffixDims n 1) ℓ).real {ω |
      (1 / ζ) * frobeniusNorm T.eval ^ 2 ≤
        (1 / (ℓ : ℝ)) *
          ‖coreVertUnfold T 0 (by omega) *
            (suffixHorizUnfold T 1 (by omega) * krpSketchMatrix ω)‖ ^ 2 ∧
      (1 / (ℓ : ℝ)) *
          ‖coreVertUnfold T 0 (by omega) *
            (suffixHorizUnfold T 1 (by omega) * krpSketchMatrix ω)‖ ^ 2 ≤
        ζ * frobeniusNorm T.eval ^ 2} := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hfn := frobenius_norm_coreVertUnfold_zero_mul_suffixHorizUnfold hd hr0 T
  simpa only [tt_mode1_mul_krpSketchMatrix hd T, ← hfn] using cor_frobenius_norm_preservation hd1
    (coreVertUnfold T 0 (by omega) * suffixHorizUnfold T 1 (by omega)) hζ hδ0 hδ1 hℓ

/-- Mode-`k` adaptive residual matrix `A_k = (1 - Q_k * Q_kᵀ) * (Z * H(X_{k+1:d}))` from
`main.tex:485`. -/
@[nolint defsWithUnderscore]
def modeResidualMat {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} (T : TTDecomposition d n r ℝ)
    (k : ℕ) (hk : k + 1 < d) {m_row ρ : Type*} [Fintype m_row] [Fintype ρ]
    [DecidableEq m_row] (Q_k : Matrix m_row ρ ℝ)
    (Z : Matrix m_row (Fin (r ⟨k + 1, by omega⟩)) ℝ) :
    Matrix m_row (TTSuffixIdx n (k + 1)) ℝ :=
  (1 - Q_k * Q_kᵀ) * (Z * suffixHorizUnfold T (k + 1) hk.le)

theorem modeResidualMat_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d) {m_row ρ : Type*} [Fintype m_row]
    [Fintype ρ] [DecidableEq m_row] (Q_k : Matrix m_row ρ ℝ)
    (Z : Matrix m_row (Fin (r ⟨k + 1, by omega⟩)) ℝ) :
    modeResidualMat T k hk Q_k Z =
      (1 - Q_k * Q_kᵀ) * (Z * suffixHorizUnfold T (k + 1) hk.le) := by rfl

private lemma modeResidualMat_mul_krpSketchMatrix {d ℓ : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d)
    {m_row ρ : Type*} [Fintype m_row] [Fintype ρ] [DecidableEq m_row] (Q_k : Matrix m_row ρ ℝ)
    (Z : Matrix m_row (Fin (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) ℝ)
    (ω : KRPSampleSpace (ttSuffixDims n (k + 1)) ℓ) :
    ((1 - Q_k * Q_kᵀ) * Z) * (suffixHorizUnfold T (k + 1) hk.le * krpSketchMatrix ω) =
      modeResidualMat T k hk Q_k Z * krpSketchMatrix ω := by
  rw [modeResidualMat_def, Matrix.mul_assoc, ← Matrix.mul_assoc Z, ← Matrix.mul_assoc]

/-- **Mode-`k` residual norm unbiasedness (`main.tex:483-495`)**: the KRP residual sketch
`((1 - Q_k * Q_kᵀ) * Z) * (H(X_{k+1:d}) * Ω^(k))` gives an unbiased estimator of
`‖modeResidualMat T k hk Q_k Z‖_F^2`. -/
theorem mode_residual_norm_sq_unbiased {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d)
    {m_row ρ : Type*} [Fintype m_row] [Fintype ρ] [DecidableEq m_row]
    (Q_k : Matrix m_row ρ ℝ) (Z : Matrix m_row (Fin (r ⟨k + 1, by omega⟩)) ℝ) :
    ∫ ω : KRPSampleSpace (ttSuffixDims n (k + 1)) ℓ,
        (1 / (ℓ : ℝ)) *
          ‖((1 - Q_k * Q_kᵀ) * Z) *
            (suffixHorizUnfold T (k + 1) hk.le * krpSketchMatrix ω)‖ ^ 2
        ∂(krpGaussianMeasure (ttSuffixDims n (k + 1)) ℓ) =
      ‖modeResidualMat T k hk Q_k Z‖ ^ 2 := by
  simp_rw [modeResidualMat_mul_krpSketchMatrix T k hk Q_k Z]
  exact krp_frobenius_sq_unbiased hℓ (modeResidualMat T k hk Q_k Z)

/-- **Mode-`k` residual Frobenius error relative preservation (`main.tex:483-495`)**:
Theorem 3.4 applied to `modeResidualMat T k hk Q_k Z` with KRP order `d - (k + 1) ≥ 1`. -/
theorem mode_residual_frobenius_preservation {d ℓ : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d) {m_row ρ : Type*} [Fintype m_row]
    [Fintype ρ] [DecidableEq m_row] (Q_k : Matrix m_row ρ ℝ)
    (Z : Matrix m_row (Fin (r ⟨k + 1, by omega⟩)) ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hℓ : 4 * max (ε⁻¹ * krpNormConstDoublePrime (d - (k + 1)) *
        (Real.log (2 / δ)) ^ (d - (k + 1)))
      (ε⁻¹ ^ 2 * (krpNormConstPrime (d - (k + 1))) ^ 2 * (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ)) :
    1 - δ ≤ (krpGaussianMeasure (ttSuffixDims n (k + 1)) ℓ).real {ω |
      |(1 / (ℓ : ℝ)) *
          ‖((1 - Q_k * Q_kᵀ) * Z) *
            (suffixHorizUnfold T (k + 1) hk.le * krpSketchMatrix ω)‖ ^ 2 -
          ‖modeResidualMat T k hk Q_k Z‖ ^ 2| ≤
        ε * ‖modeResidualMat T k hk Q_k Z‖ ^ 2} := by
  have hd_k : 1 ≤ d - (k + 1) := by omega
  simpa only [modeResidualMat_mul_krpSketchMatrix T k hk Q_k Z] using
    thm_frobenius_preservation hd_k (modeResidualMat T k hk Q_k Z) hε hδ0 hδ1 hℓ

/-- **Mode-`k` residual Frobenius error order-of-magnitude preservation (`main.tex:483-495`)**:
Corollary 3.5 applied to `modeResidualMat T k hk Q_k Z` with KRP order `d - (k + 1) ≥ 1`. -/
theorem mode_residual_frobenius_norm_preservation {d ℓ : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d) {m_row ρ : Type*} [Fintype m_row]
    [Fintype ρ] [DecidableEq m_row] (Q_k : Matrix m_row ρ ℝ)
    (Z : Matrix m_row (Fin (r ⟨k + 1, by omega⟩)) ℝ) {ζ δ : ℝ} (hζ : 1 < ζ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hℓ : 4 * max (krpNormConstDoublePrime (d - (k + 1)) * (ζ / (ζ - 1)) *
        (Real.log (2 / δ)) ^ (d - (k + 1)))
      ((ζ / (ζ - 1)) ^ 2 * (krpNormConstPrime (d - (k + 1))) ^ 2 *
        (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ)) :
    1 - δ ≤ (krpGaussianMeasure (ttSuffixDims n (k + 1)) ℓ).real {ω |
      (1 / ζ) * ‖modeResidualMat T k hk Q_k Z‖ ^ 2 ≤
        (1 / (ℓ : ℝ)) *
          ‖((1 - Q_k * Q_kᵀ) * Z) *
            (suffixHorizUnfold T (k + 1) hk.le * krpSketchMatrix ω)‖ ^ 2 ∧
      (1 / (ℓ : ℝ)) *
          ‖((1 - Q_k * Q_kᵀ) * Z) *
            (suffixHorizUnfold T (k + 1) hk.le * krpSketchMatrix ω)‖ ^ 2 ≤
        ζ * ‖modeResidualMat T k hk Q_k Z‖ ^ 2} := by
  have hd_k : 1 ≤ d - (k + 1) := by omega
  simpa only [modeResidualMat_mul_krpSketchMatrix T k hk Q_k Z] using
    cor_frobenius_norm_preservation hd_k (modeResidualMat T k hk Q_k Z) hζ hδ0 hδ1 hℓ

/-- **Intended-domain non-vacuity witness**: on the nonzero `d = 3`, `2 × 2 × 2` constant-`1`
outer-product TT tensor `T` with `ε = 1 / 2`, `ζ = 2`, `δ = 1 / 4`, there exists an explicit sample
size `ℓ ≥ 1` satisfying Theorem 3.4, Corollary 3.5, and Remark 3.1 simultaneously with
`0 < frobeniusNorm T.eval`. -/
theorem krp_frobenius_tt_fin_three_witness :
    let n : Fin 3 → ℕ := fun _ ↦ 2
    let T := TTDecomposition.ofOuterProd (fun (_ : Fin 3) (_ : Fin 2) ↦ (1 : ℝ))
    let ε : ℝ := 1 / 2
    let ζ : ℝ := 2
    let δ : ℝ := 1 / 4
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ 0 < frobeniusNorm T.eval ∧
      (1 - δ ≤ (krpGaussianMeasure n ℓ).real {ω |
        |(1 / (ℓ : ℝ)) * ‖ttUnfold 0 (Nat.zero_le 3) T.eval * krpSketchMatrix ω‖ ^ 2 -
            ‖ttUnfold 0 (Nat.zero_le 3) T.eval‖ ^ 2| ≤
          ε * ‖ttUnfold 0 (Nat.zero_le 3) T.eval‖ ^ 2}) ∧
      (1 - δ ≤ (krpGaussianMeasure n ℓ).real {ω |
        (1 / ζ) * ‖ttUnfold 0 (Nat.zero_le 3) T.eval‖ ^ 2 ≤
          (1 / (ℓ : ℝ)) * ‖ttUnfold 0 (Nat.zero_le 3) T.eval * krpSketchMatrix ω‖ ^ 2 ∧
        (1 / (ℓ : ℝ)) * ‖ttUnfold 0 (Nat.zero_le 3) T.eval * krpSketchMatrix ω‖ ^ 2 ≤
          ζ * ‖ttUnfold 0 (Nat.zero_le 3) T.eval‖ ^ 2}) ∧
      (1 - δ ≤ (krpGaussianMeasure (ttSuffixDims n 1) ℓ).real {ω |
        |(1 / (ℓ : ℝ)) *
            ‖coreVertUnfold T 0 (by decide) *
              (suffixHorizUnfold T 1 (by decide) * krpSketchMatrix ω)‖ ^ 2 -
            frobeniusNorm T.eval ^ 2| ≤
          ε * frobeniusNorm T.eval ^ 2}) ∧
      (1 - δ ≤ (krpGaussianMeasure (ttSuffixDims n 1) ℓ).real {ω |
        (1 / ζ) * frobeniusNorm T.eval ^ 2 ≤
          (1 / (ℓ : ℝ)) *
            ‖coreVertUnfold T 0 (by decide) *
              (suffixHorizUnfold T 1 (by decide) * krpSketchMatrix ω)‖ ^ 2 ∧
        (1 / (ℓ : ℝ)) *
            ‖coreVertUnfold T 0 (by decide) *
              (suffixHorizUnfold T 1 (by decide) * krpSketchMatrix ω)‖ ^ 2 ≤
          ζ * frobeniusNorm T.eval ^ 2}) := by
  intro n T ε ζ δ
  have hε : 0 < ε := by norm_num [ε]
  have hζ : 1 < ζ := by norm_num [ζ]
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ1 : δ ≤ 1 := by norm_num [δ]
  let b3 : ℝ := 4 * max (ε⁻¹ * krpNormConstDoublePrime 3 * (Real.log (2 / δ)) ^ 3)
    (ε⁻¹ ^ 2 * (krpNormConstPrime 3) ^ 2 * (Real.log (2 / δ)) ^ 2)
  let b2 : ℝ := 4 * max (ε⁻¹ * krpNormConstDoublePrime 2 * (Real.log (2 / δ)) ^ 2)
    (ε⁻¹ ^ 2 * (krpNormConstPrime 2) ^ 2 * (Real.log (2 / δ)) ^ 2)
  let ℓ : ℕ := max 1 (Nat.ceil (max b3 b2))
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hb3_le : b3 ≤ (ℓ : ℝ) := (le_max_left b3 b2).trans
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
  have hb2_le : b2 ≤ (ℓ : ℝ) := (le_max_right b3 b2).trans
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
  have hζ_inv : ζ / (ζ - 1) = ε⁻¹ := by norm_num [ζ, ε]
  have hb3_cor : 4 * max (krpNormConstDoublePrime 3 * (ζ / (ζ - 1)) * (Real.log (2 / δ)) ^ 3)
      ((ζ / (ζ - 1)) ^ 2 * (krpNormConstPrime 3) ^ 2 * (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ) := by
    rw [hζ_inv]
    simpa only [b3, mul_comm ε⁻¹ (krpNormConstDoublePrime 3)] using hb3_le
  have hb2_cor : 4 * max (krpNormConstDoublePrime 2 * (ζ / (ζ - 1)) * (Real.log (2 / δ)) ^ 2)
      ((ζ / (ζ - 1)) ^ 2 * (krpNormConstPrime 2) ^ 2 * (Real.log (2 / δ)) ^ 2) ≤ (ℓ : ℝ) := by
    rw [hζ_inv]
    simpa only [b2, mul_comm ε⁻¹ (krpNormConstDoublePrime 2)] using hb2_le
  have hnorm_pos : 0 < frobeniusNorm T.eval := by
    have hsq : frobeniusNorm T.eval ^ 2 = ∑ I : Fin 3 → Fin 2, (T.eval I) ^ 2 := by
      rw [← frobeniusNorm_ttUnfold 0 (Nat.zero_le 3) T.eval, ← real_inner_self_eq_norm_sq,
        frobenius_real_inner_eq_sum_mul]
      simp_rw [ttUnfold_apply, ← sq]
      rw [← Fintype.sum_prod_type (f := fun p : TTPrefixIdx n 0 (Nat.zero_le 3) × TTSuffixIdx n 0 ↦
        T.eval ((ttSplitEquiv n 0 (Nat.zero_le 3)).symm p) ^ 2)]
      simpa using ((ttSplitEquiv n 0 (Nat.zero_le 3)).symm.sum_comp (fun I ↦ (T.eval I) ^ 2))
    have hval : ∀ I : Fin 3 → Fin 2, T.eval I = 1 := fun I ↦ by
      simp [T, TTDecomposition.eval_ofOuterProd]
    have hsum : ∑ I : Fin 3 → Fin 2, (T.eval I) ^ 2 = 8 := by
      simp_rw [hval]
      norm_num
    have hpos : 0 < frobeniusNorm T.eval ^ 2 := by rw [hsq, hsum]; norm_num
    nlinarith [show (0 : ℝ) ≤ frobeniusNorm T.eval from by
      rw [← frobeniusNorm_ttUnfold 0 (Nat.zero_le 3) T.eval]; exact norm_nonneg _]
  let e0 : TTSuffixIdx n 0 ≃ ((k : Fin 3) → Fin (n k)) :=
    { toFun := fun I₂ k ↦ I₂ ⟨k.1, by omega⟩
      invFun := fun f j ↦ f ⟨j.1, by omega⟩
      left_inv := fun I₂ ↦ funext fun j ↦ by simp
      right_inv := fun f ↦ funext fun k ↦ by simp }
  have hkrp0 : (krpSketchMatrixReindex e0 (n := n) (ℓ := ℓ)) = krpSketchMatrix := by
    ext ω I₂ i
    simp [krpSketchMatrixReindex_apply, krpSketchMatrix_apply, e0]
  refine ⟨ℓ, hℓ1, hnorm_pos, ?_, ?_,
    rem_input_norm_preservation (by decide) rfl T hε hδ0 hδ1 hb2_le,
    rem_input_norm_order_preservation (by decide) rfl T hζ hδ0 hδ1 hb2_cor⟩
  · have h3 := thm_frobenius_preservation_reindex (by decide) e0
      (ttUnfold 0 (Nat.zero_le 3) T.eval) hε hδ0 hδ1 hb3_le
    simpa only [hkrp0] using h3
  · have h3c := cor_frobenius_norm_preservation_reindex (by decide) e0
      (ttUnfold 0 (Nat.zero_le 3) T.eval) hζ hδ0 hδ1 hb3_cor
    simpa only [hkrp0] using h3c

end ResidualErrorAndWitness

end Papers.arxiv_2511_03598

