module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "A
   Sketch-and-Project Analysis of Subsampled Natural Gradient Algorithms", arXiv:2508.21022
   (v3), https://arxiv.org/abs/2508.21022v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2508_21022.Defs

/-!
# Sampling Laws, Parametric & LLQ Models, and Finite-Support Markov Trajectories

This module formalizes the probability sampling laws, parametric and linear least-quadratics
optimization problems, finite-support Markov iterate and trajectory distributions, and subspace
range invariance for `arXiv:2508.21022v3` under standard Lean axioms.

## Main declarations

1. **Squared volume sampling and uniform mini-batch laws**: `svsWeight`, `svsPartition`, `svsPMF`,
   `unifBatchPMF`, `integral_unifBatchPMF_transpose_batchSelect_mul_self`,
   `integral_unifBatchPMF_subMat_transpose_subVec`.
2. **Parametric optimization and linear least-quadratics**: `paramResidual`, `paramJacobian`,
   `gradient_comp_eq_transpose_paramJacobian`, `llqLoss`, `llqResidual`, `IsConsistentLLQ`,
   `llqOptParam`, `llqLoss_comp_eq_add_quad`, `isLeast_llqLoss_range_llqOptParam`,
   `eq_llqOptParam_of_mem_range_of_le`, `llqResidual_llqOptParam_eq_zero_of_isConsistentLLQ`.
3. **Finite-support Markov chains, joint trajectories, and range containment**:
   `integral_bind_toMeasure_of_support_finite`, `markovIterPMF`, `markovTrajPMF`,
   `sngParamStepPMF`, `sngParamIterPMF`, `sngParamTrajPMF`, `sngLinearIterPMF`,
   `sngStep_mem_range_transpose`, `mem_range_transpose_of_mem_support_sngLinearIterPMF`.

## Source correspondence

- `arXiv:2508.21022v3`, Problem 2.1, Section 3,
  Section 5, Appendix A, and Lemma E.1.
-/

public section

namespace Papers.arxiv_2508_21022

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Squared Volume Sampling, Uniform Batch Laws, and Unbiasedness -/

/-- Unnormalized squared volume sampling weight `det(J_S J_Sᵀ + λ I)`. -/
noncomputable def svsWeight {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (S : RowBatch m k) : ℝ :=
  (subMat S J * (subMat S J)ᵀ + lam • 1).det

/-- Definitional expansion of `svsWeight`. -/
theorem svsWeight_def {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (S : RowBatch m k) :
    svsWeight J lam S = (subMat S J * (subMat S J)ᵀ + lam • 1).det := by rfl

/-- Nonnegativity of `svsWeight` when `0 ≤ lam`. -/
theorem svsWeight_nonneg {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : RowBatch m k) :
    0 ≤ svsWeight J lam S := by
  have h1 : (subMat S J * (subMat S J)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self (subMat S J)ᵀ
  exact (h1.add (Matrix.PosSemidef.one.smul hlam)).det_nonneg

/-- Strict positivity of `svsWeight` when `0 < lam`. -/
theorem svsWeight_pos_of_lam_pos {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (S : RowBatch m k) :
    0 < svsWeight J lam S := by
  have h1 : (subMat S J * (subMat S J)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self (subMat S J)ᵀ
  exact ((Matrix.PosDef.one.smul hlam).posSemidef_add h1).det_pos

/-- Normalization constant `∑_{|S|=k} det(J_S J_Sᵀ + λ I)` for squared volume sampling. -/
noncomputable def svsPartition {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ) : ℝ :=
  ∑ S : RowBatch m k, svsWeight J lam S

/-- Definitional expansion of `svsPartition`. -/
theorem svsPartition_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ) :
    svsPartition J k lam = ∑ S : RowBatch m k, svsWeight J lam S := by rfl

/-- Strict positivity of `svsPartition` when `k ≤ m` and `0 < lam`. -/
theorem svsPartition_pos_of_lam_pos {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (hkm : k ≤ m)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < svsPartition J k lam := by
  obtain ⟨S₀⟩ := nonempty_rowBatch_iff.mpr hkm
  exact Finset.sum_pos (fun S _ ↦ svsWeight_pos_of_lam_pos J hlam S) ⟨S₀, Finset.mem_univ S₀⟩

/-- If `0 < svsPartition J k lam`, then `RowBatch m k` is nonempty and `k ≤ m`. -/
theorem le_of_svsPartition_pos {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ}
    (hpart : 0 < svsPartition J k lam) : k ≤ m := by
  rw [← nonempty_rowBatch_iff]
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hz : svsPartition J k lam = 0 := by
    rw [svsPartition_def]
    exact Finset.sum_eq_zero fun S _ ↦ isEmptyElim S
  linarith

/-- Normalization identity `∑ S, ENNReal.ofReal (svsWeight J lam S / svsPartition J k lam) = 1`. -/
theorem sum_ofReal_svsWeight_div {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    ∑ S ∈ (Finset.univ : Finset (RowBatch m k)),
        ENNReal.ofReal (svsWeight J lam S / svsPartition J k lam) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ ↦ div_nonneg (svsWeight_nonneg J hlam S) hpart.le,
    ← Finset.sum_div, ← svsPartition_def, div_self hpart.ne', ENNReal.ofReal_one]

/-- Squared volume sampling probability mass function `SVS(J, k, λ)` on `RowBatch m k`. -/
noncomputable def svsPMF {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) : PMF (RowBatch m k) :=
  PMF.ofFinset (fun S ↦ ENNReal.ofReal (svsWeight J lam S / svsPartition J k lam)) Finset.univ
    (sum_ofReal_svsWeight_div J hlam hpart) (fun S hS ↦ absurd (Finset.mem_univ S) hS)

/-- Definitional expansion of `svsPMF`. -/
theorem svsPMF_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    svsPMF J k lam hlam hpart =
      PMF.ofFinset (fun S ↦ ENNReal.ofReal (svsWeight J lam S / svsPartition J k lam)) Finset.univ
        (sum_ofReal_svsWeight_div J hlam hpart) (fun S hS ↦ absurd (Finset.mem_univ S) hS) := by rfl

@[simp]
theorem svsPMF_apply {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) (S : RowBatch m k) :
    svsPMF J k lam hlam hpart S = ENNReal.ofReal (svsWeight J lam S / svsPartition J k lam) := by
  rfl

/-- Real mass evaluation of `svsPMF`. -/
theorem toReal_svsPMF_apply {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) (S : RowBatch m k) :
    (svsPMF J k lam hlam hpart S).toReal = svsWeight J lam S / svsPartition J k lam := by
  rw [svsPMF_apply, ENNReal.toReal_ofReal (div_nonneg (svsWeight_nonneg J hlam S) hpart.le)]

/-- Normalization identity `∑ _ : RowBatch m k, (m.choose k : ℝ≥0∞)⁻¹ = 1` when `k ≤ m`. -/
theorem sum_inv_choose_rowBatch {m k : ℕ} (hkm : k ≤ m) :
    ∑ _ ∈ (Finset.univ : Finset (RowBatch m k)), (m.choose k : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, card_rowBatch, nsmul_eq_mul]
  have hpos : (m.choose k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  exact ENNReal.mul_inv_cancel hpos (ENNReal.natCast_ne_top _)

/-- Uniform probability mass function over all `k`-row mini-batches from `m` rows. -/
noncomputable def unifBatchPMF (m k : ℕ) (hkm : k ≤ m) : PMF (RowBatch m k) :=
  PMF.ofFinset (fun _ ↦ (m.choose k : ℝ≥0∞)⁻¹) Finset.univ
    (sum_inv_choose_rowBatch hkm) (fun S hS ↦ absurd (Finset.mem_univ S) hS)

/-- Definitional expansion of `unifBatchPMF`. -/
theorem unifBatchPMF_def (m k : ℕ) (hkm : k ≤ m) :
    unifBatchPMF m k hkm =
      PMF.ofFinset (fun _ ↦ (m.choose k : ℝ≥0∞)⁻¹) Finset.univ
        (sum_inv_choose_rowBatch hkm) (fun S hS ↦ absurd (Finset.mem_univ S) hS) := by rfl

@[simp]
theorem unifBatchPMF_apply {m k : ℕ} (hkm : k ≤ m) (S : RowBatch m k) :
    unifBatchPMF m k hkm S = (m.choose k : ℝ≥0∞)⁻¹ := by rfl

/-- Real mass evaluation of `unifBatchPMF`. -/
theorem toReal_unifBatchPMF_apply {m k : ℕ} (hkm : k ≤ m) (S : RowBatch m k) :
    (unifBatchPMF m k hkm S).toReal = 1 / (m.choose k : ℝ) := by
  rw [unifBatchPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Entrywise formula for the coordinate projector `I_Sᵀ I_S`. -/
theorem transpose_batchSelect_mul_self_apply {m k : ℕ} (S : RowBatch m k) (i j : Fin m) :
    ((batchSelect S)ᵀ * batchSelect S) i j = if i = j ∧ i ∈ S.rows then 1 else 0 := by
  rw [batchSelect_def, Matrix.transpose_rowSelect_mul_rowSelect_apply]
  have hmem : (∃ r : Fin k, batchEmb S r = i ∧ batchEmb S r = j) ↔ (i = j ∧ i ∈ S.rows) := by
    constructor
    · rintro ⟨r, rfl, rfl⟩
      exact ⟨rfl, batchEmb_mem_rows S r⟩
    · rintro ⟨rfl, hi⟩
      refine ⟨(S.rows.orderIsoOfFin S.card_eq).symm ⟨i, hi⟩, ?_, ?_⟩ <;>
        · rw [batchEmb_apply]
          exact congrArg Subtype.val
            (OrderIso.apply_symm_apply (S.rows.orderIsoOfFin S.card_eq) ⟨i, hi⟩)
  simp only [hmem]

private lemma card_rowBatch_mem {m k : ℕ} (hk1 : 1 ≤ k) (i : Fin m) :
    ((Finset.univ : Finset (RowBatch m k)).filter (fun S ↦ i ∈ S.rows)).card =
      (m - 1).choose (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
  change ((Finset.univ : Finset (RowBatch m (r + 1))).filter (fun S ↦ i ∈ S.rows)).card =
    (m - 1).choose r
  have hbij : ((Finset.univ : Finset (RowBatch m (r + 1))).filter (fun S ↦ i ∈ S.rows)).card =
      ((Finset.univ.erase i : Finset (Fin m)).powersetCard r).card := by
    refine Finset.card_bij (fun S _ ↦ S.rows.erase i) ?_ ?_ ?_
    · intro S hS
      have hi : i ∈ S.rows := (Finset.mem_filter.mp hS).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i (Finset.subset_univ _), ?_⟩
      rw [Finset.card_erase_of_mem hi, S.card_eq]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      have hi₁ : i ∈ S₁.rows := (Finset.mem_filter.mp hS₁).2
      have hi₂ : i ∈ S₂.rows := (Finset.mem_filter.mp hS₂).2
      ext x
      rw [← Finset.insert_erase hi₁, heq, Finset.insert_erase hi₂]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
      refine ⟨⟨insert i T, by rw [Finset.card_insert_of_notMem hiT, hTcard]⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩
      · exact Finset.erase_insert hiT
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

/-- Under uniform mini-batch sampling (`1 ≤ m`, `k ≤ m`), `E[I_Sᵀ I_S] = (k / m) • I`. -/
theorem integral_unifBatchPMF_transpose_batchSelect_mul_self {m k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m) :
    ∫ S, (batchSelect S)ᵀ * batchSelect S ∂(unifBatchPMF m k hkm).toMeasure =
      ((k : ℝ) / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [integral_rowBatch_eq_sum]
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp_rw [toReal_unifBatchPMF_apply, Matrix.smul_apply, smul_eq_mul,
    transpose_batchSelect_mul_self_apply]
  by_cases hij : i = j
  · subst hij
    simp only [true_and, ↓reduceIte, mul_one, ← Finset.mul_sum]
    have hsum : (∑ S : RowBatch m k, if i ∈ S.rows then (1 : ℝ) else 0) =
        (((Finset.univ : Finset (RowBatch m k)).filter (fun S ↦ i ∈ S.rows)).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hsum]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hempty : (Finset.univ : Finset (RowBatch m 0)).filter (fun S ↦ i ∈ S.rows) = ∅ := by
        ext S
        simp [Finset.card_eq_zero.mp S.card_eq]
      simp [hempty]
    · rw [card_rowBatch_mem hkpos i]
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hchoose : ((m' + 1 : ℕ) : ℝ) * (m'.choose r : ℝ) =
          ((m' + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m' r
      have hm_pos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
      have hc_pos : (0 : ℝ) < ((m' + 1).choose (r + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos hkm
      change 1 / ((m' + 1).choose (r + 1) : ℝ) * (m'.choose r : ℝ) =
        ((r + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)
      rw [one_div_mul_eq_div, div_eq_div_iff hc_pos.ne' hm_pos.ne']
      linarith
  · simp [hij]

/-- Unbiasedness up to scaling `k / m` of the subsampled gradient `J_Sᵀ r_S` under uniform sampling
(Appendix A). -/
theorem integral_unifBatchPMF_subMat_transpose_subVec {m n k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m)
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    ∫ S, (subMat S J)ᵀ.toEuclideanLin (subVec S r) ∂(unifBatchPMF m k hkm).toMeasure =
      ((k : ℝ) / (m : ℝ)) • Jᵀ.toEuclideanLin r := by
  have hmat : ∫ S, Jᵀ * ((batchSelect S)ᵀ * batchSelect S) ∂(unifBatchPMF m k hkm).toMeasure =
      ((k : ℝ) / (m : ℝ)) • Jᵀ := by
    rw [integral_rowBatch_eq_sum]
    simp_rw [← Matrix.mul_smul Jᵀ]
    rw [← Matrix.mul_sum, ← integral_rowBatch_eq_sum,
      integral_unifBatchPMF_transpose_batchSelect_mul_self hm hkm, Matrix.mul_smul, Matrix.mul_one]
  calc ∫ S, (subMat S J)ᵀ.toEuclideanLin (subVec S r) ∂(unifBatchPMF m k hkm).toMeasure
      = ∑ S : RowBatch m k, (unifBatchPMF m k hkm S).toReal •
          (Jᵀ * ((batchSelect S)ᵀ * batchSelect S)).toEuclideanLin r := by
        rw [integral_rowBatch_eq_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        congr 1
        rw [subMat_def, subVec_def, Matrix.transpose_mul, ← LinearMap.comp_apply,
          ← Matrix.toLpLin_mul_same, Matrix.mul_assoc]
    _ = (∫ S, Jᵀ * ((batchSelect S)ᵀ * batchSelect S)
          ∂(unifBatchPMF m k hkm).toMeasure).toEuclideanLin r := by
        rw [integral_rowBatch_eq_sum, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply]
    _ = ((k : ℝ) / (m : ℝ)) • Jᵀ.toEuclideanLin r := by
        rw [hmat, map_smul, LinearMap.smul_apply]

/-! ### 2. Parametric Optimization and Linear Least-Quadratics -/

/-- Function-space residual `r(θ) = ∇_v L(v(θ))` for parametric optimization `min_θ L(v(θ))`. -/
noncomputable def paramResidual {m n : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  gradient L (v θ)

/-- Definitional expansion of `paramResidual`. -/
theorem paramResidual_def {m n : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    paramResidual L v θ = gradient L (v θ) := by rfl

/-- Model Jacobian matrix `J(θ) ∈ ℝ^{m × n}` representing `fderiv ℝ v θ` in the standard basis. -/
noncomputable def paramJacobian {m n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ v θ (EuclideanSpace.single j 1)).ofLp i

/-- Definitional expansion of `paramJacobian`. -/
theorem paramJacobian_def {m n : ℕ} (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    paramJacobian v θ = Matrix.of fun i j ↦ (fderiv ℝ v θ (EuclideanSpace.single j 1)).ofLp i := by
  rfl

@[simp]
theorem paramJacobian_apply {m n : ℕ} (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    paramJacobian v θ i j = (fderiv ℝ v θ (EuclideanSpace.single j 1)).ofLp i := by rfl

/-- The Euclidean linear map of `paramJacobian v θ` equals `fderiv ℝ v θ`. -/
@[simp]
theorem toEuclideanLin_paramJacobian {m n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ h : EuclideanSpace ℝ (Fin n)) :
    (paramJacobian v θ).toEuclideanLin h = fderiv ℝ v θ h := by
  have hexp : h = ∑ j : Fin n, h.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    apply WithLp.ofLp_injective 2
    ext k
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hexp]
  rw [map_sum]
  ext i
  change (paramJacobian v θ *ᵥ h.ofLp) i = _
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- For a linear ansatz `v = J.toEuclideanLin`, `paramJacobian` equals `J` everywhere. -/
@[simp]
theorem paramJacobian_toEuclideanLin {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    paramJacobian J.toEuclideanLin θ = J := by
  ext i j
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    J.toEuclideanLin.toContinuousLinearMap
  have heq : (J.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) = T := rfl
  rw [paramJacobian_apply, heq, T.fderiv]
  change (J *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = J i j
  simp [Matrix.mulVec, dotProduct]

/-- Chain-rule identity `∇_θ (L ∘ v)(θ) = J(θ)ᵀ r(θ)` relating the composite parameter gradient to
`paramJacobian` and `paramResidual`. -/
theorem gradient_comp_eq_transpose_paramJacobian {m n : ℕ}
    {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {θ : EuclideanSpace ℝ (Fin n)}
    (hv : DifferentiableAt ℝ v θ) (hL : DifferentiableAt ℝ L (v θ)) :
    gradient (L ∘ v) θ = (paramJacobian v θ)ᵀ.toEuclideanLin (paramResidual L v θ) := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [inner_gradient_left, fderiv_comp θ hL hv, ContinuousLinearMap.comp_apply,
    ← inner_gradient_left, ← toEuclideanLin_paramJacobian, ← paramResidual_def,
    inner_toEuclideanLin_transpose_left]

/-- Quadratic function-space loss `L(v) = (1/2) ⟪v, H v⟫ - ⟪v, b⟫` of linear least-quadratics
(Problem 2.1). -/
noncomputable def llqLoss {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (b v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ⟪v, H.toEuclideanLin v⟫_ℝ - ⟪v, b⟫_ℝ

/-- Definitional expansion of `llqLoss`. -/
theorem llqLoss_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (b v : EuclideanSpace ℝ (Fin m)) :
    llqLoss H b v = (1 / 2 : ℝ) * ⟪v, H.toEuclideanLin v⟫_ℝ - ⟪v, b⟫_ℝ := by rfl

/-- Function-space residual `r(θ) = H J θ - b` of linear least-quadratics. -/
noncomputable def llqResidual {m n : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  H.toEuclideanLin (J.toEuclideanLin θ) - b

/-- Definitional expansion of `llqResidual`. -/
theorem llqResidual_def {m n : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin n)) :
    llqResidual H J b θ = H.toEuclideanLin (J.toEuclideanLin θ) - b := by rfl

/-- Exact Fréchet derivative of `llqLoss H b` for symmetric `H`. -/
theorem hasFDerivAt_llqLoss {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHermitian)
    (b v : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (llqLoss H b) (innerSL ℝ (H.toEuclideanLin v - b)) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsymm : ∀ x y, ⟪x, H.toEuclideanLin y⟫_ℝ = ⟪H.toEuclideanLin x, y⟫_ℝ := by
    intro x y
    have hT : Hᵀ = H := by simpa [Matrix.IsHermitian] using hH
    rw [← inner_toEuclideanLin_transpose_left, hT]
  have hquad : ∀ h : EuclideanSpace ℝ (Fin m),
      llqLoss H b (v + h) - llqLoss H b v - (innerSL ℝ (H.toEuclideanLin v - b)) h =
        (1 / 2 : ℝ) * ⟪h, H.toEuclideanLin h⟫_ℝ := by
    intro h
    rw [llqLoss_def, llqLoss_def, innerSL_apply_apply, map_add, inner_add_left, inner_add_right,
      inner_add_right, inner_add_left, inner_sub_left, hsymm v h,
      real_inner_comm h (H.toEuclideanLin v), real_inner_comm h b]
    ring
  simp_rw [hquad]
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    H.toEuclideanLin.toContinuousLinearMap
  have hbound : ∀ h : EuclideanSpace ℝ (Fin m),
      ‖(1 / 2 : ℝ) * ⟪h, H.toEuclideanLin h⟫_ℝ‖ ≤ ((1 / 2 : ℝ) * ‖T‖) * ‖h‖ ^ 2 := by
    intro h
    have hTh : H.toEuclideanLin h = T h := rfl
    rw [hTh, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |⟪h, T h⟫_ℝ|
        ≤ (1 / 2 : ℝ) * (‖h‖ * ‖T h‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm h (T h)) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (‖h‖ * (‖T‖ * ‖h‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (T.le_opNorm h) (norm_nonneg h)) (by norm_num)
      _ = ((1 / 2 : ℝ) * ‖T‖) * ‖h‖ ^ 2 := by ring
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε / ((1 / 2 : ℝ) * ‖T‖ + 1), div_pos hε (by positivity), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hpos_den : 0 < (1 / 2 : ℝ) * ‖T‖ + 1 := by positivity
  calc ‖(1 / 2 : ℝ) * ⟪h, H.toEuclideanLin h⟫_ℝ‖
      ≤ ((1 / 2 : ℝ) * ‖T‖) * ‖h‖ ^ 2 := hbound h
    _ ≤ ((1 / 2 : ℝ) * ‖T‖ + 1) * (‖h‖ * ‖h‖) := by
        have h1 : (1 / 2 : ℝ) * ‖T‖ ≤ (1 / 2 : ℝ) * ‖T‖ + 1 := by linarith
        simpa only [sq] using mul_le_mul_of_nonneg_right h1 (mul_self_nonneg ‖h‖)
    _ ≤ ((1 / 2 : ℝ) * ‖T‖ + 1) * ((ε / ((1 / 2 : ℝ) * ‖T‖ + 1)) * ‖h‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)) hpos_den.le
    _ = ε * ‖h‖ := by field_simp [hpos_den.ne']

/-- Gradient formula `∇ L(v) = H v - b` for `llqLoss` with symmetric `H`. -/
theorem gradient_llqLoss {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHermitian)
    (b v : EuclideanSpace ℝ (Fin m)) :
    gradient (llqLoss H b) v = H.toEuclideanLin v - b := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [inner_gradient_left, (hasFDerivAt_llqLoss hH b v).fderiv, innerSL_apply_apply]

/-- `paramResidual` of `llqLoss H b` and linear ansatz `J` equals `llqResidual H J b`. -/
theorem paramResidual_llqLoss {m n : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHermitian)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    paramResidual (llqLoss H b) J.toEuclideanLin θ = llqResidual H J b θ := by
  rw [paramResidual_def, gradient_llqLoss hH, llqResidual_def]

/-- Consistency predicate for linear least-quadratics: `∃ θ, H J θ = b`. -/
def IsConsistentLLQ {m n : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ θ : EuclideanSpace ℝ (Fin n), H.toEuclideanLin (J.toEuclideanLin θ) = b

/-- Definitional expansion of `IsConsistentLLQ`. -/
theorem isConsistentLLQ_def {m n : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    IsConsistentLLQ H J b =
      (∃ θ : EuclideanSpace ℝ (Fin n), H.toEuclideanLin (J.toEuclideanLin θ) = b) := by rfl

@[simp]
theorem isConsistentLLQ_iff {m n : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {J : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} :
    IsConsistentLLQ H J b ↔
      ∃ θ : EuclideanSpace ℝ (Fin n), H.toEuclideanLin (J.toEuclideanLin θ) = b := Iff.rfl

/-- Canonical range-constrained minimizer `θ* = (Jᵀ H J)⁺ Jᵀ b` of `llqLoss H b (J θ)` within
`range(Jᵀ)`. -/
noncomputable def llqOptParam {m n : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  ((Jᵀ * H * J).pinv * Jᵀ).toEuclideanLin b

/-- Definitional expansion of `llqOptParam`. -/
theorem llqOptParam_def {m n : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    llqOptParam H J b = ((Jᵀ * H * J).pinv * Jᵀ).toEuclideanLin b := by rfl

private lemma comm_pinv_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : A * A.pinv = A.pinv * A := by
  have hpinvH : A.pinvᴴ = A.pinv := by
    rw [← Matrix.pinv_conjTranspose, hA.eq]
  calc A * A.pinv
      = Aᴴ * A.pinvᴴ := by rw [hA.eq, hpinvH]
    _ = (A.pinv * A)ᴴ := (Matrix.conjTranspose_mul A.pinv A).symm
    _ = A.pinv * A := (Matrix.isHermitian_pinv_mul A).eq

private lemma inner_toEuclideanLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [real_inner_comm, ← inner_toEuclideanLin_transpose_left, real_inner_comm]

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    M.toEuclideanLin (N.toEuclideanLin x) = (M * N).toEuclideanLin x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

private lemma isHermitian_transpose_mul_mul {m n : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsHermitian) (J : Matrix (Fin m) (Fin n) ℝ) :
    (Jᵀ * H * J).IsHermitian := by
  have hHT : Hᵀ = H := by simpa [Matrix.IsHermitian] using hH
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hHT]

/-- `llqOptParam H J b` lies in `range(Jᵀ)` whenever `H` is symmetric. -/
theorem llqOptParam_mem_range {m n : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHermitian)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    llqOptParam H J b ∈ LinearMap.range Jᵀ.toEuclideanLin := by
  let A : Matrix (Fin n) (Fin n) ℝ := Jᵀ * H * J
  have hA : A.IsHermitian := isHermitian_transpose_mul_mul hH J
  have hfac : Jᵀ * (H * J * A.pinv * A.pinv * Jᵀ) = A.pinv * Jᵀ := by
    calc Jᵀ * (H * J * A.pinv * A.pinv * Jᵀ)
        = (Jᵀ * H * J) * A.pinv * A.pinv * Jᵀ := by simp only [Matrix.mul_assoc]
      _ = A * A.pinv * A.pinv * Jᵀ := rfl
      _ = A.pinv * A * A.pinv * Jᵀ := by rw [comm_pinv_of_isHermitian hA]
      _ = A.pinv * Jᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
  refine ⟨(H * J * A.pinv * A.pinv * Jᵀ).toEuclideanLin b, ?_⟩
  rw [llqOptParam_def, toEuclideanLin_mul_apply, hfac]

/-- Normal-equation stationarity `Jᵀ (H J θ* - b) = 0` at `θ* = llqOptParam H J b` when `H ≻ 0`. -/
theorem transpose_mul_llqResidual_llqOptParam {m n : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Jᵀ.toEuclideanLin (llqResidual H J b (llqOptParam H J b)) = 0 := by
  let A : Matrix (Fin n) (Fin n) ℝ := Jᵀ * H * J
  have hA : A.IsHermitian := isHermitian_transpose_mul_mul hH.isHermitian J
  let w : EuclideanSpace ℝ (Fin n) :=
    Jᵀ.toEuclideanLin (llqResidual H J b (llqOptParam H J b))
  have hw_add : w + ((1 - A * A.pinv) * Jᵀ).toEuclideanLin b = 0 := by
    have hmat : Jᵀ * (H * (J * (A.pinv * Jᵀ))) - Jᵀ + (1 - A * A.pinv) * Jᵀ = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      simp only [A, Matrix.mul_assoc]
      abel
    calc w + ((1 - A * A.pinv) * Jᵀ).toEuclideanLin b
        = (Jᵀ * (H * (J * (A.pinv * Jᵀ)))).toEuclideanLin b - Jᵀ.toEuclideanLin b +
            ((1 - A * A.pinv) * Jᵀ).toEuclideanLin b := by
          dsimp only [w, A]
          rw [llqResidual_def, llqOptParam_def, map_sub, toEuclideanLin_mul_apply,
            toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
          simp only [Matrix.mul_assoc]
      _ = (Jᵀ * (H * (J * (A.pinv * Jᵀ))) - Jᵀ + (1 - A * A.pinv) * Jᵀ).toEuclideanLin b := by
          rw [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      _ = 0 := by
          rw [hmat, map_zero, LinearMap.zero_apply]
  have hAw : A.toEuclideanLin w = 0 := by
    have hsum : A.toEuclideanLin w +
        A.toEuclideanLin (((1 - A * A.pinv) * Jᵀ).toEuclideanLin b) = 0 := by
      rw [← map_add, hw_add, map_zero]
    have hzero : A * ((1 - A * A.pinv) * Jᵀ) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, comm_pinv_of_isHermitian hA,
        ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mul]
    rw [toEuclideanLin_mul_apply A ((1 - A * A.pinv) * Jᵀ) b, hzero, map_zero,
      LinearMap.zero_apply, add_zero] at hsum
    exact hsum
  have hJw : J.toEuclideanLin w = 0 := by
    by_contra hne
    let u : Fin m → ℝ := fun i ↦ (J.toEuclideanLin w).ofLp i
    have hu : u ≠ 0 := fun h0 ↦ hne ((WithLp.ofLp_injective 2) h0)
    have hpos : 0 < u ⬝ᵥ (H *ᵥ u) := by
      have hp := hH.dotProduct_mulVec_pos hu
      rwa [star_trivial] at hp
    have hinner : ⟪J.toEuclideanLin w, H.toEuclideanLin (J.toEuclideanLin w)⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_left, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        hAw, inner_zero_right]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner
    change u ⬝ᵥ (H *ᵥ u) = 0 at hinner
    linarith
  have hnorm : ‖w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪Jᵀ.toEuclideanLin (llqResidual H J b (llqOptParam H J b)), w⟫_ℝ = 0
    rw [inner_toEuclideanLin_transpose_left, hJw, inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Exact quadratic expansion of `llqLoss H b (J θ)` around `θ* = llqOptParam H J b` when
`H ≻ 0`. -/
theorem llqLoss_comp_eq_add_quad {m n : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    llqLoss H b (J.toEuclideanLin θ) =
      llqLoss H b (J.toEuclideanLin (llqOptParam H J b)) +
        (1 / 2 : ℝ) * matSeminormSq (Jᵀ * H * J) (θ - llqOptParam H J b) := by
  let θs := llqOptParam H J b
  let δ := θ - θs
  have hθ : θ = θs + δ := (add_sub_cancel θs θ).symm
  have hsymm : ∀ x y, ⟪x, H.toEuclideanLin y⟫_ℝ = ⟪H.toEuclideanLin x, y⟫_ℝ := by
    intro x y
    rw [← inner_toEuclideanLin_transpose_left]
    have hT : Hᵀ = H := by simpa [Matrix.IsHermitian] using hH.isHermitian
    rw [hT]
  have hlin : ⟪J.toEuclideanLin δ, llqResidual H J b θs⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_left, transpose_mul_llqResidual_llqOptParam hH J b, inner_zero_right]
  have hquad : ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ =
      matSeminormSq (Jᵀ * H * J) δ := by
    rw [inner_toEuclideanLin_left, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      matSeminormSq_def]
  conv_lhs => rw [hθ, map_add]
  rw [llqLoss_def, llqLoss_def, map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_add_left, hsymm (J.toEuclideanLin θs) (J.toEuclideanLin δ),
    real_inner_comm (H.toEuclideanLin (J.toEuclideanLin θs)) (J.toEuclideanLin δ),
    real_inner_comm (J.toEuclideanLin δ) (H.toEuclideanLin (J.toEuclideanLin θs)),
    ← hquad]
  have hlin' : ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin θs)⟫_ℝ -
      ⟪J.toEuclideanLin δ, b⟫_ℝ = 0 := by
    rwa [llqResidual_def, inner_sub_right] at hlin
  linarith

/-- `llqOptParam H J b` minimizes `llqLoss H b (J θ)` over `range(Jᵀ)` when `H ≻ 0`. -/
theorem isLeast_llqLoss_range_llqOptParam {m n : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    IsLeast ((fun θ ↦ llqLoss H b (J.toEuclideanLin θ)) ''
      (LinearMap.range Jᵀ.toEuclideanLin : Set (EuclideanSpace ℝ (Fin n))))
      (llqLoss H b (J.toEuclideanLin (llqOptParam H J b))) := by
  refine ⟨⟨llqOptParam H J b, llqOptParam_mem_range hH.isHermitian J b, rfl⟩, ?_⟩
  rintro _ ⟨θ, _, rfl⟩
  dsimp only
  rw [llqLoss_comp_eq_add_quad hH J b θ]
  have hpsd : (Jᵀ * H * J).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hH.posSemidef.mul_mul_conjTranspose_same Jᵀ
  linarith [matSeminormSq_nonneg hpsd (θ - llqOptParam H J b)]

/-- Uniqueness of `llqOptParam H J b` as the minimizer of `llqLoss H b (J θ)` within `range(Jᵀ)`. -/
theorem eq_llqOptParam_of_mem_range_of_le {m n : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ LinearMap.range Jᵀ.toEuclideanLin)
    (hle : llqLoss H b (J.toEuclideanLin θ) ≤
      llqLoss H b (J.toEuclideanLin (llqOptParam H J b))) :
    θ = llqOptParam H J b := by
  let δ := θ - llqOptParam H J b
  have hquad_le : matSeminormSq (Jᵀ * H * J) δ ≤ 0 := by
    have hexp := llqLoss_comp_eq_add_quad hH J b θ
    linarith
  have hJδ : J.toEuclideanLin δ = 0 := by
    by_contra hne
    let u : Fin m → ℝ := fun i ↦ (J.toEuclideanLin δ).ofLp i
    have hu : u ≠ 0 := fun h0 ↦ hne ((WithLp.ofLp_injective 2) h0)
    have hpos : 0 < u ⬝ᵥ (H *ᵥ u) := by
      have hp := hH.dotProduct_mulVec_pos hu
      rwa [star_trivial] at hp
    have hinner : ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ ≤ 0 := by
      rwa [inner_toEuclideanLin_left, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        ← matSeminormSq_def]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner
    change u ⬝ᵥ (H *ᵥ u) ≤ 0 at hinner
    linarith
  have hmem : δ ∈ LinearMap.range Jᵀ.toEuclideanLin :=
    Submodule.sub_mem _ hθ (llqOptParam_mem_range hH.isHermitian J b)
  rcases hmem with ⟨z, hz⟩
  have hnorm : ‖δ‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← hz, inner_toEuclideanLin_transpose_left, hz, hJδ,
      inner_zero_right]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- For a consistent LLQ problem with `H ≻ 0`, the canonical range minimizer `llqOptParam H J b`
has zero residual (`H J θ* = b`). -/
theorem llqResidual_llqOptParam_eq_zero_of_isConsistentLLQ {m n : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) {J : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistentLLQ H J b) :
    llqResidual H J b (llqOptParam H J b) = 0 := by
  rcases hcons with ⟨θ₀, hθ₀⟩
  let δ := llqOptParam H J b - θ₀
  have hstat := transpose_mul_llqResidual_llqOptParam hH J b
  have hres : llqResidual H J b (llqOptParam H J b) = H.toEuclideanLin (J.toEuclideanLin δ) := by
    simp only [δ, llqResidual_def, hθ₀.symm, map_sub]
  rw [hres] at hstat ⊢
  have hJδ : J.toEuclideanLin δ = 0 := by
    by_contra hne
    let u : Fin m → ℝ := fun i ↦ (J.toEuclideanLin δ).ofLp i
    have hu : u ≠ 0 := fun h0 ↦ hne ((WithLp.ofLp_injective 2) h0)
    have hpos : 0 < u ⬝ᵥ (H *ᵥ u) := by
      have hp := hH.dotProduct_mulVec_pos hu
      rwa [star_trivial] at hp
    have hinner : ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_left, hstat, inner_zero_right]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner
    change u ⬝ᵥ (H *ᵥ u) = 0 at hinner
    linarith
  rw [hJδ, map_zero]

/-- Consistent LLQ exactness `H J θ* = b` at `θ* = llqOptParam H J b`. -/
theorem mulVec_llqOptParam_eq_of_isConsistentLLQ {m n : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) {J : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistentLLQ H J b) :
    H.toEuclideanLin (J.toEuclideanLin (llqOptParam H J b)) = b :=
  sub_eq_zero.mp (llqResidual_llqOptParam_eq_zero_of_isConsistentLLQ hH hcons)

/-! ### 3. Finite-Support Markov Chains, Joint Trajectories, and Range Containment -/

/-- Binding a finite-support `PMF` along a kernel with finite-support fibers preserves finite
support. -/
theorem support_finite_bind_of_support_finite {α β : Type*} (p : PMF α) (hp : p.support.Finite)
    (q : α → PMF β) (hq : ∀ a ∈ p.support, (q a).support.Finite) :
    (p.bind q).support.Finite := by
  rw [PMF.support_bind]
  exact hp.biUnion hq

/-- Mapping a finite-support `PMF` preserves finite support. -/
theorem support_finite_map_of_support_finite {α β : Type*} (p : PMF α) (hp : p.support.Finite)
    (f : α → β) :
    (p.map f).support.Finite := by
  rw [PMF.support_map]
  exact hp.image f

/-- Bochner expectation under `PMF.pure a` evaluates at `a`. -/
theorem integral_pure_toMeasure {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a : α) (g : α → E) :
    ∫ x, g x ∂(PMF.pure a).toMeasure = g a := by
  classical
  have hfin : (PMF.pure a).support.Finite := by simp [PMF.support_pure]
  rw [(PMF.pure a).integral_toMeasure_eq_sum_of_support_finite hfin g]
  have hset : hfin.toFinset = {a} := by
    ext x
    simp
  rw [hset, Finset.sum_singleton, PMF.pure_apply_self, ENNReal.toReal_one, one_smul]

/-- Tower-property identity for Bochner expectation under `PMF.bind` of finite-support laws. -/
theorem integral_bind_toMeasure_of_support_finite {α β E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF α) (hp : p.support.Finite) (q : α → PMF β)
    (hq : ∀ a ∈ p.support, (q a).support.Finite) (g : β → E) :
    ∫ b, g b ∂(p.bind q).toMeasure =
      ∫ a, (∫ b, g b ∂(q a).toMeasure) ∂p.toMeasure := by
  classical
  have hbind : (p.bind q).support.Finite := support_finite_bind_of_support_finite p hp q hq
  rw [(p.bind q).integral_toMeasure_eq_sum_of_support_finite hbind g,
    p.integral_toMeasure_eq_sum_of_support_finite hp]
  have hmass : ∀ b, ((p.bind q) b).toReal =
      ∑ a ∈ hp.toFinset, (p a).toReal * (q a b).toReal := by
    intro b
    rw [PMF.bind_apply]
    have htsum : (∑' a, p a * q a b) = ∑ a ∈ hp.toFinset, p a * q a b := by
      refine tsum_eq_sum fun a ha ↦ ?_
      have hp0 : p a = 0 := by
        rw [PMF.apply_eq_zero_iff]
        exact fun hm ↦ ha (hp.mem_toFinset.mpr hm)
      simp [hp0]
    rw [htsum, ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
    refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hmass, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Finset.smul_sum]
  congr 1
  have ha_supp : a ∈ p.support := hp.mem_toFinset.mp ha
  rw [(q a).integral_toMeasure_eq_sum_of_support_finite (hq a ha_supp) g]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro b hb
    rw [hbind.mem_toFinset, PMF.mem_support_bind_iff]
    exact ⟨a, ha_supp, (hq a ha_supp).mem_toFinset.mp hb⟩
  · intro b _ hnb
    have hq0 : q a b = 0 := by
      rw [PMF.apply_eq_zero_iff]
      exact fun hm ↦ hnb ((hq a ha_supp).mem_toFinset.mpr hm)
    simp [hq0]

/-- Change-of-variables identity for Bochner expectation under `PMF.map` of a finite-support law. -/
theorem integral_map_toMeasure_of_support_finite {α β E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF α) (hp : p.support.Finite) (f : α → β) (g : β → E) :
    ∫ b, g b ∂(p.map f).toMeasure = ∫ a, g (f a) ∂p.toMeasure := by
  have hmap : p.map f = p.bind (fun a ↦ PMF.pure (f a)) := rfl
  rw [hmap, integral_bind_toMeasure_of_support_finite p hp (fun a ↦ PMF.pure (f a))
    (fun a _ ↦ by simp [PMF.support_pure]) g]
  simp only [integral_pure_toMeasure]

/-- Marginal iterate distribution at step `t` of a discrete-time Markov chain starting at `x₀`
with time-inhomogeneous transition kernel `step`. -/
noncomputable def markovIterPMF {α : Type*} (x₀ : α) (step : ℕ → α → PMF α) : ℕ → PMF α
  | 0 => PMF.pure x₀
  | t + 1 => (markovIterPMF x₀ step t).bind (step t)

@[simp]
theorem markovIterPMF_zero {α : Type*} (x₀ : α) (step : ℕ → α → PMF α) :
    markovIterPMF x₀ step 0 = PMF.pure x₀ := by rfl

@[simp]
theorem markovIterPMF_succ {α : Type*} (x₀ : α) (step : ℕ → α → PMF α) (t : ℕ) :
    markovIterPMF x₀ step (t + 1) = (markovIterPMF x₀ step t).bind (step t) := by rfl

/-- Finite support of `markovIterPMF` when every one-step kernel has finite support. -/
theorem support_finite_markovIterPMF {α : Type*} (x₀ : α) (step : ℕ → α → PMF α)
    (hstep : ∀ t x, (step t x).support.Finite) :
    ∀ t, (markovIterPMF x₀ step t).support.Finite
  | 0 => by simp [PMF.support_pure]
  | t + 1 => support_finite_bind_of_support_finite _
    (support_finite_markovIterPMF x₀ step hstep t) (step t) (fun x _ ↦ hstep t x)

/-- One-step conditional expectation recursion for `markovIterPMF`. -/
theorem integral_markovIterPMF_succ {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x₀ : α) (step : ℕ → α → PMF α)
    (hstep : ∀ t x, (step t x).support.Finite) (t : ℕ) (g : α → E) :
    ∫ x', g x' ∂(markovIterPMF x₀ step (t + 1)).toMeasure =
      ∫ x, (∫ x', g x' ∂(step t x).toMeasure) ∂(markovIterPMF x₀ step t).toMeasure :=
  integral_bind_toMeasure_of_support_finite _ (support_finite_markovIterPMF x₀ step hstep t)
    (step t) (fun x _ ↦ hstep t x) g

/-- Joint distribution on trajectories `(x_0, x_1, ..., x_T) : Fin (T + 1) → α` generated by `x₀`
and transition kernel `step`. -/
noncomputable def markovTrajPMF {α : Type*} (x₀ : α) (step : ℕ → α → PMF α) :
    (T : ℕ) → PMF (Fin (T + 1) → α)
  | 0 => PMF.pure (fun _ ↦ x₀)
  | T + 1 => (markovTrajPMF x₀ step T).bind
      (fun path ↦ (step T (path (Fin.last T))).map (Fin.snoc path))

@[simp]
theorem markovTrajPMF_zero {α : Type*} (x₀ : α) (step : ℕ → α → PMF α) :
    markovTrajPMF x₀ step 0 = PMF.pure (fun _ ↦ x₀) := by rfl

@[simp]
theorem markovTrajPMF_succ {α : Type*} (x₀ : α) (step : ℕ → α → PMF α) (T : ℕ) :
    markovTrajPMF x₀ step (T + 1) =
      (markovTrajPMF x₀ step T).bind
        (fun path ↦ (step T (path (Fin.last T))).map (Fin.snoc path)) := by rfl

/-- Finite support of `markovTrajPMF` when every one-step kernel has finite support. -/
theorem support_finite_markovTrajPMF {α : Type*} (x₀ : α) (step : ℕ → α → PMF α)
    (hstep : ∀ t x, (step t x).support.Finite) :
    ∀ T, (markovTrajPMF x₀ step T).support.Finite
  | 0 => by simp [PMF.support_pure]
  | T + 1 => support_finite_bind_of_support_finite _
      (support_finite_markovTrajPMF x₀ step hstep T) _
      (fun path _ ↦ support_finite_map_of_support_finite _ (hstep T (path (Fin.last T))) _)

/-- Projecting the joint trajectory `markovTrajPMF x₀ step T` onto coordinate `s : Fin (T + 1)`
recovers the marginal law `markovIterPMF x₀ step s.1`. -/
theorem map_eval_markovTrajPMF {α : Type*} (x₀ : α) (step : ℕ → α → PMF α) :
    ∀ (T : ℕ) (s : Fin (T + 1)),
      (markovTrajPMF x₀ step T).map (fun path ↦ path s) = markovIterPMF x₀ step s.1
  | 0, s => by
    have hs : s.1 = 0 := Nat.lt_one_iff.mp s.2
    rw [hs, markovTrajPMF_zero, markovIterPMF_zero, PMF.pure_map]
  | T + 1, s => by
    rw [markovTrajPMF_succ, PMF.map_bind]
    refine Fin.lastCases ?_ (fun r ↦ ?_) s
    · simp only [Fin.val_last, PMF.map_comp]
      have hfn : ∀ path : Fin (T + 1) → α,
          ((fun p : Fin (T + 2) → α ↦ p (Fin.last (T + 1))) ∘ Fin.snoc path) = id := by
        intro path
        funext y
        simp
      simp_rw [hfn, PMF.map_id]
      change (markovTrajPMF x₀ step T).bind ((step T) ∘ (fun path ↦ path (Fin.last T))) =
        markovIterPMF x₀ step (T + 1)
      rw [← PMF.bind_map, map_eval_markovTrajPMF x₀ step T (Fin.last T), Fin.val_last,
        markovIterPMF_succ]
    · simp only [Fin.val_castSucc, PMF.map_comp]
      have hfn : ∀ path : Fin (T + 1) → α,
          ((fun p : Fin (T + 2) → α ↦ p (Fin.castSucc r)) ∘ Fin.snoc path) =
            Function.const α (path r) := by
        intro path
        funext y
        simp
      simp_rw [hfn, PMF.map_const]
      change (markovTrajPMF x₀ step T).map (fun path ↦ path r) = markovIterPMF x₀ step r.1
      exact map_eval_markovTrajPMF x₀ step T r

/-- Marginal expectation identity relating expectations along joint trajectories to expectations
under `markovIterPMF`. -/
theorem integral_eval_markovTrajPMF {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x₀ : α) (step : ℕ → α → PMF α)
    (hstep : ∀ t x, (step t x).support.Finite) (T : ℕ) (s : Fin (T + 1)) (g : α → E) :
    ∫ path, g (path s) ∂(markovTrajPMF x₀ step T).toMeasure =
      ∫ x, g x ∂(markovIterPMF x₀ step s.1).toMeasure := by
  rw [← integral_map_toMeasure_of_support_finite _ (support_finite_markovTrajPMF x₀ step hstep T)
    (fun path ↦ path s) g, map_eval_markovTrajPMF]

/-- One-step transition law of subsampled natural gradient descent for a general parametric
optimization problem `min_θ L(v(θ))` with state-dependent batch distribution `μ θ`. -/
noncomputable def sngParamStepPMF {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (η : ℕ → ℝ)
    (μ : EuclideanSpace ℝ (Fin n) → PMF (RowBatch m k)) (t : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) : PMF (EuclideanSpace ℝ (Fin n)) :=
  (μ θ).map (fun S ↦ sngStep (paramJacobian v θ) (paramResidual L v θ) lam (η t) S θ)

/-- Definitional expansion of `sngParamStepPMF`. -/
theorem sngParamStepPMF_def {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (η : ℕ → ℝ)
    (μ : EuclideanSpace ℝ (Fin n) → PMF (RowBatch m k)) (t : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    sngParamStepPMF L v lam η μ t θ =
      (μ θ).map (fun S ↦ sngStep (paramJacobian v θ) (paramResidual L v θ) lam (η t) S θ) := by
  rfl

/-- `sngParamStepPMF` always has finite support because `RowBatch m k` is finite. -/
theorem support_finite_sngParamStepPMF {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (η : ℕ → ℝ)
    (μ : EuclideanSpace ℝ (Fin n) → PMF (RowBatch m k)) (t : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    (sngParamStepPMF L v lam η μ t θ).support.Finite :=
  support_finite_map_of_support_finite (μ θ) (Set.toFinite _) _

/-- Marginal parameter law at step `t` of parametric SNG starting at `θ₀`. -/
noncomputable def sngParamIterPMF {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (η : ℕ → ℝ)
    (μ : EuclideanSpace ℝ (Fin n) → PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : PMF (EuclideanSpace ℝ (Fin n)) :=
  markovIterPMF θ₀ (sngParamStepPMF L v lam η μ) t

/-- Definitional expansion of `sngParamIterPMF`. -/
theorem sngParamIterPMF_def {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (η : ℕ → ℝ)
    (μ : EuclideanSpace ℝ (Fin n) → PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    sngParamIterPMF L v lam η μ θ₀ t = markovIterPMF θ₀ (sngParamStepPMF L v lam η μ) t := by
  rfl

/-- Joint trajectory law `(θ_0, ..., θ_T)` of parametric SNG starting at `θ₀`. -/
noncomputable def sngParamTrajPMF {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (η : ℕ → ℝ)
    (μ : EuclideanSpace ℝ (Fin n) → PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) : PMF (Fin (T + 1) → EuclideanSpace ℝ (Fin n)) :=
  markovTrajPMF θ₀ (sngParamStepPMF L v lam η μ) T

/-- Definitional expansion of `sngParamTrajPMF`. -/
theorem sngParamTrajPMF_def {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (η : ℕ → ℝ)
    (μ : EuclideanSpace ℝ (Fin n) → PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    sngParamTrajPMF L v lam η μ θ₀ T = markovTrajPMF θ₀ (sngParamStepPMF L v lam η μ) T := by
  rfl

/-- Marginal parameter law at step `t` of SNG on a linear ansatz `v(θ) = J θ` with constant step
size `η` and fixed batch distribution `μ`. -/
noncomputable def sngLinearIterPMF {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam η : ℝ) (μ : PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : PMF (EuclideanSpace ℝ (Fin n)) :=
  markovIterPMF θ₀
    (fun _ θ ↦ μ.map (fun S ↦ sngStep J (gradient L (J.toEuclideanLin θ)) lam η S θ)) t

/-- Definitional expansion of `sngLinearIterPMF`. -/
theorem sngLinearIterPMF_def {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam η : ℝ) (μ : PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    sngLinearIterPMF L J lam η μ θ₀ t =
      markovIterPMF θ₀
        (fun _ θ ↦ μ.map (fun S ↦ sngStep J (gradient L (J.toEuclideanLin θ)) lam η S θ)) t := by
  rfl

/-- Finite support of `sngLinearIterPMF`. -/
theorem support_finite_sngLinearIterPMF {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam η : ℝ) (μ : PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (sngLinearIterPMF L J lam η μ θ₀ t).support.Finite :=
  support_finite_markovIterPMF θ₀ _
    (fun _ _ ↦ support_finite_map_of_support_finite μ (Set.toFinite _) _) t

/-- Every single-step SNG update with fixed Jacobian `J` preserves `range(Jᵀ)`. -/
theorem sngStep_mem_range_transpose {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam η : ℝ) (S : RowBatch m k)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    sngStep J r lam η S θ ∈ LinearMap.range Jᵀ.toEuclideanLin := by
  rw [sngStep_def]
  refine Submodule.sub_mem _ hθ (Submodule.smul_mem _ η ?_)
  refine ⟨((batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).pinv).toEuclideanLin
    (subVec S r), ?_⟩
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  congr 1
  simp only [regPinv_def, subMat_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Lemma E.1 (Range containment)**: If `θ₀ ∈ range(Jᵀ)`, then every
iterate in the support of `sngLinearIterPMF L J lam η μ θ₀ t` belongs to `range(Jᵀ)` for all `t`. -/
theorem mem_range_transpose_of_mem_support_sngLinearIterPMF {m n k : ℕ}
    (L : EuclideanSpace ℝ (Fin m) → ℝ) (J : Matrix (Fin m) (Fin n) ℝ) (lam η : ℝ)
    (μ : PMF (RowBatch m k)) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    ∀ (t : ℕ) {θ : EuclideanSpace ℝ (Fin n)},
      θ ∈ (sngLinearIterPMF L J lam η μ θ₀ t).support →
        θ ∈ LinearMap.range Jᵀ.toEuclideanLin
  | 0, θ, hθ => by
    rw [sngLinearIterPMF_def, markovIterPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hθ
    rwa [hθ]
  | t + 1, θ, hθ => by
    rw [sngLinearIterPMF_def, markovIterPMF_succ, PMF.mem_support_bind_iff] at hθ
    rcases hθ with ⟨θ', hθ', hstep⟩
    rw [PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨S, _, rfl⟩
    exact sngStep_mem_range_transpose J _ lam η S
      (mem_range_transpose_of_mem_support_sngLinearIterPMF L J lam η μ hθ₀ t hθ')

end Papers.arxiv_2508_21022
end
