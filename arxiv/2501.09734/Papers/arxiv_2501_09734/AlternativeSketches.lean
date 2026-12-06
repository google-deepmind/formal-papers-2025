module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Zhen Shao, Edward Tansley,
   "Random Subspace Cubic-Regularization Methods, with Applications to Low-Rank Functions",
   arXiv:2501.09734 (v1), https://arxiv.org/abs/2501.09734. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09734.SecondOrderAndSketchDefs

/-!
# Alternative Sketching Matrix Ensembles (`arXiv:2501.09734v1`, Appendix A)

This module proves structural, algebraic, norm, expectation, and non-vacuity properties of every
alternative sketching matrix ensemble defined in Appendix A of
`arXiv:2501.09734v1`: `s`-hashing and `s`-hashing variant matrices, scaled row-sampling matrices,
Walsh–Hadamard, Rademacher diagonal, SRHT, and HRHT ensembles, Haar orthogonal matrices, and
scaled rectangular Haar matrices.

## Main declarations

* `s`-hashing and `s`-hashing variant matrices:
  `IsSHashingLaw.col_support_card_eq`, `IsSHashingLaw.col_norm_sq_eq_one`,
  `IsSHashingVariantLaw.col_support_card_eq`, `IsSHashingVariantLaw.col_norm_sq_eq_one`,
  `IsSHashingLaw.support_mulVec_card_le`.
* Scaled row-sampling matrices:
  `IsScaledSamplingLaw.row_support_card_eq_one`, `IsScaledSamplingLaw.frobenius_norm_sq_eq`,
  `IsScaledSamplingLaw.opNorm_le`, `IsScaledSamplingLaw.integral_norm_sq_eq`.
* Walsh–Hadamard, Rademacher diagonal, SRHT, and HRHT ensembles: `walshHadamardMatrix_isSymm`,
  `walshHadamardMatrix_mul_transpose`,
  `walshHadamardMatrix_transpose_mul`, `walshHadamardMatrix_mem_orthogonalGroup`,
  `IsRademacherDiagLaw.mem_orthogonalGroup`, `IsSRHTLaw.opNorm_eq`, `IsSRHTLaw.opNorm_le`,
  `IsHRHTLaw.opNorm_eq`.
* Haar and scaled Haar matrices: `IsHaarOrthogonalLaw.mul_right`,
  `IsHaarOrthogonalLaw.mul_left`, `IsScaledHaarLaw.mul_transpose_eq`,
  `IsScaledHaarLaw.opNorm_eq`.
* Non-vacuity existence witnesses: `exists_isScaledSamplingLaw`, `exists_isSHashingLaw`,
  `exists_isSRHTLaw`, `exists_isScaledHaarLaw`.

## Source correspondence

* `main.tex` (`arXiv:2501.09734v1`, Appendix A, lines 1697–1766):
  `\label{def:s-hashing}`, and the unlabelled scaled-Haar definition (`main.tex:1758-1760`).

## Formalization Notes

* In `\label{def:haar}` (`main.tex:1751`), the bi-invariance identity is printed as
  `UO \stackrel{d}{\sim} OU \stackrel{d}{\sim} O` with a typographical final `O` in place of `U`;
  `IsHaarOrthogonalLaw.mul_right` and `IsHaarOrthogonalLaw.mul_left` formalize the intended
  left- and right-invariance `UO \stackrel{d}{\sim} U` and `OU \stackrel{d}{\sim} U`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_09734

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-! ### 1. `s`-Hashing and `s`-Hashing Variant Matrices -/

private lemma sign_div_sqrt_ne_zero {s : ℕ} (hs : 1 ≤ s) (b : Bool) :
    (if b then (1 : ℝ) else -1) / Real.sqrt (s : ℝ) ≠ 0 := by
  have hsqrt : Real.sqrt (s : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  cases b <;> simp [hsqrt]

private lemma sign_div_sqrt_sq (s : ℕ) (b : Bool) :
    ((if b then (1 : ℝ) else -1) / Real.sqrt (s : ℝ)) ^ 2 = ((s : ℝ))⁻¹ := by
  cases b <;> simp [div_pow, Real.sq_sqrt (Nat.cast_nonneg s)]

/-- Every column of an `s`-hashing matrix has exactly `s` nonzero
entries. -/
theorem IsSHashingLaw.col_support_card_eq {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsSHashingLaw (s := s) S P) (ω : Ω) (j : Fin d) :
    ((Finset.univ : Finset (Fin l)).filter (fun i ↦ S ω i j ≠ 0)).card = s := by
  obtain ⟨hs1, -, I, _, -, -, -, -, hS_eq⟩ := isSHashingLaw_iff.mp hS
  have hfilt : (Finset.univ : Finset (Fin l)).filter (fun i ↦ S ω i j ≠ 0) = (I j ω).1 := by
    ext i
    rw [Finset.mem_filter, hS_eq ω i j]
    by_cases hi : i ∈ (I j ω).1 <;> simp [hi, sign_div_sqrt_ne_zero hs1]
  rw [hfilt, (I j ω).2]

/-- Every column of an `s`-hashing matrix has unit Euclidean norm. -/
theorem IsSHashingLaw.col_norm_sq_eq_one {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsSHashingLaw (s := s) S P) (ω : Ω) (j : Fin d) :
    ∑ i : Fin l, (S ω i j) ^ 2 = 1 := by
  obtain ⟨hs1, -, I, ξ, -, -, -, -, hS_eq⟩ := isSHashingLaw_iff.mp hS
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i : Fin l, (S ω i j) ^ 2 = if i ∈ (I j ω).1 then ((s : ℝ))⁻¹ else 0 := by
    intro i
    rw [hS_eq ω i j]
    by_cases hi : i ∈ (I j ω).1
    · simp only [hi, ↓reduceIte]; exact sign_div_sqrt_sq s (ξ j i ω)
    · simp [hi]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, (I j ω).2, nsmul_eq_mul, mul_inv_cancel₀ hs_ne]

private lemma blockRowEmb_lt {l s b : ℕ} (hl : l = s * b) (r : Fin s) (u : Fin b) :
    r.val * b + u.val < l :=
  calc
    r.val * b + u.val < r.val * b + b := Nat.add_lt_add_left u.isLt _
    _ = (r.val + 1) * b := by ring
    _ ≤ s * b := Nat.mul_le_mul_right b r.isLt
    _ = l := hl.symm

private def blockRowEmb {l s b : ℕ} (hl : l = s * b) (u : Fin s → Fin b) : Fin s ↪ Fin l where
  toFun r := ⟨r.val * b + (u r).val, blockRowEmb_lt hl r (u r)⟩
  inj' r₁ r₂ h := by
    have hval := congrArg Fin.val h
    have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (u r₁).isLt
    have hdiv₁ : (r₁.val * b + (u r₁).val) / b = r₁.val := by
      rw [mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt (u r₁).isLt, add_zero]
    have hdiv₂ : (r₂.val * b + (u r₂).val) / b = r₂.val := by
      rw [mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt (u r₂).isLt, add_zero]
    exact Fin.ext (hdiv₁.symm.trans ((congrArg (· / b) hval).trans hdiv₂))

private lemma blockRowEmb_val {l s b : ℕ} (hl : l = s * b) (u : Fin s → Fin b) (r : Fin s) :
    (blockRowEmb hl u r).val = r.val * b + (u r).val := rfl

private lemma mem_map_blockRowEmb_iff {l s b : ℕ} (hb : 1 ≤ b) (hl : l = s * b)
    (u : Fin s → Fin b) (i : Fin l) :
    i ∈ (Finset.univ : Finset (Fin s)).map (blockRowEmb hl u) ↔
      i.val % b = (u ⟨i.val / b,
        Nat.div_lt_of_lt_mul (by simpa [mul_comm] using (hl ▸ i.isLt))⟩).val := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨r, -, rfl⟩
    have hdiv : (r.val * b + (u r).val) / b = r.val := by
      rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt (u r).isLt, add_zero]
    have hmod : (r.val * b + (u r).val) % b = (u r).val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (u r).isLt]
    have hr_eq : (⟨(blockRowEmb hl u r).val / b,
        Nat.div_lt_of_lt_mul (by
          simpa [mul_comm] using (hl ▸ (blockRowEmb hl u r).isLt))⟩ : Fin s) = r :=
      Fin.ext (by simpa [blockRowEmb_val] using hdiv)
    rw [hr_eq, blockRowEmb_val, hmod]
  · intro hmod
    let r : Fin s := ⟨i.val / b, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using (hl ▸ i.isLt))⟩
    refine ⟨r, Finset.mem_univ r, Fin.ext ?_⟩
    rw [blockRowEmb_val]
    change i.val / b * b + (u r).val = i.val
    rw [← hmod, mul_comm, Nat.div_add_mod]

/-- Every column of a block-partition `s`-hashing variant matrix has exactly
`s` nonzero entries. -/
theorem IsSHashingVariantLaw.col_support_card_eq {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsSHashingVariantLaw (s := s) S P) (ω : Ω) (j : Fin d) :
    ((Finset.univ : Finset (Fin l)).filter (fun i ↦ S ω i j ≠ 0)).card = s := by
  obtain ⟨hs1, b, hb, hl, blk, _, -, -, -, -, hS_eq⟩ := isSHashingVariantLaw_iff.mp hS
  let supp : Finset (Fin l) :=
    (Finset.univ : Finset (Fin s)).map (blockRowEmb hl (fun r ↦ blk j r ω))
  have hfilt : (Finset.univ : Finset (Fin l)).filter (fun i ↦ S ω i j ≠ 0) = supp := by
    ext i
    rw [Finset.mem_filter, hS_eq ω i j]
    have hmem := mem_map_blockRowEmb_iff hb hl (fun r ↦ blk j r ω) i
    by_cases hmod : i.val % b =
        (blk j ⟨i.val / b, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using (hl ▸ i.isLt))⟩ ω).val
    · have hi_supp : i ∈ supp := hmem.mpr hmod
      simp [hmod, hi_supp, sign_div_sqrt_ne_zero hs1]
    · have hi_supp : i ∉ supp := fun h ↦ hmod (hmem.mp h)
      simp [hmod, hi_supp]
  rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every column of a block-partition `s`-hashing variant matrix has unit
Euclidean norm. -/
theorem IsSHashingVariantLaw.col_norm_sq_eq_one {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsSHashingVariantLaw (s := s) S P) (ω : Ω) (j : Fin d) :
    ∑ i : Fin l, (S ω i j) ^ 2 = 1 := by
  obtain ⟨hs1, b, hb, hl, blk, ξ, -, -, -, -, hS_eq⟩ := isSHashingVariantLaw_iff.mp hS
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let supp : Finset (Fin l) :=
    (Finset.univ : Finset (Fin s)).map (blockRowEmb hl (fun r ↦ blk j r ω))
  have hterm : ∀ i : Fin l, (S ω i j) ^ 2 = if i ∈ supp then ((s : ℝ))⁻¹ else 0 := by
    intro i
    rw [hS_eq ω i j]
    have hmem := mem_map_blockRowEmb_iff hb hl (fun r ↦ blk j r ω) i
    by_cases hmod : i.val % b =
        (blk j ⟨i.val / b, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using (hl ▸ i.isLt))⟩ ω).val
    · have hi_supp : i ∈ supp := hmem.mpr hmod
      simp only [hmod, hi_supp, ↓reduceIte]
      exact sign_div_sqrt_sq s _
    · have hi_supp : i ∉ supp := fun h ↦ hmod (hmem.mp h)
      simp [hmod, hi_supp]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ hs_ne]

/-- Sparsity preservation of `s`-hashing matrices (`\label{def:s-hashing}`, `main.tex:1712`): the
number of nonzero entries of `S ω *ᵥ v` is at most `s` times the number of nonzero entries of
`v`. -/
theorem IsSHashingLaw.support_mulVec_card_le {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsSHashingLaw (s := s) S P) (ω : Ω) (v : Fin d → ℝ) :
    ((Finset.univ : Finset (Fin l)).filter (fun i ↦ (S ω *ᵥ v) i ≠ 0)).card ≤
      s * ((Finset.univ : Finset (Fin d)).filter (fun j ↦ v j ≠ 0)).card := by
  let suppV : Finset (Fin d) := Finset.univ.filter (fun j ↦ v j ≠ 0)
  have hsub :
      (Finset.univ : Finset (Fin l)).filter (fun i ↦ (S ω *ᵥ v) i ≠ 0) ⊆
        suppV.biUnion (fun j ↦ (Finset.univ : Finset (Fin l)).filter (fun i ↦ S ω i j ≠ 0)) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hsum : ∑ j : Fin d, S ω i j * v j ≠ 0 := by simpa [Matrix.mulVec, dotProduct] using hi.2
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, right_ne_zero_of_mul hj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, left_ne_zero_of_mul hj⟩⟩
  calc
    ((Finset.univ : Finset (Fin l)).filter (fun i ↦ (S ω *ᵥ v) i ≠ 0)).card
        ≤ (suppV.biUnion (fun j ↦ Finset.univ.filter (fun i ↦ S ω i j ≠ 0))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ j ∈ suppV, ((Finset.univ : Finset (Fin l)).filter (fun i ↦ S ω i j ≠ 0)).card :=
      Finset.card_biUnion_le
    _ = ∑ _j ∈ suppV, s := Finset.sum_congr rfl fun j _ ↦ hS.col_support_card_eq ω j
    _ = s * suppV.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 2. Scaled Row-Sampling Matrices -/

/-- Every row of a scaled row-sampling matrix has exactly one nonzero
entry. -/
theorem IsScaledSamplingLaw.row_support_card_eq_one {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsScaledSamplingLaw S P) (ω : Ω) (i : Fin l) :
    ((Finset.univ : Finset (Fin d)).filter (fun j ↦ S ω i j ≠ 0)).card = 1 := by
  obtain ⟨hl1, hd1, idx, -, -, -, hS_eq⟩ := isScaledSamplingLaw_iff.mp hS
  have hsqrt : Real.sqrt ((d : ℝ) / (l : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))).ne'
  have hfilt : (Finset.univ : Finset (Fin d)).filter (fun j ↦ S ω i j ≠ 0) = {idx i ω} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton, hS_eq ω i j]
    by_cases hj : j = idx i ω
    · simp only [hj, ↓reduceIte, Finset.mem_univ, ne_eq, true_and, iff_true]; exact hsqrt
    · simp [hj]
  rw [hfilt, Finset.card_singleton]

/-- Every realization of an `l × d` scaled row-sampling matrix has squared
Frobenius norm equal to `d`. -/
theorem IsScaledSamplingLaw.frobenius_norm_sq_eq {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsScaledSamplingLaw S P) (ω : Ω) :
    ∑ i : Fin l, ∑ j : Fin d, (S ω i j) ^ 2 = (d : ℝ) := by
  obtain ⟨hl1, _, idx, -, -, -, hS_eq⟩ := isScaledSamplingLaw_iff.mp hS
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_nonneg : (0 : ℝ) ≤ (d : ℝ) / (l : ℝ) := by positivity
  have hrow : ∀ i : Fin l, ∑ j : Fin d, (S ω i j) ^ 2 = (d : ℝ) / (l : ℝ) := by
    intro i
    calc
      ∑ j : Fin d, (S ω i j) ^ 2
          = ∑ j : Fin d, (if j = idx i ω then (d : ℝ) / (l : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hS_eq ω i j]
        by_cases hj : j = idx i ω
        · simp only [hj, ↓reduceIte]; exact Real.sq_sqrt hdiv_nonneg
        · simp [hj]
      _ = (d : ℝ) / (l : ℝ) := by simp
  simp [hrow, mul_div_cancel₀ (d : ℝ) hl_ne]

private lemma toEuclideanLin_scaledSampling_apply {l d : ℕ} (S : Matrix (Fin l) (Fin d) ℝ)
    (idx : Fin l → Fin d)
    (hS : ∀ i j, S i j = if j = idx i then Real.sqrt ((d : ℝ) / (l : ℝ)) else 0)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin l) :
    S.toEuclideanLin v i = Real.sqrt ((d : ℝ) / (l : ℝ)) * v (idx i) := by
  change (S *ᵥ v.ofLp) i = _
  simp only [Matrix.mulVec, dotProduct, hS]
  rw [Finset.sum_eq_single (idx i)]
  · simp
  · intro j _ hj; simp [hj]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Every realization of an `l × d` scaled row-sampling matrix has
Euclidean operator norm at most `√d`. -/
theorem IsScaledSamplingLaw.opNorm_le {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsScaledSamplingLaw S P) (ω : Ω) :
    ‖S ω‖ ≤ Real.sqrt (d : ℝ) := by
  obtain ⟨hl1, -, idx, -, -, -, hS_eq⟩ := isScaledSamplingLaw_iff.mp hS
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_nonneg : (0 : ℝ) ≤ (d : ℝ) / (l : ℝ) := by positivity
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  have hnorm_sq :
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin l) (n := Fin d)).trans
          LinearMap.toContinuousLinearMap) (S ω) v‖ ^ 2 =
        ∑ i : Fin l, ((d : ℝ) / (l : ℝ)) * (v (idx i ω)) ^ 2 := by
    change ‖(S ω).toEuclideanLin v‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toEuclideanLin_scaledSampling_apply (S ω) (fun i' ↦ idx i' ω) (hS_eq ω) v i,
      Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hdiv_nonneg]
  rw [hnorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    ∑ i : Fin l, ((d : ℝ) / (l : ℝ)) * (v (idx i ω)) ^ 2
        ≤ ∑ _i : Fin l, ((d : ℝ) / (l : ℝ)) * ‖v‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ hdiv_nonneg
      rw [EuclideanSpace.norm_sq_eq, ← sq_abs, ← Real.norm_eq_abs]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ (idx i ω))
    _ = (d : ℝ) * ‖v‖ ^ 2 := by simp [← mul_assoc, mul_div_cancel₀ (d : ℝ) hl_ne]

/-- Unbiased squared-norm preservation in expectation for scaled row-sampling matrices: `𝔼[‖S
y‖₂²] = ‖y‖₂²` for every `y ∈ ℝᵈ`. -/
theorem IsScaledSamplingLaw.integral_norm_sq_eq {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : IsScaledSamplingLaw S P) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖(S ω).toEuclideanLin y‖ ^ 2 ∂P = ‖y‖ ^ 2 := by
  obtain ⟨hl1, hd1, idx, hidx_meas, -, hidx_prob, hS_eq⟩ := isScaledSamplingLaw_iff.mp hS
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_nonneg : (0 : ℝ) ≤ (d : ℝ) / (l : ℝ) := by positivity
  have hpoint :
      ∀ ω, ‖(S ω).toEuclideanLin y‖ ^ 2 =
        ∑ i : Fin l, ((d : ℝ) / (l : ℝ)) * (y (idx i ω)) ^ 2 := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toEuclideanLin_scaledSampling_apply (S ω) (fun i' ↦ idx i' ω) (hS_eq ω) y i,
      Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hdiv_nonneg]
  have hdecomp :
      ∀ (i : Fin l) (ω : Ω), (y (idx i ω)) ^ 2 =
        ∑ j : Fin d, Set.indicator {ω' | idx i ω' = j} (fun _ ↦ (y j) ^ 2) ω := by
    intro i ω
    rw [Finset.sum_eq_single (idx i ω)]
    · simp [Set.indicator_of_mem]
    · intro j _ hj; exact Set.indicator_of_notMem (by simp [Ne.symm hj]) _
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hint_ind : ∀ (i : Fin l) (j : Fin d),
      Integrable (Set.indicator {ω' | idx i ω' = j} (fun _ ↦ (y j) ^ 2)) P := fun i j ↦
    (integrable_const ((y j) ^ 2)).indicator ((hidx_meas i) (MeasurableSet.singleton j))
  have hint_sq : ∀ i : Fin l, Integrable (fun ω ↦ (y (idx i ω)) ^ 2) P := fun i ↦
    (funext (hdecomp i)) ▸ integrable_finsetSum Finset.univ fun j _ ↦ hint_ind i j
  have hrow_int : ∀ i : Fin l, ∫ ω, (y (idx i ω)) ^ 2 ∂P = (d : ℝ)⁻¹ * ‖y‖ ^ 2 := by
    intro i
    rw [funext (hdecomp i), integral_finsetSum Finset.univ fun j _ ↦ hint_ind i j]
    calc
      ∑ j : Fin d, ∫ ω, Set.indicator {ω' | idx i ω' = j} (fun _ ↦ (y j) ^ 2) ω ∂P
          = ∑ j : Fin d, (d : ℝ)⁻¹ * (y j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hm : MeasurableSet {ω' | idx i ω' = j} := (hidx_meas i) (MeasurableSet.singleton j)
        rw [integral_indicator_const _ hm, smul_eq_mul, hidx_prob i j]
      _ = (d : ℝ)⁻¹ * ‖y‖ ^ 2 := by
        rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hint_sq i).const_mul _]
  calc
    ∑ i : Fin l, ∫ ω, ((d : ℝ) / (l : ℝ)) * (y (idx i ω)) ^ 2 ∂P
        = ∑ _i : Fin l, ((d : ℝ) / (l : ℝ)) * ((d : ℝ)⁻¹ * ‖y‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hrow_int i]
    _ = ‖y‖ ^ 2 := by simp; field_simp [hl_ne, hd_ne]

/-! ### 3. Walsh–Hadamard, Rademacher, SRHT, and HRHT -/

private lemma natBitDot_comm (a b : ℕ) : natBitDot a b = natBitDot b a := by
  rw [natBitDot_def, natBitDot_def, max_comm]
  congr 1; ext t; simp [Bool.and_comm]

/-- The `d × d` normalized Walsh–Hadamard matrix is symmetric. -/
theorem walshHadamardMatrix_isSymm (d : ℕ) : (walshHadamardMatrix d).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, walshHadamardMatrix_apply, natBitDot_comm]

private lemma neg_one_pow_natBitDot_eq_prod {a q : ℕ} (ha : a < 2 ^ q) (b : ℕ) :
    (-1 : ℝ) ^ natBitDot a b =
      ∏ t ∈ Finset.range q, (if a.testBit t && b.testBit t then (-1 : ℝ) else 1) := by
  have hcard :
      natBitDot a b = ((Finset.range q).filter fun t ↦ a.testBit t && b.testBit t).card := by
    rw [natBitDot_def]; congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨-, hat, hbt⟩; refine ⟨?_, hat, hbt⟩
      by_contra hqt
      have hlt : a < 2 ^ t :=
        lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hqt))
      exact Bool.false_ne_true (Nat.testBit_lt_two_pow hlt ▸ hat)
    · rintro ⟨-, hat, hbt⟩; refine ⟨?_, hat, hbt⟩
      have ha_ge : 2 ^ t ≤ a := Nat.ge_two_pow_of_testBit hat
      have hmax_pos : max a b ≠ 0 := by have := Nat.two_pow_pos t; omega
      have hle := (Nat.le_log2 hmax_pos).mpr (le_trans ha_ge (le_max_left a b))
      omega
  rw [hcard, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma sum_walsh_signs_eq {q : ℕ} (i k : Fin (2 ^ q)) :
    ∑ j : Fin (2 ^ q), (-1 : ℝ) ^ natBitDot i.val j.val * (-1 : ℝ) ^ natBitDot k.val j.val =
      if i = k then (2 ^ q : ℝ) else 0 := by
  by_cases hik : i = k
  · subst hik
    have hterm : ∀ j : Fin (2 ^ q),
        (-1 : ℝ) ^ natBitDot i.val j.val * (-1 : ℝ) ^ natBitDot i.val j.val = 1 := fun _ ↦ by
      rw [← mul_pow]; norm_num
    simp [hterm]
  · simp only [hik, ↓reduceIte]
    have hex : ∃ t : ℕ, i.val.testBit t ≠ k.val.testBit t := by
      by_contra h; push Not at h; exact hik (Fin.ext (Nat.eq_of_testBit_eq h))
    obtain ⟨t, ht_ne⟩ := hex
    have ht_lt : t < q := by
      by_contra hqt
      have hi0 := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hqt)))
      have hk0 := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hqt)))
      exact ht_ne (hi0.trans hk0.symm)
    let φFun : Fin (2 ^ q) → Fin (2 ^ q) := fun j ↦
      ⟨j.val ^^^ 2 ^ t, Nat.xor_lt_two_pow j.isLt (Nat.pow_lt_pow_right (by omega) ht_lt)⟩
    have hφ_inv : Function.Involutive φFun := fun j ↦ by
      apply Fin.ext
      change (j.val ^^^ 2 ^ t) ^^^ 2 ^ t = j.val
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    let φ : Fin (2 ^ q) ≃ Fin (2 ^ q) := hφ_inv.toPerm
    let f : Fin (2 ^ q) → ℝ := fun j ↦
      (-1 : ℝ) ^ natBitDot i.val j.val * (-1 : ℝ) ^ natBitDot k.val j.val
    have hf_neg : ∀ j : Fin (2 ^ q), f (φ j) = -f j := by
      intro j
      change (-1 : ℝ) ^ natBitDot i.val (j.val ^^^ 2 ^ t) *
          (-1 : ℝ) ^ natBitDot k.val (j.val ^^^ 2 ^ t) =
        -((-1 : ℝ) ^ natBitDot i.val j.val * (-1 : ℝ) ^ natBitDot k.val j.val)
      rw [neg_one_pow_natBitDot_eq_prod i.isLt (j.val ^^^ 2 ^ t),
        neg_one_pow_natBitDot_eq_prod k.isLt (j.val ^^^ 2 ^ t),
        neg_one_pow_natBitDot_eq_prod i.isLt j.val,
        neg_one_pow_natBitDot_eq_prod k.isLt j.val,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have hmem : t ∈ Finset.range q := Finset.mem_range.mpr ht_lt
      rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
      have hother :
          ∏ s ∈ (Finset.range q).erase t,
              ((if i.val.testBit s && (j.val ^^^ 2 ^ t).testBit s then (-1 : ℝ) else 1) *
                (if k.val.testBit s && (j.val ^^^ 2 ^ t).testBit s then (-1 : ℝ) else 1)) =
            ∏ s ∈ (Finset.range q).erase t,
              ((if i.val.testBit s && j.val.testBit s then (-1 : ℝ) else 1) *
                (if k.val.testBit s && j.val.testBit s then (-1 : ℝ) else 1)) := by
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hbit : (j.val ^^^ 2 ^ t).testBit s = j.val.testBit s := by
          rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [Ne.symm (Finset.mem_erase.mp hs).1]
        rw [hbit]
      have hflip :
          (if i.val.testBit t && (j.val ^^^ 2 ^ t).testBit t then (-1 : ℝ) else 1) *
            (if k.val.testBit t && (j.val ^^^ 2 ^ t).testBit t then (-1 : ℝ) else 1) =
          -((if i.val.testBit t && j.val.testBit t then (-1 : ℝ) else 1) *
            (if k.val.testBit t && j.val.testBit t then (-1 : ℝ) else 1)) := by
        have hbit : (j.val ^^^ 2 ^ t).testBit t = !(j.val.testBit t) := by
          rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp
        rw [hbit]
        cases hi : i.val.testBit t <;> cases hk : k.val.testBit t <;> cases hj : j.val.testBit t
        all_goals simp_all
      rw [hother, hflip, neg_mul]
    have hsum_eq : ∑ j : Fin (2 ^ q), f j = ∑ j : Fin (2 ^ q), f (φ j) := (Equiv.sum_comp φ f).symm
    have hsum_neg : ∑ j : Fin (2 ^ q), f (φ j) = -(∑ j : Fin (2 ^ q), f j) := by
      simp_rw [hf_neg, Finset.sum_neg_distrib]
    linarith

/-- Orthogonality of the `2^q × 2^q` normalized Walsh–Hadamard matrix:
`H * Hᵀ = I`. -/
theorem walshHadamardMatrix_mul_transpose (q : ℕ) :
    walshHadamardMatrix (2 ^ q) * (walshHadamardMatrix (2 ^ q))ᵀ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hpow_pos : (0 : ℝ) < (2 ^ q : ℕ) := Nat.cast_pos.mpr (Nat.two_pow_pos q)
  have hsq : ((Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹) * ((Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹) =
      ((2 ^ q : ℕ) : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hpow_pos.le]
  calc
    ∑ j : Fin (2 ^ q),
        walshHadamardMatrix (2 ^ q) i j * (walshHadamardMatrix (2 ^ q))ᵀ j k
        = ((Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹ * (Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹) *
            ∑ j : Fin (2 ^ q),
              (-1 : ℝ) ^ natBitDot i.val j.val * (-1 : ℝ) ^ natBitDot k.val j.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.transpose_apply, walshHadamardMatrix_apply]; ring
    _ = ((2 ^ q : ℕ) : ℝ)⁻¹ * (if i = k then (2 ^ q : ℝ) else 0) := by
      rw [hsq, sum_walsh_signs_eq i k]
    _ = if i = k then 1 else 0 := by split_ifs <;> simp

/-- Orthogonality of the `2^q × 2^q` normalized Walsh–Hadamard matrix:
`Hᵀ * H = I`. -/
theorem walshHadamardMatrix_transpose_mul (q : ℕ) :
    (walshHadamardMatrix (2 ^ q))ᵀ * walshHadamardMatrix (2 ^ q) = 1 := by
  simpa [(walshHadamardMatrix_isSymm (2 ^ q)).eq] using walshHadamardMatrix_mul_transpose q

/-- Every `2^q × 2^q` normalized Walsh–Hadamard matrix lies in the real
orthogonal group `O(2^q)`. -/
theorem walshHadamardMatrix_mem_orthogonalGroup (q : ℕ) :
    walshHadamardMatrix (2 ^ q) ∈ Matrix.orthogonalGroup (Fin (2 ^ q)) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin (2 ^ q)) ℝ).mpr (walshHadamardMatrix_mul_transpose q)

/-- Every realization of a Rademacher sign diagonal matrix
lies in the real orthogonal group `O(d)`. -/
theorem IsRademacherDiagLaw.mem_orthogonalGroup {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {D : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hD : IsRademacherDiagLaw D P) (ω : Ω) :
    D ω ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  obtain ⟨ε, -, -, -, hD_eq⟩ := isRademacherDiagLaw_iff.mp hD
  rw [Matrix.mem_orthogonalGroup_iff, hD_eq ω, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with j
  cases ε j ω <;> norm_num

private lemma l2_opNorm_mul_orthogonal {l d : ℕ} (A : Matrix (Fin l) (Fin d) ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ‖A * Q‖ = ‖A‖ := by
  have hQ_norm : ‖Q‖ ≤ 1 := by
    have hQ_sq : ‖Q‖ * ‖Q‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ,
        ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
    nlinarith [norm_nonneg Q]
  have hQT_norm : ‖Qᵀ‖ ≤ 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose Q).le.trans hQ_norm
  refine le_antisymm ?_ ?_
  · exact (Matrix.l2_opNorm_mul A Q).trans
      ((mul_le_mul_of_nonneg_left hQ_norm (norm_nonneg A)).trans_eq (mul_one _))
  · have hA : A = (A * Q) * Qᵀ := by
      rw [Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ, Matrix.mul_one]
    exact (congrArg norm hA).le.trans ((Matrix.l2_opNorm_mul (A * Q) Qᵀ).trans
      ((mul_le_mul_of_nonneg_left hQT_norm (norm_nonneg (A * Q))).trans_eq (mul_one _)))

/-- Orthogonal invariance of the Euclidean operator norm for SRHT matrices:
there exists a scaled row-sampling matrix `Ss` on `(Ω, P)` such that `‖S ω‖ = ‖Ss ω‖` for every
`ω`. -/
theorem IsSRHTLaw.opNorm_eq {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsSRHTLaw S P) :
    ∃ Ss : Ω → Matrix (Fin l) (Fin d) ℝ,
      IsScaledSamplingLaw Ss P ∧ ∀ ω, ‖S ω‖ = ‖Ss ω‖ := by
  obtain ⟨-, ⟨q, rfl⟩, Ss, D, -, -, hSs, hD, -, hS_eq⟩ := isSRHTLaw_iff.mp hS
  refine ⟨Ss, hSs, fun ω ↦ ?_⟩
  rw [hS_eq ω, l2_opNorm_mul_orthogonal _ (hD.mem_orthogonalGroup ω),
    l2_opNorm_mul_orthogonal _ (walshHadamardMatrix_mem_orthogonalGroup q)]

/-- Every realization of an `l × d` SRHT matrix has Euclidean operator norm
at most `√d`. -/
theorem IsSRHTLaw.opNorm_le {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsSRHTLaw S P) (ω : Ω) :
    ‖S ω‖ ≤ Real.sqrt (d : ℝ) := by
  obtain ⟨Ss, hSs, hnorm⟩ := hS.opNorm_eq
  exact (hnorm ω).le.trans (hSs.opNorm_le ω)

/-- Orthogonal invariance of the Euclidean operator norm for HRHT matrices:
there exists an `s`-hashing or `s`-hashing variant matrix `Sh` on `(Ω, P)` such that
`‖S ω‖ = ‖Sh ω‖` for every `ω`. -/
theorem IsHRHTLaw.opNorm_eq {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsHRHTLaw (s := s) S P) :
    ∃ Sh : Ω → Matrix (Fin l) (Fin d) ℝ,
      (IsSHashingLaw (s := s) Sh P ∨ IsSHashingVariantLaw (s := s) Sh P) ∧
        ∀ ω, ‖S ω‖ = ‖Sh ω‖ := by
  obtain ⟨-, ⟨q, rfl⟩, Sh, D, -, -, hSh, hD, -, hS_eq⟩ := isHRHTLaw_iff.mp hS
  refine ⟨Sh, hSh, fun ω ↦ ?_⟩
  rw [hS_eq ω, l2_opNorm_mul_orthogonal _ (hD.mem_orthogonalGroup ω),
    l2_opNorm_mul_orthogonal _ (walshHadamardMatrix_mem_orthogonalGroup q)]

/-! ### 4. Haar Orthogonal and Scaled Haar Matrices -/

/-- Right-invariance of Haar-distributed orthogonal random matrices (`\label{def:haar}`, correcting
the typographical final `O` in `main.tex:1751` to `U`): `U O` has the same Haar law as `U` for
every fixed `O ∈ O(d)`. -/
theorem IsHaarOrthogonalLaw.mul_right {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {U : Ω → Matrix.orthogonalGroup (Fin d) ℝ} {P : Measure Ω}
    (hU : IsHaarOrthogonalLaw U P) (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    IsHaarOrthogonalLaw (fun ω ↦ U ω * O) P := by
  rw [isHaarOrthogonalLaw_iff] at hU ⊢
  exact (measurePreserving_mul_right (ProbabilityTheory.haarOrthogonalMeasure d) O).hasLaw.fun_comp
    hU

/-- Left-invariance of Haar-distributed orthogonal random matrices: `O U` has
the same Haar law as `U` for every fixed `O ∈ O(d)`. -/
theorem IsHaarOrthogonalLaw.mul_left {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {U : Ω → Matrix.orthogonalGroup (Fin d) ℝ} {P : Measure Ω}
    (hU : IsHaarOrthogonalLaw U P) (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    IsHaarOrthogonalLaw (fun ω ↦ O * U ω) P := by
  rw [isHaarOrthogonalLaw_iff] at hU ⊢
  exact (measurePreserving_mul_left (ProbabilityTheory.haarOrthogonalMeasure d) O).hasLaw.fun_comp
    hU

/-- Row orthogonality of scaled rectangular Haar matrices (`main.tex:1746,1758-1760`): every
realization of an `l × d` scaled Haar matrix satisfies `S ω * (S ω)ᵀ = (d / l) • I_l`. -/
theorem IsScaledHaarLaw.mul_transpose_eq {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsScaledHaarLaw S P) (ω : Ω) :
    S ω * (S ω)ᵀ = ((d : ℝ) / (l : ℝ)) • (1 : Matrix (Fin l) (Fin l) ℝ) := by
  obtain ⟨-, hld, U, -, hS_eq⟩ := isScaledHaarLaw_iff.mp hS
  let c : ℝ := Real.sqrt ((d : ℝ) / (l : ℝ))
  let B : Matrix (Fin l) (Fin d) ℝ :=
    (U ω : Matrix (Fin d) (Fin d) ℝ).submatrix (Fin.castLE hld) id
  have hBBT : B * Bᵀ = 1 := by
    ext i j
    have hU_orth := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (U ω).2
    have hentry := congrFun (congrFun hU_orth (Fin.castLE hld i)) (Fin.castLE hld j)
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry ⊢
    simpa [B, Matrix.submatrix_apply, Matrix.transpose_apply, Fin.castLE_inj] using hentry
  rw [hS_eq ω]
  change (c • B) * (c • B)ᵀ = ((d : ℝ) / (l : ℝ)) • 1
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hBBT,
    Real.mul_self_sqrt (by positivity)]

/-- Every realization of an `l × d` scaled Haar matrix (`main.tex:1758-1760`) has Euclidean
operator norm identically equal to `√(d / l)`. -/
theorem IsScaledHaarLaw.opNorm_eq {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsScaledHaarLaw S P) (ω : Ω) :
    ‖S ω‖ = Real.sqrt ((d : ℝ) / (l : ℝ)) := by
  obtain ⟨hl1, -, -, -, -⟩ := isScaledHaarLaw_iff.mp hS
  have : Nonempty (Fin l) := ⟨⟨0, hl1⟩⟩
  have hone_norm : ‖(1 : Matrix (Fin l) (Fin l) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    have hconst := pi_norm_const (ι := Fin l) (1 : ℝ)
    simp [hconst]
  have hdiv_nonneg : (0 : ℝ) ≤ (d : ℝ) / (l : ℝ) := by positivity
  have hsq : ‖S ω‖ * ‖S ω‖ = (d : ℝ) / (l : ℝ) := by
    have hT : ‖(S ω)ᵀ‖ = ‖S ω‖ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose (S ω)
    rw [← hT, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      hS.mul_transpose_eq ω, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiv_nonneg,
      hone_norm, mul_one]
  have hsq' : ‖S ω‖ ^ 2 = Real.sqrt ((d : ℝ) / (l : ℝ)) ^ 2 := by
    rw [sq, hsq, Real.sq_sqrt hdiv_nonneg]
  nlinarith [norm_nonneg (S ω), Real.sqrt_nonneg ((d : ℝ) / (l : ℝ))]

/-! ### 5. Concrete Probability-Space Existence Witnesses (Non-Vacuity) -/

private def uniformFintypeMeasure (α : Type) [MeasurableSpace α] [Fintype α] : Measure α :=
  ((Fintype.card α : ℝ≥0∞)⁻¹) • Measure.count

private instance instIsProbabilityMeasureUniformFintype (α : Type) [MeasurableSpace α]
    [Fintype α] [Nonempty α] :
    IsProbabilityMeasure (uniformFintypeMeasure α) where
  measure_univ := by
    rw [uniformFintypeMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

private lemma uniformFintypeMeasure_real_singleton (α : Type) [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (a : α) :
    (uniformFintypeMeasure α).real {a} = (Fintype.card α : ℝ)⁻¹ := by
  rw [Measure.real_def, uniformFintypeMeasure, smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private def uniformPiMeasure (ι α : Type) [Fintype ι] [MeasurableSpace α] [Fintype α] :
    Measure (ι → α) :=
  Measure.pi fun _ : ι ↦ uniformFintypeMeasure α

private instance instIsProbabilityMeasureUniformPi (ι α : Type) [Fintype ι]
    [MeasurableSpace α] [Fintype α] [Nonempty α] :
    IsProbabilityMeasure (uniformPiMeasure ι α) := by
  unfold uniformPiMeasure; infer_instance

private lemma iIndepFun_eval_uniformPiMeasure (ι α : Type) [Fintype ι]
    [MeasurableSpace α] [Fintype α] [Nonempty α] :
    iIndepFun (fun (i : ι) (ω : ι → α) ↦ ω i) (uniformPiMeasure ι α) :=
  ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι ↦ uniformFintypeMeasure α)
    (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

private lemma uniformPiMeasure_real_eval_eq (ι α : Type) [Fintype ι]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] [Nonempty α]
    (i : ι) (a : α) :
    (uniformPiMeasure ι α).real {ω : ι → α | ω i = a} = (Fintype.card α : ℝ)⁻¹ := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι ↦ uniformFintypeMeasure α) i
  have hpre : {ω : ι → α | ω i = a} = (Function.eval i) ⁻¹' ({a} : Set α) := rfl
  rw [uniformPiMeasure, hpre, Measure.real_def,
    hmp.measure_preimage (MeasurableSet.singleton a).nullMeasurableSet, ← Measure.real_def]
  exact uniformFintypeMeasure_real_singleton α a

/-- Non-vacuity witness for `IsScaledSamplingLaw` at `(l, d) = (2, 4)`. -/
theorem exists_isScaledSamplingLaw :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (S : Ω → Matrix (Fin 2) (Fin 4) ℝ),
      IsProbabilityMeasure P ∧ IsScaledSamplingLaw S P := by
  refine ⟨Fin 2 → Fin 4, inferInstance, uniformPiMeasure (Fin 2) (Fin 4),
    fun ω ↦ Matrix.of fun i j ↦ if j = ω i then Real.sqrt ((4 : ℝ) / (2 : ℝ)) else 0,
    inferInstance, ?_⟩
  rw [isScaledSamplingLaw_iff]
  refine ⟨by omega, by omega, fun i ω ↦ ω i, fun i ↦ measurable_pi_apply i,
    iIndepFun_eval_uniformPiMeasure (Fin 2) (Fin 4), fun i j ↦ ?_, fun _ _ _ ↦ rfl⟩
  simpa using uniformPiMeasure_real_eval_eq (Fin 2) (Fin 4) i j

/-- Non-vacuity witness for `IsSHashingLaw` at `(l, d, s) = (4, 4, 2)`. -/
theorem exists_isSHashingLaw :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (S : Ω → Matrix (Fin 4) (Fin 4) ℝ),
      IsProbabilityMeasure P ∧ IsSHashingLaw (s := 2) S P := by
  let α := {A : Finset (Fin 4) // A.card = 2} × (Fin 4 → Bool)
  have _ : Nonempty α := ⟨⟨⟨{0, 1}, by decide⟩, fun _ ↦ true⟩⟩
  have hcardA : Fintype.card {A : Finset (Fin 4) // A.card = 2} = Nat.choose 4 2 := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun A : Finset (Fin 4) ↦ A.card = 2) =
        (Finset.univ : Finset (Fin 4)).powersetCard 2 := by ext A; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcardα : (Fintype.card α : ℝ) = (Nat.choose 4 2 : ℝ) * (2 : ℝ) ^ 4 := by
    simp only [α, Fintype.card_prod, hcardA, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
  refine ⟨Fin 4 → α, inferInstance, uniformPiMeasure (Fin 4) α,
    fun ω ↦ Matrix.of fun i j ↦
      if i ∈ (ω j).1.1 then (if (ω j).2 i then (1 : ℝ) else -1) / Real.sqrt (2 : ℝ) else 0,
    inferInstance, ?_⟩
  rw [isSHashingLaw_iff]
  refine ⟨by omega, by omega, fun j ω ↦ (ω j).1, fun j i ω ↦ (ω j).2 i,
    fun j ↦ measurable_fst.comp (measurable_pi_apply j),
    fun j i ↦ (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply j)),
    by simpa using iIndepFun_eval_uniformPiMeasure (Fin 4) α, fun j A b ↦ ?_, fun _ _ _ ↦ rfl⟩
  have hset : {ω : Fin 4 → α | (ω j).1 = A ∧ ∀ i, (ω j).2 i = b i} =
      {ω : Fin 4 → α | ω j = (A, b)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [Prod.ext_iff, funext_iff]
  rw [hset, uniformPiMeasure_real_eval_eq (Fin 4) α j (A, b), hcardα]

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι α : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {π : Ω → Ω'} {f : ι → Ω' → α}
    (hmp : MeasurePreserving π P μ) (hf_meas : ∀ i, Measurable (f i)) (hi : iIndepFun f μ) :
    iIndepFun (fun i ω ↦ f i (π ω)) P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcomp : ∀ i, AEMeasurable (fun ω ↦ f i (π ω)) P :=
    fun i ↦ ((hf_meas i).comp hmp.measurable).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hcomp]
  have hmap_all : P.map (fun ω i ↦ f i (π ω)) = μ.map (fun ω' i ↦ f i ω') := by
    rw [← hmp.map_eq, Measure.map_map (measurable_pi_iff.mpr hf_meas) hmp.measurable]; rfl
  have hmap_each : ∀ i, P.map (fun ω ↦ f i (π ω)) = μ.map (f i) := fun i ↦ by
    rw [← hmp.map_eq, Measure.map_map (hf_meas i) hmp.measurable]; rfl
  simp_rw [hmap_all, hmap_each]
  exact (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hf_meas i).aemeasurable)).mp hi

/-- Non-vacuity witness for `IsSRHTLaw` at `(l, d) = (2, 4)`. -/
theorem exists_isSRHTLaw :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (S : Ω → Matrix (Fin 2) (Fin 4) ℝ),
      IsProbabilityMeasure P ∧ IsSRHTLaw S P := by
  let Ω₁ := Fin 2 → Fin 4
  let Ω₂ := Fin 4 → Bool
  let μ₁ : Measure Ω₁ := uniformPiMeasure (Fin 2) (Fin 4)
  let μ₂ : Measure Ω₂ := uniformPiMeasure (Fin 4) Bool
  let P : Measure (Ω₁ × Ω₂) := μ₁.prod μ₂
  let Ss₁ : Ω₁ → Matrix (Fin 2) (Fin 4) ℝ := fun ω₁ ↦
    Matrix.of fun i j ↦ if j = ω₁ i then Real.sqrt ((4 : ℝ) / (2 : ℝ)) else 0
  let D₂ : Ω₂ → Matrix (Fin 4) (Fin 4) ℝ := fun ω₂ ↦
    Matrix.diagonal fun j ↦ if ω₂ j then (1 : ℝ) else -1
  have hSs₁_meas : Measurable Ss₁ := Measurable.of_discrete
  have hD₂_meas : Measurable D₂ := Measurable.of_discrete
  refine ⟨Ω₁ × Ω₂, inferInstance, P,
    fun ω ↦ Ss₁ ω.1 * walshHadamardMatrix 4 * D₂ ω.2, inferInstance, ?_⟩
  rw [isSRHTLaw_iff]
  refine ⟨by omega, ⟨2, by norm_num⟩, fun ω ↦ Ss₁ ω.1, fun ω ↦ D₂ ω.2,
    hSs₁_meas.comp measurable_fst, hD₂_meas.comp measurable_snd, ?_, ?_,
    ProbabilityTheory.indepFun_prod hSs₁_meas hD₂_meas, fun _ ↦ rfl⟩
  · rw [isScaledSamplingLaw_iff]
    refine ⟨by omega, by omega, fun i ω ↦ ω.1 i,
      fun i ↦ (measurable_pi_apply i).comp measurable_fst,
      iIndepFun_comp_measurePreserving measurePreserving_fst (fun i ↦ measurable_pi_apply i)
        (iIndepFun_eval_uniformPiMeasure (Fin 2) (Fin 4)),
      fun i j ↦ ?_, fun _ _ _ ↦ rfl⟩
    have hmp : MeasurePreserving Prod.fst P μ₁ := measurePreserving_fst
    have hpre : {ω : Ω₁ × Ω₂ | ω.1 i = j} = Prod.fst ⁻¹' {ω₁ : Ω₁ | ω₁ i = j} := rfl
    have hm : MeasurableSet {ω₁ : Ω₁ | ω₁ i = j} := MeasurableSet.of_discrete
    rw [hpre, Measure.real_def, hmp.measure_preimage hm.nullMeasurableSet, ← Measure.real_def]
    simpa [μ₁] using uniformPiMeasure_real_eval_eq (Fin 2) (Fin 4) i j
  · rw [isRademacherDiagLaw_iff]
    refine ⟨fun j ω ↦ ω.2 j,
      fun j ↦ (measurable_pi_apply j).comp measurable_snd,
      iIndepFun_comp_measurePreserving measurePreserving_snd (fun j ↦ measurable_pi_apply j)
        (iIndepFun_eval_uniformPiMeasure (Fin 4) Bool),
      fun j b ↦ ?_, fun _ ↦ rfl⟩
    have hmp : MeasurePreserving Prod.snd P μ₂ := measurePreserving_snd
    have hpre : {ω : Ω₁ × Ω₂ | ω.2 j = b} = Prod.snd ⁻¹' {ω₂ : Ω₂ | ω₂ j = b} := rfl
    have hm : MeasurableSet {ω₂ : Ω₂ | ω₂ j = b} := MeasurableSet.of_discrete
    rw [hpre, Measure.real_def, hmp.measure_preimage hm.nullMeasurableSet, ← Measure.real_def]
    simpa [μ₂] using uniformPiMeasure_real_eval_eq (Fin 4) Bool j b

/-- Non-vacuity witness for `IsScaledHaarLaw` (`main.tex:1758-1760`) at `(l, d) = (2, 4)`. -/
theorem exists_isScaledHaarLaw :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (S : Ω → Matrix (Fin 2) (Fin 4) ℝ),
      IsProbabilityMeasure P ∧ IsScaledHaarLaw S P := by
  refine ⟨Matrix.orthogonalGroup (Fin 4) ℝ, inferInstance,
    ProbabilityTheory.haarOrthogonalMeasure 4,
    fun U ↦ Real.sqrt ((4 : ℝ) / (2 : ℝ)) •
      (U : Matrix (Fin 4) (Fin 4) ℝ).submatrix (Fin.castLE (by omega)) id,
    inferInstance, ?_⟩
  rw [isScaledHaarLaw_iff]
  refine ⟨by omega, by omega, id, ?_, fun _ ↦ rfl⟩
  rw [isHaarOrthogonalLaw_iff]
  exact HasLaw.id

end Papers.arxiv_2501_09734
