module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson, P.
   N. Smith, C. C. Pain, "Solving advection equations with reduction multigrids on GPUs",
   arXiv:2508.17517v3, https://arxiv.org/abs/2508.17517. Original paper copyright (c) 2025 the
   author(s) (UK Ministry of Defence © Crown owned copyright 2025/AWE), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Sum
public import Papers.arxiv_2508_17517.GmresPolynomials
public import Papers.arxiv_2508_17517.ReductionMultigrid
public import Papers.arxiv_2508_17517.SplittingCleanup

import PaperLib.NumericalAnalysis.LinearAlgebra.CompressedSparseRow

/-!
# AIRG Multigrid Hierarchy, Exact Limit Theorem, and Solve-Time Non-Storage

Formalization under standard Lean axioms of the AIRG (Approximate Ideal Restriction with GMRES
polynomials) + PMISR DDC level builder, multi-level V-cycle hierarchy, exact limit theorem, and
solve-time non-storage of `A_coarse` from Sections 2 and 3 of Dargaville, Smedley-Stevenson, Smith,
and Pain, "Solving advection equations with reduction multigrids on GPUs" (`arXiv:2508.17517v3`).

## Main declarations

1. **CF block reindexing and PMISR/DDC invertibility**: `cfEquiv`, `cfBlock₁₁`, `cfBlock₁₂`,
   `cfBlock₂₁`, `cfBlock₂₂`, `isUnit_cfBlock₁₁_of_isPMISRIndependent_zero`,
   `isUnit_cfBlock₁₁_ddcCleanupPass`, `isUnit_cfBlock₁₁_ddcCleanupStep_iterate`,
   `nnz_fromBlocks`, `nnz_eq_sum_cfBlocks`.
2. **AIRG level construction and GMRES exactness**: `restrictorRowMaxNorm`, `restrictorDrop`,
   `restrictorDrop_relative_witness`, `AirgLevel`, `airgBuildLevel`,
   `aeval_gmresInversePoly_eq_inv_of_smul_one`, `aeval_gmresInversePoly_eq_inv_of_cyclic`,
   `airgBuildLevel_Z_eq_ideal`, `airgBuildLevel_A_coarse_eq_schur`.
3. **AIRG hierarchy, undamped Richardson V-cycle, exact limit, and non-storage**: `AirgHierarchy`,
   `airgVCycleCorrection`, `airgVCycleStep`, `airgRichardsonIter`, `IsExactAirgHierarchy`,
   `airgVCycleCorrection_eq_inv_mulVec`, `airgVCycleStep_exact`,
   `airgVCycleStep_exact_of_zero_truncTol`, `AirgSolveData`, `toSolveData`,
   `airgVCycleCorrection_eq_solveDataCorrection`, `airgVCycleCorrection_eq_of_eq_ff_fc`.

## Source correspondence

- `paper.tex` (`arXiv:2508.17517v3`):
  - Sections 2.1–2.4: CF block operators, PMISR DDC cleanup, `airgBuildLevel`, matrix-free F-point
    smoothing, non-storage of `A_coarse` (`A_cc` and `A_cf`), and automatic truncation.
  - Section 3: Undamped Richardson outer iteration (`airgVCycleStep`, `airgRichardsonIter`).
-/

public section

open Polynomial

open scoped Matrix NNReal

namespace Papers.arxiv_2508_17517

/-! ### 1. CF Block Partitioning via `Equiv.sumCompl`, Invertibility, and `nnz` Splitting -/

section CFBlocks

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Explicit CF splitting bijection `F ⊕ ↥(Fᶜ) ≃ n` constructed via `Equiv.sumCompl`. -/
def cfEquiv (F : Finset n) : F ⊕ ↥(Fᶜ) ≃ n :=
  (Equiv.sumCongr (Equiv.refl F) (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)).trans
    (Equiv.sumCompl (· ∈ F))

/-- Definitional expansion of `cfEquiv`. -/
theorem cfEquiv_def (F : Finset n) :
    cfEquiv F =
      (Equiv.sumCongr (Equiv.refl F) (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)).trans
        (Equiv.sumCompl (· ∈ F)) :=
  by rfl

@[simp, grind =] theorem cfEquiv_inl (F : Finset n) (i : F) :
    cfEquiv F (Sum.inl i) = i.1 := by rfl

@[simp, grind =] theorem cfEquiv_inr (F : Finset n) (j : ↥(Fᶜ)) :
    cfEquiv F (Sum.inr j) = j.1 := by rfl

@[simp, grind =] theorem cfEquiv_symm_of_mem {F : Finset n} {x : n} (hx : x ∈ F) :
    (cfEquiv F).symm x = Sum.inl ⟨x, hx⟩ := by
  rw [cfEquiv_def, Equiv.symm_trans_apply, Equiv.sumCompl_symm_apply_of_pos hx]; rfl

@[simp, grind =] theorem cfEquiv_symm_of_notMem {F : Finset n} {x : n} (hx : x ∉ F) :
    (cfEquiv F).symm x = Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩ := by
  rw [cfEquiv_def, Equiv.symm_trans_apply, Equiv.sumCompl_symm_apply_of_neg hx]; rfl

/-- Fine-fine diagonal block `A_ff` of `A` induced by `cfEquiv F`. -/
def cfBlock₁₁ {R : Type*} (A : Matrix n n R) (F : Finset n) : Matrix F F R :=
  (A.submatrix (cfEquiv F) (cfEquiv F)).toBlocks₁₁

/-- Fine-coarse coupling block `A_fc` of `A` induced by `cfEquiv F`. -/
def cfBlock₁₂ {R : Type*} (A : Matrix n n R) (F : Finset n) : Matrix F ↥(Fᶜ) R :=
  (A.submatrix (cfEquiv F) (cfEquiv F)).toBlocks₁₂

/-- Coarse-fine coupling block `A_cf` of `A` induced by `cfEquiv F`. -/
def cfBlock₂₁ {R : Type*} (A : Matrix n n R) (F : Finset n) : Matrix ↥(Fᶜ) F R :=
  (A.submatrix (cfEquiv F) (cfEquiv F)).toBlocks₂₁

/-- Coarse-coarse diagonal block `A_cc` of `A` induced by `cfEquiv F`. -/
def cfBlock₂₂ {R : Type*} (A : Matrix n n R) (F : Finset n) : Matrix ↥(Fᶜ) ↥(Fᶜ) R :=
  (A.submatrix (cfEquiv F) (cfEquiv F)).toBlocks₂₂

@[simp, grind =] theorem cfBlock₁₁_apply {R : Type*} (A : Matrix n n R) (F : Finset n)
    (i j : F) : cfBlock₁₁ A F i j = A i.1 j.1 := by rfl

@[simp, grind =] theorem cfBlock₁₂_apply {R : Type*} (A : Matrix n n R) (F : Finset n)
    (i : F) (j : ↥(Fᶜ)) : cfBlock₁₂ A F i j = A i.1 j.1 := by rfl

@[simp, grind =] theorem cfBlock₂₁_apply {R : Type*} (A : Matrix n n R) (F : Finset n)
    (i : ↥(Fᶜ)) (j : F) : cfBlock₂₁ A F i j = A i.1 j.1 := by rfl

@[simp, grind =] theorem cfBlock₂₂_apply {R : Type*} (A : Matrix n n R) (F : Finset n)
    (i j : ↥(Fᶜ)) : cfBlock₂₂ A F i j = A i.1 j.1 := by rfl

/-- `cfBlock₁₁ A F` coincides identically with `fineSubmatrix A F`. -/
theorem cfBlock₁₁_eq_fineSubmatrix (A : Matrix n n ℝ) (F : Finset n) :
    cfBlock₁₁ A F = fineSubmatrix A F := by
  ext i j; simp [cfBlock₁₁_apply, fineSubmatrix_apply]

/-- Reassembling the four CF blocks recovers `A.submatrix (cfEquiv F) (cfEquiv F)`. -/
theorem cfMatrix_cfBlocks {R : Type*} (A : Matrix n n R) (F : Finset n) :
    cfMatrix (cfBlock₁₁ A F) (cfBlock₁₂ A F) (cfBlock₂₁ A F) (cfBlock₂₂ A F) =
      A.submatrix (cfEquiv F) (cfEquiv F) := by
  rw [cfMatrix_def]
  exact Matrix.fromBlocks_toBlocks (A.submatrix (cfEquiv F) (cfEquiv F))

/-- Threshold-`0` PMISR independence makes `cfBlock₁₁ A F` diagonal. -/
theorem isDiag_cfBlock₁₁_of_isPMISRIndependent_zero {A : Matrix n n ℝ} {F : Finset n}
    (hF : IsPMISRIndependent A 0 F) : (cfBlock₁₁ A F).IsDiag := by
  rw [cfBlock₁₁_eq_fineSubmatrix]; exact isDiag_fineSubmatrix_of_isPMISRIndependent_zero hF

/-- Threshold-`0` PMISR independence with nonzero diagonal entries yields
`IsUnit (cfBlock₁₁ A F)`. -/
theorem isUnit_cfBlock₁₁_of_isPMISRIndependent_zero {A : Matrix n n ℝ} {F : Finset n}
    (hF : IsPMISRIndependent A 0 F) (hdiag : ∀ i ∈ F, A i i ≠ 0) :
    IsUnit (cfBlock₁₁ A F) := by
  rw [cfBlock₁₁_eq_fineSubmatrix]; exact isUnit_fineSubmatrix_of_isPMISRIndependent_zero hF hdiag

/-- One DDC cleanup pass with `1 ≤ τ` yields `IsUnit (cfBlock₁₁ A (ddcCleanupPass A F τ))`. -/
theorem isUnit_cfBlock₁₁_ddcCleanupPass (A : Matrix n n ℝ) (F : Finset n) {τ : ℝ}
    (hτ : 1 ≤ τ) : IsUnit (cfBlock₁₁ A (ddcCleanupPass A F τ)) := by
  rw [cfBlock₁₁_eq_fineSubmatrix]; exact isUnit_fineSubmatrix_ddcCleanupPass A F hτ

/-- One DDC cleanup pass preserves PMISR independence at any threshold `θ`. -/
theorem isPMISRIndependent_ddcCleanupPass {A : Matrix n n ℝ} {θ : ℝ} {F : Finset n}
    (hF : IsPMISRIndependent A θ F) (τ : ℝ) :
    IsPMISRIndependent A θ (ddcCleanupPass A F τ) :=
  hF.subset (ddcCleanupPass_subset A F τ)

/-- Iterating `ddcCleanupStep A k` (`1 ≤ k`) at least `F.card` times yields
`IsUnit (cfBlock₁₁ A _)`. -/
theorem isUnit_cfBlock₁₁_ddcCleanupStep_iterate (A : Matrix n n ℝ) {k : ℕ} (hk : 1 ≤ k)
    (F : Finset n) {m : ℕ} (hm : F.card ≤ m) :
    IsUnit (cfBlock₁₁ A ((ddcCleanupStep A k)^[m] F)) := by
  rw [cfBlock₁₁_eq_fineSubmatrix]; exact ddcCleanupStep_iterate_isUnit A hk F hm

/-- Iterating `ddcCleanupStep A k` preserves PMISR independence at any threshold `θ`. -/
theorem isPMISRIndependent_ddcCleanupStep_iterate {A : Matrix n n ℝ} {θ : ℝ} {F : Finset n}
    (hF : IsPMISRIndependent A θ F) (k m : ℕ) :
    IsPMISRIndependent A θ ((ddcCleanupStep A k)^[m] F) :=
  hF.subset (ddcCleanupStep_iterate_subset A k F m)

end CFBlocks

section NnzDecomposition

/-- Exact `Matrix.nnz` additivity over a `2 × 2` block matrix `Matrix.fromBlocks`. -/
theorem nnz_fromBlocks {F C R : Type*} [Zero R] [Finite F] [Finite C]
    (M₁₁ : Matrix F F R) (M₁₂ : Matrix F C R) (M₂₁ : Matrix C F R) (M₂₂ : Matrix C C R) :
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).nnz = M₁₁.nnz + M₁₂.nnz + M₂₁.nnz + M₂₂.nnz := by
  let f₁₁ : F × F → (F ⊕ C) × (F ⊕ C) := fun p ↦ (Sum.inl p.1, Sum.inl p.2)
  let f₁₂ : F × C → (F ⊕ C) × (F ⊕ C) := fun p ↦ (Sum.inl p.1, Sum.inr p.2)
  let f₂₁ : C × F → (F ⊕ C) × (F ⊕ C) := fun p ↦ (Sum.inr p.1, Sum.inl p.2)
  let f₂₂ : C × C → (F ⊕ C) × (F ⊕ C) := fun p ↦ (Sum.inr p.1, Sum.inr p.2)
  have hi₁₁ : Function.Injective f₁₁ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [f₁₁, Prod.mk.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 h.2
  have hi₁₂ : Function.Injective f₁₂ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [f₁₂, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2
  have hi₂₁ : Function.Injective f₂₁ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [f₂₁, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 h.2
  have hi₂₂ : Function.Injective f₂₂ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [f₂₂, Prod.mk.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2
  let S₁₁ := f₁₁ '' M₁₁.supportPattern
  let S₁₂ := f₁₂ '' M₁₂.supportPattern
  let S₂₁ := f₂₁ '' M₂₁.supportPattern
  let S₂₂ := f₂₂ '' M₂₂.supportPattern
  have hsupp : (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).supportPattern = S₁₁ ∪ S₁₂ ∪ S₂₁ ∪ S₂₂ := by
    ext ⟨(i | i), (j | j)⟩ <;> simp [S₁₁, S₁₂, S₂₁, S₂₂, f₁₁, f₁₂, f₂₁, f₂₂]
  have hd₁ : Disjoint S₁₁ S₁₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; simp [f₁₁, f₁₂] at h
  have hd₂ : Disjoint (S₁₁ ∪ S₁₂) S₂₁ := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [f₁₁, f₁₂, f₂₁] at h
  have hd₃ : Disjoint (S₁₁ ∪ S₁₂ ∪ S₂₁) S₂₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> simp [f₁₁, f₁₂, f₂₁, f₂₂] at h
  rw [Matrix.nnz_def, hsupp,
    Set.ncard_union_eq hd₃ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd₂ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd₁ (Set.toFinite _) (Set.toFinite _)]
  simp only [S₁₁, S₁₂, S₂₁, S₂₂,
    Set.ncard_image_of_injective _ hi₁₁, Set.ncard_image_of_injective _ hi₁₂,
    Set.ncard_image_of_injective _ hi₂₁, Set.ncard_image_of_injective _ hi₂₂, Matrix.nnz_def]

/-- Exact `Matrix.nnz` additivity over `cfMatrix`. -/
theorem nnz_cfMatrix {F C R : Type*} [Zero R] [Finite F] [Finite C]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R) :
    (cfMatrix A_ff A_fc A_cf A_cc).nnz = A_ff.nnz + A_fc.nnz + A_cf.nnz + A_cc.nnz := by
  rw [cfMatrix_def]; exact nnz_fromBlocks A_ff A_fc A_cf A_cc

/-- Exact block partition formula for `A.nnz` relative to any CF splitting `F : Finset n`. -/
theorem nnz_eq_sum_cfBlocks {n R : Type*} [Zero R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (F : Finset n) :
    A.nnz = (cfBlock₁₁ A F).nnz + (cfBlock₁₂ A F).nnz +
      (cfBlock₂₁ A F).nnz + (cfBlock₂₂ A F).nnz := by
  have h1 : A.nnz = (A.submatrix (cfEquiv F) (cfEquiv F)).nnz :=
    (Matrix.nnz_submatrix_equiv A (cfEquiv F) (cfEquiv F)).symm
  rw [h1, ← cfMatrix_cfBlocks A F, nnz_cfMatrix]

end NnzDecomposition

/-! ### 2. AIRG Level Construction and Exact GMRES Matrix-Inverse Lemmas -/

section GmresExactInversion

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inv_smul_one_eq {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix I I ℝ))⁻¹ = c⁻¹ • (1 : Matrix I I ℝ) :=
  Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul,
    Matrix.one_mul])

/-- Evaluating a real polynomial `q` at `c • 1` yields `(q.eval c) • 1`. -/
theorem aeval_smul_one_eq (c : ℝ) (q : ℝ[X]) :
    aeval (c • (1 : Matrix I I ℝ)) q = (q.eval c) • (1 : Matrix I I ℝ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, add_smul, hp, hq]
  | monomial k a =>
      simp only [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_pow,
        one_pow, smul_mul_smul_comm, Matrix.mul_one, mul_comm a]

/-- When `c ≠ 0`, `1 ≤ m`, and `b ≠ 0`, `gmresInversePoly (c • 1) b m` recovers `(c • 1)⁻¹` as
a matrix operator. -/
theorem aeval_gmresInversePoly_eq_inv_of_smul_one {c : ℝ} (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    aeval (c • (1 : Matrix I I ℝ)) (gmresInversePoly (c • 1) b m) =
      (c • (1 : Matrix I I ℝ))⁻¹ := by
  have hvec := aeval_mulVec_gmresInversePoly_eq_inv_of_smul_one hc hm b
  set q := gmresInversePoly (c • (1 : Matrix I I ℝ)) b m
  rw [aeval_smul_one_eq, inv_smul_one_eq hc] at hvec ⊢
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hvec
  have hbo : b.ofLp ≠ 0 := fun h0 ↦ hb (WithLp.ofLp_injective 2 h0)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hbo
  rw [mul_right_cancel₀ hi (congr_fun hvec i)]

/-- On any `Subsingleton` index type, `aeval A (gmresInversePoly A b m) = A⁻¹` whenever `IsUnit A`,
`1 ≤ m`, and `Nonempty I → b ≠ 0`. -/
theorem aeval_gmresInversePoly_eq_inv_of_subsingleton [Subsingleton I] {A : Matrix I I ℝ}
    (hA : IsUnit A) {b : EuclideanSpace ℝ I} {m : ℕ} (hm : 1 ≤ m) (hb : Nonempty I → b ≠ 0) :
    aeval A (gmresInversePoly A b m) = A⁻¹ := by
  rcases isEmpty_or_nonempty I with hE | hne
  · exact Subsingleton.elim _ _
  · obtain ⟨i₀⟩ := hne
    have hAeq : A = A i₀ i₀ • (1 : Matrix I I ℝ) := by
      ext i j
      have hi : i = i₀ := Subsingleton.elim i i₀
      have hj : j = i₀ := Subsingleton.elim j i₀
      subst hi hj
      simp
    have hdiag : A i₀ i₀ ≠ 0 := fun h0 ↦ by
      obtain ⟨B, hB⟩ := isUnit_iff_exists_inv.mp hA
      have h1 := congr_fun (congr_fun hB i₀) i₀
      have hA0 : A = 0 := by rw [hAeq, h0, zero_smul]
      simp [hA0] at h1
    rw [hAeq]
    exact aeval_gmresInversePoly_eq_inv_of_smul_one hdiag hm (hb ⟨i₀⟩)

private lemma mul_aeval_eq_aeval_mul (A : Matrix I I ℝ) (p q : ℝ[X]) :
    aeval A p * aeval A q = aeval A q * aeval A p := by
  rw [← map_mul, mul_comm p q, map_mul]

private lemma inv_mul_aeval_eq_aeval_mul_inv {A : Matrix I I ℝ} (hA : IsUnit A) (p : ℝ[X]) :
    A⁻¹ * aeval A p = aeval A p * A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hcomm : A * aeval A p = aeval A p * A := by
    simpa [aeval_X] using mul_aeval_eq_aeval_mul A X p
  calc
    A⁻¹ * aeval A p = A⁻¹ * (aeval A p * (A * A⁻¹)) := by
      rw [Matrix.mul_nonsing_inv A hdet, Matrix.mul_one]
    _ = A⁻¹ * (A * aeval A p) * A⁻¹ := by simp only [Matrix.mul_assoc, hcomm]
    _ = aeval A p * A⁻¹ := by
      rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

/-- **Cyclic-vector matrix inversion**: if `b` is cyclic for an invertible matrix `A` and
`Fintype.card I ≤ m`, then `aeval A (gmresInversePoly A b m) = A⁻¹`. -/
theorem aeval_gmresInversePoly_eq_inv_of_cyclic {A : Matrix I I ℝ} (hA : IsUnit A)
    {b : EuclideanSpace ℝ I} {m : ℕ} (hm : Fintype.card I ≤ m)
    (hcyc : ∀ v : I → ℝ, ∃ p : ℝ[X], (aeval A p) *ᵥ b.ofLp = v) :
    aeval A (gmresInversePoly A b m) = A⁻¹ := by
  have hcol : ∀ v : I → ℝ, (aeval A (gmresInversePoly A b m)) *ᵥ v = A⁻¹ *ᵥ v := by
    intro v
    obtain ⟨p, rfl⟩ := hcyc v
    have hbase := aeval_mulVec_gmresInversePoly_eq_inv_of_card_le hA b hm
    calc
      (aeval A (gmresInversePoly A b m)) *ᵥ ((aeval A p) *ᵥ b.ofLp)
          = (aeval A p * aeval A (gmresInversePoly A b m)) *ᵥ b.ofLp := by
        rw [Matrix.mulVec_mulVec, mul_aeval_eq_aeval_mul]
      _ = (aeval A p) *ᵥ (A⁻¹ *ᵥ b.ofLp) := by
        rw [← Matrix.mulVec_mulVec, hbase]
      _ = (A⁻¹ * aeval A p) *ᵥ b.ofLp := by
        rw [Matrix.mulVec_mulVec, inv_mul_aeval_eq_aeval_mul_inv hA p]
      _ = A⁻¹ *ᵥ ((aeval A p) *ᵥ b.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
  ext i j
  simpa using congr_fun (hcol (Pi.single j 1)) i

end GmresExactInversion

section AirgLevelBuild

/-- Row `ℓ_∞` magnitude of the assembled restrictor `[Z  I]`, defined for row `i` as
`max 1 (max_j ‖Z i j‖)` (incorporating the unit diagonal entry of the C-point identity block). -/
noncomputable def restrictorRowMaxNorm {m n : Type*} [Fintype n] (Z : Matrix m n ℝ) (i : m) :
    ℝ :=
  max (1 : ℝ) (((Finset.univ.sup fun j ↦ ‖Z i j‖₊ : ℝ≥0) : ℝ))

/-- Definitional expansion of `restrictorRowMaxNorm`. -/
theorem restrictorRowMaxNorm_def {m n : Type*} [Fintype n] (Z : Matrix m n ℝ) (i : m) :
    restrictorRowMaxNorm Z i =
      max (1 : ℝ) (((Finset.univ.sup fun j ↦ ‖Z i j‖₊ : ℝ≥0) : ℝ)) := by rfl

/-- `restrictorRowMaxNorm Z i` is always at least `1`. -/
theorem one_le_restrictorRowMaxNorm {m n : Type*} [Fintype n] (Z : Matrix m n ℝ) (i : m) :
    1 ≤ restrictorRowMaxNorm Z i :=
  le_max_left _ _

/-- `restrictorRowMaxNorm Z i` is always nonnegative. -/
theorem restrictorRowMaxNorm_nonneg {m n : Type*} [Fintype n] (Z : Matrix m n ℝ) (i : m) :
    0 ≤ restrictorRowMaxNorm Z i :=
  zero_le_one.trans (one_le_restrictorRowMaxNorm Z i)

/-- Every entry norm `‖Z i j‖` is bounded above by `restrictorRowMaxNorm Z i`. -/
theorem norm_le_restrictorRowMaxNorm {m n : Type*} [Fintype n] (Z : Matrix m n ℝ)
    (i : m) (j : n) : ‖Z i j‖ ≤ restrictorRowMaxNorm Z i := by
  refine le_trans ?_ (le_max_right _ _)
  exact_mod_cast Finset.le_sup (f := fun k ↦ ‖Z i k‖₊) (Finset.mem_univ j)

/-- For `1 ≤ r`, `restrictorRowMaxNorm Z i ≤ r` iff every entry norm `‖Z i j‖` in row `i` is
`≤ r`. -/
theorem restrictorRowMaxNorm_le_iff {m n : Type*} [Fintype n] (Z : Matrix m n ℝ) (i : m)
    {r : ℝ} (hr : 1 ≤ r) :
    restrictorRowMaxNorm Z i ≤ r ↔ ∀ j, ‖Z i j‖ ≤ r := by
  let r0 : ℝ≥0 := ⟨r, zero_le_one.trans hr⟩
  have hcoe : (r0 : ℝ) = r := rfl
  rw [restrictorRowMaxNorm_def, max_le_iff, and_iff_right hr, ← hcoe, NNReal.coe_le_coe,
    Finset.sup_le_iff]
  exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- Entrywise relative drop tolerance on a rectangular restriction block `Z : Matrix m n ℝ`,
zeroing entries satisfying `‖Z i j‖ < τ_r * restrictorRowMaxNorm Z i`. -/
noncomputable def restrictorDrop {m n : Type*} [Fintype n] (Z : Matrix m n ℝ) (τ_r : ℝ) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ if ‖Z i j‖ < τ_r * restrictorRowMaxNorm Z i then 0 else Z i j

/-- Definitional expansion of `restrictorDrop`. -/
theorem restrictorDrop_def {m n : Type*} [Fintype n] (Z : Matrix m n ℝ) (τ_r : ℝ) :
    restrictorDrop Z τ_r =
      Matrix.of fun i j ↦ if ‖Z i j‖ < τ_r * restrictorRowMaxNorm Z i then 0 else Z i j := by rfl

@[simp, grind =] theorem restrictorDrop_apply {m n : Type*} [Fintype n] (Z : Matrix m n ℝ)
    (τ_r : ℝ) (i : m) (j : n) :
    restrictorDrop Z τ_r i j =
      if ‖Z i j‖ < τ_r * restrictorRowMaxNorm Z i then 0 else Z i j := by rfl

/-- Any nonpositive relative drop tolerance `τ_r ≤ 0` leaves `Z` unchanged. -/
theorem restrictorDrop_of_nonpos {m n : Type*} [Fintype n] (Z : Matrix m n ℝ) {τ_r : ℝ}
    (hτ : τ_r ≤ 0) :
    restrictorDrop Z τ_r = Z := by
  ext i j
  have hle : τ_r * restrictorRowMaxNorm Z i ≤ ‖Z i j‖ :=
    (mul_nonpos_of_nonpos_of_nonneg hτ (restrictorRowMaxNorm_nonneg Z i)).trans (norm_nonneg _)
  rw [restrictorDrop_apply, ite_eq_right (not_lt.mpr hle)]

/-- Entries strictly below the row-relative threshold `τ_r * restrictorRowMaxNorm Z i` are
zeroed. -/
theorem restrictorDrop_eq_zero_of_lt {m n : Type*} [Fintype n] (Z : Matrix m n ℝ) (τ_r : ℝ)
    {i : m} {j : n} (hlt : ‖Z i j‖ < τ_r * restrictorRowMaxNorm Z i) :
    restrictorDrop Z τ_r i j = 0 := by
  rw [restrictorDrop_apply, ite_eq_left hlt]

/-- Entries at or above the row-relative threshold `τ_r * restrictorRowMaxNorm Z i` are
preserved. -/
theorem restrictorDrop_eq_self_of_le {m n : Type*} [Fintype n] (Z : Matrix m n ℝ) (τ_r : ℝ)
    {i : m} {j : n} (hle : τ_r * restrictorRowMaxNorm Z i ≤ ‖Z i j‖) :
    restrictorDrop Z τ_r i j = Z i j := by
  rw [restrictorDrop_apply, ite_eq_right (not_lt.mpr hle)]

/-- Dropping entries does not expand the support pattern of `Z`. -/
theorem supportPattern_restrictorDrop_subset {m n : Type*} [Fintype n] (Z : Matrix m n ℝ)
    (τ_r : ℝ) :
    (restrictorDrop Z τ_r).supportPattern ⊆ Z.supportPattern := by
  rintro ⟨i, j⟩ hij
  rw [Matrix.mem_supportPattern_iff, restrictorDrop_apply] at hij
  split_ifs at hij with h
  · exact False.elim (hij rfl)
  · exact hij

/-- Dropping entries cannot increase `Z.nnz`. -/
theorem nnz_restrictorDrop_le {m n : Type*} [Finite m] [Fintype n] (Z : Matrix m n ℝ)
    (τ_r : ℝ) :
    (restrictorDrop Z τ_r).nnz ≤ Z.nnz :=
  Set.ncard_le_ncard (supportPattern_restrictorDrop_subset Z τ_r) (Set.toFinite _)

/-- **Scale-relativity witness for `restrictorDrop`**: on `Z = Matrix.of ![![10, 1], ![1, 1]]` at
`τ_r = 1 / 2`, entry `(0, 1) = 1` is dropped (`< 5 = (1 / 2) * 10`) while entry `(1, 1) = 1` is
preserved (`≥ 1 / 2 = (1 / 2) * 1`). -/
theorem restrictorDrop_relative_witness :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(10 : ℝ), 1], ![1, 1]]
    restrictorRowMaxNorm Z 0 = 10 ∧
      restrictorRowMaxNorm Z 1 = 1 ∧
      restrictorDrop Z (1 / 2) = Matrix.of ![![(10 : ℝ), 0], ![1, 1]] ∧
      restrictorDrop Z (1 / 2) 0 1 = 0 ∧
      restrictorDrop Z (1 / 2) 1 1 = 1 := by
  intro Z
  have h0 : restrictorRowMaxNorm Z 0 = 10 := by
    refine le_antisymm
      ((restrictorRowMaxNorm_le_iff Z 0 (by norm_num)).mpr fun j ↦ by fin_cases j <;> norm_num [Z])
      ?_
    simpa [Z] using norm_le_restrictorRowMaxNorm Z 0 0
  have h1 : restrictorRowMaxNorm Z 1 = 1 := by
    refine le_antisymm
      ((restrictorRowMaxNorm_le_iff Z 1 le_rfl).mpr fun j ↦ by fin_cases j <;> norm_num [Z])
      (one_le_restrictorRowMaxNorm Z 1)
  have hdrop : restrictorDrop Z (1 / 2) = Matrix.of ![![(10 : ℝ), 0], ![1, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Z] using restrictorDrop_eq_self_of_le Z (1 / 2) (i := 0) (j := 0)
        (by rw [h0]; norm_num [Z])
    · simpa [Z] using restrictorDrop_eq_zero_of_lt Z (1 / 2) (i := 0) (j := 1)
        (by rw [h0]; norm_num [Z])
    · simpa [Z] using restrictorDrop_eq_self_of_le Z (1 / 2) (i := 1) (j := 0)
        (by rw [h1]; norm_num [Z])
    · simpa [Z] using restrictorDrop_eq_self_of_le Z (1 / 2) (i := 1) (j := 1)
        (by rw [h1]; norm_num [Z])
  refine ⟨h0, h1, hdrop, ?_, ?_⟩
  · rw [hdrop]; simp
  · rw [hdrop]; simp

/-- Output operators constructed at a single AIRG multigrid level for `A : Matrix n n ℝ` and
CF splitting `F : Finset n`. -/
structure AirgLevel {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (F : Finset n) where
  /-- Degree-`< m_f` GMRES polynomial approximating `A_ff⁻¹`. -/
  qf : ℝ[X]
  /-- Matrix-free F-point smoother operator `q_f(A_ff)`. -/
  bSmooth : Matrix F F ℝ
  /-- Assembled fixed-sparsity inverse approximation `bHat ≈ A_ff⁻¹`. -/
  bHat : Matrix F F ℝ
  /-- Approximate ideal restriction block `Z ≈ -A_cf * A_ff⁻¹`. -/
  Z : Matrix ↥(Fᶜ) F ℝ
  /-- Classical one-point prolongation matrix `[0; I]`. -/
  P : Matrix (F ⊕ ↥(Fᶜ)) ↥(Fᶜ) ℝ
  /-- Coarse-grid Petrov–Galerkin operator `aCoarse` (exact or lumped/dropped). -/
  aCoarse : Matrix ↥(Fᶜ) ↥(Fᶜ) ℝ

/-- Construct one AIRG level for `A : Matrix n n ℝ` from CF splitting `F`, polynomial setup
right-hand side `b_f`, Krylov step count `m_f`, and relative drop tolerances `τ_r, τ_a`. -/
noncomputable def airgBuildLevel {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (F : Finset n) (b_f : EuclideanSpace ℝ F) (m_f : ℕ) (τ_r τ_a : ℝ) : AirgLevel A F :=
  let A_ff := cfBlock₁₁ A F
  let A_fc := cfBlock₁₂ A F
  let A_cf := cfBlock₂₁ A F
  let A_cc := cfBlock₂₂ A F
  let q_f := gmresInversePoly A_ff b_f m_f
  let B_smooth := aeval A_ff q_f
  let B_hat := fixedSparsityPolyApprox A_ff q_f m_f
  let Z := restrictorDrop (approxIdealRestrictionBlock A_cf B_hat) τ_r
  let P := onePointProlongation F ↥(Fᶜ) ℝ
  let A_coarse := lumpedMatrixDrop (coarseGalerkinOp A_ff A_fc A_cf A_cc 0 Z) τ_a
  { qf := q_f, bSmooth := B_smooth, bHat := B_hat, Z := Z, P := P, aCoarse := A_coarse }

section BuildLevelLemmas

variable {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (F : Finset n)
  (b_f : EuclideanSpace ℝ F) (m_f : ℕ) (τ_r τ_a : ℝ)

@[simp] theorem airgBuildLevel_q_f :
    (airgBuildLevel A F b_f m_f τ_r τ_a).qf = gmresInversePoly (cfBlock₁₁ A F) b_f m_f := by rfl

@[simp] theorem airgBuildLevel_B_smooth :
    (airgBuildLevel A F b_f m_f τ_r τ_a).bSmooth =
      aeval (cfBlock₁₁ A F) (gmresInversePoly (cfBlock₁₁ A F) b_f m_f) := by rfl

@[simp] theorem airgBuildLevel_B_hat :
    (airgBuildLevel A F b_f m_f τ_r τ_a).bHat =
      fixedSparsityPolyApprox (cfBlock₁₁ A F) (gmresInversePoly (cfBlock₁₁ A F) b_f m_f) m_f :=
  by rfl

@[simp] theorem airgBuildLevel_P :
    (airgBuildLevel A F b_f m_f τ_r τ_a).P = onePointProlongation F ↥(Fᶜ) ℝ := by rfl

/-- When `τ_r ≤ 0`, `airgBuildLevel` retains the exact `approxIdealRestrictionBlock`. -/
theorem airgBuildLevel_Z_of_nonpos {τ_r : ℝ} (hτr : τ_r ≤ 0) :
    (airgBuildLevel A F b_f m_f τ_r τ_a).Z =
      approxIdealRestrictionBlock (cfBlock₂₁ A F)
        (airgBuildLevel A F b_f m_f τ_r τ_a).bHat :=
  restrictorDrop_of_nonpos _ hτr

/-- When `τ_a ≤ 0`, `airgBuildLevel` retains `A_cc + Z * A_fc`. -/
theorem airgBuildLevel_A_coarse_of_nonpos {τ_a : ℝ} (hτa : τ_a ≤ 0) :
    (airgBuildLevel A F b_f m_f τ_r τ_a).aCoarse =
      cfBlock₂₂ A F + (airgBuildLevel A F b_f m_f τ_r τ_a).Z * cfBlock₁₂ A F := by
  dsimp only [airgBuildLevel]
  rw [lumpedMatrixDrop_of_nonpos _ hτa, coarseGalerkinOp_onePointProlongation, add_comm]

/-- When `bHat = (cfBlock₁₁ A F)⁻¹` and `τ_r ≤ 0`, `Z` equals `idealRestrictionBlock`. -/
theorem airgBuildLevel_Z_eq_ideal {A : Matrix n n ℝ} {F : Finset n}
    {b_f : EuclideanSpace ℝ F} {m_f : ℕ} {τ_r τ_a : ℝ} (hτr : τ_r ≤ 0)
    (hhat : (airgBuildLevel A F b_f m_f τ_r τ_a).bHat = (cfBlock₁₁ A F)⁻¹) :
    (airgBuildLevel A F b_f m_f τ_r τ_a).Z =
      idealRestrictionBlock (cfBlock₁₁ A F) (cfBlock₂₁ A F) := by
  rw [airgBuildLevel_Z_of_nonpos A F b_f m_f τ_a hτr, hhat, approxIdealRestrictionBlock_eq_ideal]

/-- When `A_ff` is invertible, `bHat = A_ff⁻¹`, and `τ_r, τ_a ≤ 0`, `aCoarse` coincides with
`Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹`. -/
theorem airgBuildLevel_A_coarse_eq_schur {A : Matrix n n ℝ} {F : Finset n}
    {b_f : EuclideanSpace ℝ F} {m_f : ℕ} {τ_r τ_a : ℝ}
    (hff : IsUnit (cfBlock₁₁ A F)) (hτr : τ_r ≤ 0) (hτa : τ_a ≤ 0)
    (hhat : (airgBuildLevel A F b_f m_f τ_r τ_a).bHat = (cfBlock₁₁ A F)⁻¹) :
    (airgBuildLevel A F b_f m_f τ_r τ_a).aCoarse =
      Matrix.genSchurComplement₁₁ (cfBlock₁₂ A F) (cfBlock₂₁ A F) (cfBlock₂₂ A F)
        (cfBlock₁₁ A F)⁻¹ := by
  dsimp only [airgBuildLevel]
  rw [lumpedMatrixDrop_of_nonpos _ hτa, restrictorDrop_of_nonpos _ hτr]
  change coarseGalerkinOp (cfBlock₁₁ A F) (cfBlock₁₂ A F) (cfBlock₂₁ A F) (cfBlock₂₂ A F) 0
      (approxIdealRestrictionBlock (cfBlock₂₁ A F)
        (airgBuildLevel A F b_f m_f τ_r τ_a).bHat) = _
  rw [hhat, approxIdealRestrictionBlock_eq_ideal]
  exact coarseGalerkinOp_idealRestrictionBlock _ _ _ 0 hff

/-- For diagonal `A_ff` with nonzero diagonal, whenever `gmresInversePoly` equals `A_ff⁻¹`,
`bHat` also equals `A_ff⁻¹`. -/
theorem airgBuildLevel_B_hat_eq_inv_of_isDiag {A : Matrix n n ℝ} {F : Finset n}
    {b_f : EuclideanSpace ℝ F} {m_f : ℕ} {τ_r τ_a : ℝ}
    (hdiagA : (cfBlock₁₁ A F).IsDiag) (hdiag : ∀ i : F, cfBlock₁₁ A F i i ≠ 0)
    (hq : aeval (cfBlock₁₁ A F) (gmresInversePoly (cfBlock₁₁ A F) b_f m_f) =
      (cfBlock₁₁ A F)⁻¹) :
    (airgBuildLevel A F b_f m_f τ_r τ_a).bHat = (cfBlock₁₁ A F)⁻¹ := by
  rw [airgBuildLevel_B_hat,
    fixedSparsityPolyApprox_eq_aeval_of_isDiag hdiagA hdiag
      (gmresInversePoly_mem_degreeLT (cfBlock₁₁ A F) b_f m_f),
    hq]

end BuildLevelLemmas

end AirgLevelBuild

/-! ### 3. AIRG Hierarchy, V-Cycle, Exact Limit Theorem, and Non-Storage of `A_coarse` -/

section AirgHierarchyAndVCycle

/-- Multi-level AIRG truncated multigrid hierarchy indexed by `n : Type v` and
`A : Matrix n n ℝ`. -/
inductive AirgHierarchy.{v} :
    ∀ {n : Type v}, Matrix n n ℝ → Type (v + 1)
  | coarsest {n : Type v} (A : Matrix n n ℝ) (q_coarse : ℝ[X]) : AirgHierarchy A
  | refine {n : Type v} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
      (F : Finset n) (q_f : ℝ[X]) (Z : Matrix ↥(Fᶜ) F ℝ)
      (A_coarse : Matrix ↥(Fᶜ) ↥(Fᶜ) ℝ) (coarse : AirgHierarchy A_coarse) :
      AirgHierarchy A

/-- Wrap an `AirgLevel A F` with a child hierarchy on `L.aCoarse` into an `AirgHierarchy A`. -/
def AirgHierarchy.ofLevel {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    {F : Finset n} (L : AirgLevel A F) (coarse : AirgHierarchy L.aCoarse) : AirgHierarchy A :=
  .refine A F L.qf L.Z L.aCoarse coarse

/-- Definitional expansion of `AirgHierarchy.ofLevel`. -/
theorem AirgHierarchy.ofLevel_def {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    {F : Finset n} (L : AirgLevel A F) (coarse : AirgHierarchy L.aCoarse) :
    AirgHierarchy.ofLevel L coarse = .refine A F L.qf L.Z L.aCoarse coarse := by rfl

/-- One recursive AIRG V-cycle correction `B_V *ᵥ r` on `AirgHierarchy A` (no down smoothing,
one-point prolongation, and up F-point polynomial smoothing only, referencing solely `A_ff`,
`A_fc`, `Z`, `q_f` on refined levels and `A_coarsest`, `q_coarse` at the leaf). -/
noncomputable def airgVCycleCorrection.{v} :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ},
      AirgHierarchy A → (n → ℝ) → (n → ℝ)
  | _, _, _, A, .coarsest _ q_coarse, r => (aeval A q_coarse) *ᵥ r
  | _, _, _, A, @AirgHierarchy.refine _ instFn instDn _ F q_f Z _ coarse, r =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      let r_fc := r ∘ cfEquiv F
      let r_f := r_fc ∘ Sum.inl
      let b_c := restrictionOp Z *ᵥ r_fc
      let e_c := airgVCycleCorrection coarse b_c
      let e_f := fPointSmoothStep (cfBlock₁₁ A F) (cfBlock₁₂ A F)
        (aeval (cfBlock₁₁ A F) q_f) r_f e_c 0
      (Sum.elim e_f e_c) ∘ (cfEquiv F).symm

@[simp] theorem airgVCycleCorrection_coarsest {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (q_coarse : ℝ[X]) (r : n → ℝ) :
    airgVCycleCorrection (.coarsest A q_coarse) r = (aeval A q_coarse) *ᵥ r := by rfl

/-- At a coarsest leaf with `q_coarse ∈ Polynomial.degreeLT ℝ m`, `airgVCycleCorrection` agrees
with matrix-free Horner evaluation `hornerPolyMulVec`. -/
theorem airgVCycleCorrection_coarsest_eq_horner {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {m : ℕ} {q_coarse : ℝ[X]} (hq : q_coarse ∈ Polynomial.degreeLT ℝ m)
    (r : n → ℝ) :
    airgVCycleCorrection (.coarsest A q_coarse) r =
      hornerPolyMulVec A (List.ofFn fun i : Fin m ↦ q_coarse.coeff i) r := by
  rw [airgVCycleCorrection_coarsest, hornerPolyMulVec_ofFn_coeff_eq_aeval_mulVec A hq r]

/-- At a coarsest leaf, when `1 - X * q_coarse = newtonResidualPoly θ`, `airgVCycleCorrection`
agrees with matrix-free `cyclicRichardsonApply`. -/
theorem airgVCycleCorrection_coarsest_eq_cyclicRichardson {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (q_coarse : ℝ[X]) (θ : List ℝ)
    (hθ : 1 - X * q_coarse = newtonResidualPoly θ) (r : n → ℝ) :
    airgVCycleCorrection (.coarsest A q_coarse) r = cyclicRichardsonApply A θ r 0 := by
  have h := cyclicRichardsonApply_sub_eq_aeval A θ r 0 hθ
  simpa [airgVCycleCorrection_coarsest, Matrix.mulVec_zero, sub_zero] using h.symm

/-- On a refined level, `airgVCycleCorrection` matches one-point prolongation followed by
`fPointFullSmoothStep`. -/
theorem airgVCycleCorrection_refine_eq_fPointFullSmoothStep {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (F : Finset n) (q_f : ℝ[X]) (Z : Matrix ↥(Fᶜ) F ℝ)
    (A_coarse : Matrix ↥(Fᶜ) ↥(Fᶜ) ℝ) (coarse : AirgHierarchy A_coarse) (r : n → ℝ) :
    let r_fc := r ∘ cfEquiv F
    let e_c := airgVCycleCorrection coarse (restrictionOp Z *ᵥ r_fc)
    let x₁_fc := onePointProlongation F ↥(Fᶜ) ℝ *ᵥ e_c
    airgVCycleCorrection (.refine A F q_f Z A_coarse coarse) r =
      (fPointFullSmoothStep (cfBlock₁₁ A F) (cfBlock₁₂ A F) (cfBlock₂₁ A F) (cfBlock₂₂ A F)
        (aeval (cfBlock₁₁ A F) q_f) r_fc x₁_fc) ∘ (cfEquiv F).symm := by
  dsimp only [airgVCycleCorrection]
  congr 1
  ext (f | c)
  · simp [fPointFullSmoothStep_inl, onePointProlongation_mulVec]
  · simp [fPointFullSmoothStep_inr, onePointProlongation_mulVec]

/-- One step of undamped Richardson outer iteration preconditioned by an AIRG V-cycle:
`x ↦ x + airgVCycleCorrection H (b - A *ᵥ x)`. -/
noncomputable def airgVCycleStep {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (H : AirgHierarchy A) (b x₀ : n → ℝ) : n → ℝ :=
  x₀ + airgVCycleCorrection H (b - A *ᵥ x₀)

/-- Definitional expansion of `airgVCycleStep`. -/
theorem airgVCycleStep_def {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (H : AirgHierarchy A) (b x₀ : n → ℝ) :
    airgVCycleStep H b x₀ = x₀ + airgVCycleCorrection H (b - A *ᵥ x₀) := by rfl

/-- `k` undamped Richardson iterations preconditioned by `airgVCycleCorrection`. -/
noncomputable def airgRichardsonIter {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (H : AirgHierarchy A) (b : n → ℝ) : ℕ → (n → ℝ) → (n → ℝ)
  | 0, x => x
  | k + 1, x => airgVCycleStep H b (airgRichardsonIter H b k x)

@[simp, grind =] theorem airgRichardsonIter_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (H : AirgHierarchy A) (b x₀ : n → ℝ) :
    airgRichardsonIter H b 0 x₀ = x₀ := by rfl

@[simp, grind =] theorem airgRichardsonIter_succ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (H : AirgHierarchy A) (b x₀ : n → ℝ) (k : ℕ) :
    airgRichardsonIter H b (k + 1) x₀ = airgVCycleStep H b (airgRichardsonIter H b k x₀) := by rfl

/-- Exactness condition for an `AirgHierarchy`. -/
def IsExactAirgHierarchy.{v} :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}, AirgHierarchy A → Prop
  | _, _, _, A, .coarsest _ q_coarse =>
      IsUnit A ∧ aeval A q_coarse = A⁻¹
  | _, _, _, A, @AirgHierarchy.refine _ instFn instDn _ F q_f Z A_coarse coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      let A_ff := cfBlock₁₁ A F
      let A_fc := cfBlock₁₂ A F
      let A_cf := cfBlock₂₁ A F
      let A_cc := cfBlock₂₂ A F
      IsUnit A_ff ∧
        aeval A_ff q_f = A_ff⁻¹ ∧
        Z = idealRestrictionBlock A_ff A_cf ∧
        A_coarse = coarseGalerkinOp A_ff A_fc A_cf A_cc 0 Z ∧
        IsExactAirgHierarchy coarse

/-- Exactness criterion at a coarsest leaf `.coarsest A q_coarse`. -/
theorem isExactAirgHierarchy_coarsest {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (q_coarse : ℝ[X]) :
    IsExactAirgHierarchy (.coarsest A q_coarse) ↔ IsUnit A ∧ aeval A q_coarse = A⁻¹ := by
  rfl

/-- Refined exactness condition on internal levels only (for zero-tolerance coarse truncation). -/
def IsExactInternalAirg.{v} :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}, AirgHierarchy A → Prop
  | _, _, _, A, .coarsest _ _ => IsUnit A
  | _, _, _, A, @AirgHierarchy.refine _ instFn instDn _ F q_f Z A_coarse coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      let A_ff := cfBlock₁₁ A F
      let A_fc := cfBlock₁₂ A F
      let A_cf := cfBlock₂₁ A F
      let A_cc := cfBlock₂₂ A F
      IsUnit A_ff ∧
        aeval A_ff q_f = A_ff⁻¹ ∧
        Z = idealRestrictionBlock A_ff A_cf ∧
        A_coarse = coarseGalerkinOp A_ff A_fc A_cf A_cc 0 Z ∧
        IsExactInternalAirg coarse

private lemma isExactInternalAirg_of_isExact.{v} :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {H : AirgHierarchy A},
      IsExactAirgHierarchy H → IsExactInternalAirg H
  | _, _, _, _, .coarsest _ _, h => h.1
  | _, _, _, _, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ _, h =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, isExactInternalAirg_of_isExact h.2.2.2.2⟩

/-- Coarsest leaf index type of an `AirgHierarchy`. -/
def airgLeafIndex.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → Type v
  | n, _, .coarsest _ _ => n
  | _, _, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      airgLeafIndex coarse

/-- Coarsest leaf `Fintype` instance propagated down an `AirgHierarchy`. -/
@[instance_reducible]
def airgLeafFintype.{v} :
    ∀ {n : Type v} [Fintype n] {A : Matrix n n ℝ} (H : AirgHierarchy A),
      Fintype (airgLeafIndex H)
  | _, inst, _, .coarsest _ _ => inst
  | _, _, _, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      airgLeafFintype coarse

/-- Coarsest leaf `DecidableEq` instance propagated down an `AirgHierarchy`. -/
@[instance_reducible]
def airgLeafDecidableEq.{v} :
    ∀ {n : Type v} [DecidableEq n] {A : Matrix n n ℝ} (H : AirgHierarchy A),
      DecidableEq (airgLeafIndex H)
  | _, inst, _, .coarsest _ _ => inst
  | _, _, _, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      airgLeafDecidableEq coarse

/-- Coarsest leaf matrix of an `AirgHierarchy`. -/
def airgLeafMatrix.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ} (H : AirgHierarchy A),
      Matrix (airgLeafIndex H) (airgLeafIndex H) ℝ
  | _, A, .coarsest _ _ => A
  | _, _, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      airgLeafMatrix coarse

/-- Coarsest leaf polynomial of an `AirgHierarchy`. -/
def airgLeafPoly.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → ℝ[X]
  | _, _, .coarsest _ q_coarse => q_coarse
  | _, _, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      airgLeafPoly coarse

/-- Propagated coarsest-leaf right-hand side reached by descending `airgVCycleCorrection H r`. -/
noncomputable def airgLeafRhs.{v} :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
      (H : AirgHierarchy A), (n → ℝ) → (airgLeafIndex H → ℝ)
  | _, _, _, _, .coarsest _ _, r => r
  | _, _, _, _, @AirgHierarchy.refine _ instFn instDn _ F _ Z _ coarse, r =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      airgLeafRhs coarse (restrictionOp Z *ᵥ (r ∘ cfEquiv F))

/-- Every exact-internal `AirgHierarchy A` guarantees invertibility `IsUnit A`. -/
theorem IsExactInternalAirg.isUnit.{v} :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {H : AirgHierarchy A},
      IsExactInternalAirg H → IsUnit A
  | _, _, _, _, .coarsest _ _, hex => hex
  | _, instFn₀, instDn₀, A, @AirgHierarchy.refine _ instFn instDn _ F q_f Z A_coarse coarse,
      hex => by
      obtain rfl : instFn = instFn₀ := Subsingleton.elim _ _
      obtain rfl : instDn = instDn₀ := Subsingleton.elim _ _
      rcases hex with ⟨hff, _, hZ, hAc, hcoarse⟩
      have hAc_unit := IsExactInternalAirg.isUnit hcoarse
      rw [hAc, hZ, coarseGalerkinOp_idealRestrictionBlock _ _ _ 0 hff] at hAc_unit
      let B := A.submatrix (cfEquiv F) (cfEquiv F)
      have hff_det : IsUnit B.toBlocks₁₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hff
      let : Invertible B.toBlocks₁₁ := Matrix.invertibleOfIsUnitDet _ hff_det
      have hB : IsUnit B := by
        rw [← Matrix.fromBlocks_toBlocks B, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
        simpa [B, cfBlock₁₁, cfBlock₁₂, cfBlock₂₁, cfBlock₂₂,
          Matrix.genSchurComplement₁₁_def] using hAc_unit
      exact (Matrix.isUnit_submatrix_equiv (cfEquiv F) (cfEquiv F)).mp hB

/-- Every `IsExactAirgHierarchy H` guarantees invertibility `IsUnit A`. -/
theorem IsExactAirgHierarchy.isUnit.{v} {n : Type v} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {H : AirgHierarchy A} (hex : IsExactAirgHierarchy H) :
    IsUnit A :=
  (isExactInternalAirg_of_isExact hex).isUnit

private theorem submatrix_mulVec_comp_equiv {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : Matrix n n R) (e : m ≃ n) (x : n → R) :
    A.submatrix e e *ᵥ (x ∘ e) = (A *ᵥ x) ∘ e := by
  ext i; exact Equiv.sum_comp e (fun k ↦ A (e i) k * x k)

private theorem airgVCycleCorrection_refine_step {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {F : Finset n} {q_f : ℝ[X]} {Z : Matrix ↥(Fᶜ) F ℝ}
    {A_coarse : Matrix ↥(Fᶜ) ↥(Fᶜ) ℝ} {coarse : AirgHierarchy A_coarse} {r : n → ℝ}
    (hff : IsUnit (cfBlock₁₁ A F))
    (hqf : aeval (cfBlock₁₁ A F) q_f = (cfBlock₁₁ A F)⁻¹)
    (hZ : Z = idealRestrictionBlock (cfBlock₁₁ A F) (cfBlock₂₁ A F))
    (hAc : A_coarse = coarseGalerkinOp (cfBlock₁₁ A F) (cfBlock₁₂ A F) (cfBlock₂₁ A F)
      (cfBlock₂₂ A F) 0 Z)
    (hAc_unit : IsUnit A_coarse)
    (hcoarse_solve : airgVCycleCorrection coarse (restrictionOp Z *ᵥ (r ∘ cfEquiv F)) =
      A_coarse⁻¹ *ᵥ (restrictionOp Z *ᵥ (r ∘ cfEquiv F))) :
    airgVCycleCorrection (.refine A F q_f Z A_coarse coarse) r = A⁻¹ *ᵥ r := by
  subst hZ
  let e := cfEquiv F
  let B := A.submatrix e e
  let A_ff := cfBlock₁₁ A F
  let A_fc := cfBlock₁₂ A F
  let A_cf := cfBlock₂₁ A F
  let A_cc := cfBlock₂₂ A F
  have hgal : coarseGalerkinOp A_ff A_fc A_cf A_cc 0 (idealRestrictionBlock A_ff A_cf) =
      Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹ :=
    coarseGalerkinOp_idealRestrictionBlock A_fc A_cf A_cc 0 hff
  have hc : IsUnit (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹) := by
    rw [← hgal, ← hAc]; exact hAc_unit
  have hff_det : IsUnit A_ff.det := (Matrix.isUnit_iff_isUnit_det _).mp hff
  let : Invertible B.toBlocks₁₁ := Matrix.invertibleOfIsUnitDet _ hff_det
  have hB_unit : IsUnit B := by
    rw [← Matrix.fromBlocks_toBlocks B, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
    simpa [B, A_ff, A_fc, A_cf, A_cc, cfBlock₁₁, cfBlock₁₂, cfBlock₂₁, cfBlock₂₂,
      Matrix.genSchurComplement₁₁_def] using hc
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  let r_fc := r ∘ e
  let x_star_fc := B⁻¹ *ᵥ r_fc
  have hBx : B *ᵥ x_star_fc = r_fc := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBdet, Matrix.one_mulVec]
  have hB_eq : cfMatrix A_ff A_fc A_cf A_cc = B := cfMatrix_cfBlocks A F
  let e_c := airgVCycleCorrection coarse (restrictionOp (idealRestrictionBlock A_ff A_cf) *ᵥ r_fc)
  have hec_eq : e_c =
      (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)⁻¹ *ᵥ
        (restrictionOp (idealRestrictionBlock A_ff A_cf) *ᵥ (B *ᵥ x_star_fc)) := by
    rw [hBx]
    change airgVCycleCorrection coarse
        (restrictionOp (idealRestrictionBlock A_ff A_cf) *ᵥ r_fc) = _
    rw [hcoarse_solve, hAc, hgal]
  have hx₁ : x_star_fc - onePointProlongation F ↥(Fᶜ) ℝ *ᵥ e_c =
      coarseGridCorrectionOp A_ff A_fc A_cf A_cc 0 (idealRestrictionBlock A_ff A_cf)
          (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)⁻¹ *ᵥ x_star_fc := by
    simp only [coarseGridCorrectionOp_def, onePointProlongation_def, Matrix.sub_mulVec,
      Matrix.one_mulVec, hec_eq, hB_eq, ← Matrix.mulVec_mulVec]
  have hcg : coarseGridCorrectionOp A_ff A_fc A_cf A_cc 0 (idealRestrictionBlock A_ff A_cf)
      (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)⁻¹ =
      Matrix.fromBlocks 1 0 0 0 := by
    simpa only [neg_zero] using
      coarseGridCorrectionOp_idealRestriction A_fc A_cf A_cc 0 hff hc
  have hec_star : e_c = x_star_fc ∘ Sum.inr := by
    ext c
    have h0 : (x_star_fc - onePointProlongation F ↥(Fᶜ) ℝ *ᵥ e_c) (Sum.inr c) = 0 := by
      rw [hx₁, hcg]; simp [Matrix.fromBlocks_mulVec]
    simp only [Pi.sub_apply, onePointProlongation_mulVec, Sum.elim_inr, sub_eq_zero] at h0
    exact h0.symm
  have hrf : r_fc ∘ Sum.inl - A_fc *ᵥ e_c = A_ff *ᵥ (x_star_fc ∘ Sum.inl) := by
    have h1 : (B *ᵥ x_star_fc) ∘ Sum.inl = r_fc ∘ Sum.inl := congr_arg (· ∘ Sum.inl) hBx
    rw [← hB_eq, cfMatrix_mulVec] at h1
    change A_ff *ᵥ (x_star_fc ∘ Sum.inl) + A_fc *ᵥ (x_star_fc ∘ Sum.inr) = r_fc ∘ Sum.inl at h1
    rw [← h1, hec_star]; abel
  have hef_star : fPointSmoothStep A_ff A_fc (aeval A_ff q_f) (r_fc ∘ Sum.inl) e_c 0 =
      x_star_fc ∘ Sum.inl := by
    rw [fPointSmoothStep_def, zero_add, Matrix.mulVec_zero, sub_zero, hrf, hqf,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hff_det, Matrix.one_mulVec]
  have helim : Sum.elim (fPointSmoothStep A_ff A_fc (aeval A_ff q_f) (r_fc ∘ Sum.inl) e_c 0) e_c =
      x_star_fc := by
    ext (f | c)
    · exact congr_fun hef_star f
    · exact congr_fun hec_star c
  have hx_inv : x_star_fc = (A⁻¹ *ᵥ r) ∘ e := by
    change B⁻¹ *ᵥ r_fc = (A⁻¹ *ᵥ r) ∘ e
    rw [show B⁻¹ = A⁻¹.submatrix e e from Matrix.inv_submatrix_equiv A e e,
      submatrix_mulVec_comp_equiv]
  dsimp only [airgVCycleCorrection]
  change (Sum.elim (fPointSmoothStep A_ff A_fc (aeval A_ff q_f) (r_fc ∘ Sum.inl) e_c 0) e_c) ∘
      e.symm = A⁻¹ *ᵥ r
  rw [helim, hx_inv]
  ext i; simp

/-- **Exact Limit Theorem (multi-level operator form)**: if `H : AirgHierarchy A` satisfies
`IsExactAirgHierarchy H`, then `airgVCycleCorrection H r = A⁻¹ *ᵥ r` for every `r`. -/
theorem airgVCycleCorrection_eq_inv_mulVec.{v} :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
      (H : AirgHierarchy A), IsExactAirgHierarchy H → ∀ r : n → ℝ,
      airgVCycleCorrection H r = A⁻¹ *ᵥ r
  | _, _, _, A, .coarsest _ q_coarse, hex, r => by
      rw [airgVCycleCorrection_coarsest, hex.2]
  | _, instFn₀, instDn₀, A, @AirgHierarchy.refine _ instFn instDn _ F q_f Z A_coarse coarse,
      hex, r => by
      obtain rfl : instFn = instFn₀ := Subsingleton.elim _ _
      obtain rfl : instDn = instDn₀ := Subsingleton.elim _ _
      rcases hex with ⟨hff, hqf, hZ, hAc, hcoarse⟩
      exact airgVCycleCorrection_refine_step hff hqf hZ hAc hcoarse.isUnit
        (airgVCycleCorrection_eq_inv_mulVec coarse hcoarse _)

/-- **Exact 1-V-cycle convergence**: under `IsExactAirgHierarchy H`, one undamped Richardson step
`airgVCycleStep H b x₀` recovers `A⁻¹ *ᵥ b` and satisfies `A *ᵥ airgVCycleStep H b x₀ = b`. -/
theorem airgVCycleStep_exact {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    {H : AirgHierarchy A} (hex : IsExactAirgHierarchy H) (b x₀ : n → ℝ) :
    airgVCycleStep H b x₀ = A⁻¹ *ᵥ b ∧ A *ᵥ airgVCycleStep H b x₀ = b := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hex.isUnit
  have hx : airgVCycleStep H b x₀ = A⁻¹ *ᵥ b := by
    rw [airgVCycleStep_def, airgVCycleCorrection_eq_inv_mulVec H hex, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
    abel
  exact ⟨hx, by rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]⟩

private theorem airgVCycleCorrection_eq_inv_of_zero_truncTol.{v} :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
      (H : AirgHierarchy A), IsExactInternalAirg H → ∀ r : n → ℝ,
      @AutoTruncatePasses (airgLeafIndex H) (airgLeafFintype H) (airgLeafDecidableEq H)
        (airgLeafMatrix H) (airgLeafPoly H)
        (WithLp.toLp 2 (airgLeafRhs H r)) 0 →
      airgVCycleCorrection H r = A⁻¹ *ᵥ r
  | _, instFn, instDn, A, .coarsest _ q_coarse, hex, r, hpass => by
      rw [airgVCycleCorrection_coarsest]
      exact @AutoTruncatePasses.aeval_mulVec_eq_inv_of_zero_tol _ instFn instDn A hex q_coarse
        (WithLp.toLp 2 r) hpass
  | _, instFn₀, instDn₀, A, @AirgHierarchy.refine _ instFn instDn _ F q_f Z A_coarse coarse,
      hex, r, hpass => by
      obtain rfl : instFn = instFn₀ := Subsingleton.elim _ _
      obtain rfl : instDn = instDn₀ := Subsingleton.elim _ _
      rcases hex with ⟨hff, hqf, hZ, hAc, hcoarse⟩
      exact airgVCycleCorrection_refine_step hff hqf hZ hAc hcoarse.isUnit
        (airgVCycleCorrection_eq_inv_of_zero_truncTol coarse hcoarse _ hpass)

/-- **Exact 1-V-cycle convergence under zero truncation tolerance**: if internal levels of `H` are
exact (`IsExactInternalAirg H`) and the coarsest leaf passes `AutoTruncatePasses ... 0`, then one
AIRG V-cycle solves `A *ᵥ x = b` exactly. -/
theorem airgVCycleStep_exact_of_zero_truncTol.{v} {n : Type v} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (H : AirgHierarchy A) (hex : IsExactInternalAirg H) (b x₀ : n → ℝ)
    (htol : @AutoTruncatePasses (airgLeafIndex H) (airgLeafFintype H) (airgLeafDecidableEq H)
      (airgLeafMatrix H) (airgLeafPoly H)
      (WithLp.toLp 2 (airgLeafRhs H (b - A *ᵥ x₀))) 0) :
    airgVCycleStep H b x₀ = A⁻¹ *ᵥ b ∧ A *ᵥ airgVCycleStep H b x₀ = b := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hex.isUnit
  have hx : airgVCycleStep H b x₀ = A⁻¹ *ᵥ b := by
    rw [airgVCycleStep_def, airgVCycleCorrection_eq_inv_of_zero_truncTol H hex (b - A *ᵥ x₀) htol,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
    abel
  exact ⟨hx, by rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]⟩

/-- Constructor criterion for `IsExactAirgHierarchy` on an `airgBuildLevel` refinement when
`A_ff` is diagonal (`IsDiag`), `τ_r, τ_a ≤ 0`, `gmresInversePoly` inverts `A_ff`, and `coarse`
is exact. -/
theorem isExactAirgHierarchy_of_airgBuildLevel_isDiag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {F : Finset n} {b_f : EuclideanSpace ℝ F} {m_f : ℕ} {τ_r τ_a : ℝ}
    (hff : IsUnit (cfBlock₁₁ A F)) (hdiagA : (cfBlock₁₁ A F).IsDiag)
    (hdiag : ∀ i : F, cfBlock₁₁ A F i i ≠ 0)
    (hq : aeval (cfBlock₁₁ A F) (gmresInversePoly (cfBlock₁₁ A F) b_f m_f) =
      (cfBlock₁₁ A F)⁻¹)
    (hτr : τ_r ≤ 0) (hτa : τ_a ≤ 0)
    (coarse : AirgHierarchy (airgBuildLevel A F b_f m_f τ_r τ_a).aCoarse)
    (hcoarse : IsExactAirgHierarchy coarse) :
    IsExactAirgHierarchy (AirgHierarchy.ofLevel (airgBuildLevel A F b_f m_f τ_r τ_a) coarse) := by
  let L := airgBuildLevel A F b_f m_f τ_r τ_a
  have hhat : L.bHat = (cfBlock₁₁ A F)⁻¹ :=
    airgBuildLevel_B_hat_eq_inv_of_isDiag hdiagA hdiag hq
  have hZ : L.Z = idealRestrictionBlock (cfBlock₁₁ A F) (cfBlock₂₁ A F) :=
    airgBuildLevel_Z_eq_ideal hτr hhat
  have hAc : L.aCoarse = coarseGalerkinOp (cfBlock₁₁ A F) (cfBlock₁₂ A F)
      (cfBlock₂₁ A F) (cfBlock₂₂ A F) 0 L.Z := by
    dsimp only [L, airgBuildLevel]; rw [lumpedMatrixDrop_of_nonpos _ hτa]
  exact ⟨hff, hq, hZ, hAc, hcoarse⟩

section NonStorage

/-- Solve-time-only AIRG data: on refined levels only `(F, A_ff, A_fc, q_f, Z)` are stored (never
`A_cf`, `A_cc`, or `A_coarse`), while only the coarsest leaf stores `A_coarsest` and `q_coarse`. -/
inductive AirgSolveData.{v} : Type v → Type (v + 1)
  | coarsest {n : Type v} (A_coarsest : Matrix n n ℝ) (q_coarse : ℝ[X]) : AirgSolveData n
  | refine {n : Type v} [Fintype n] [DecidableEq n] (F : Finset n)
      (A_ff : Matrix F F ℝ) (A_fc : Matrix F ↥(Fᶜ) ℝ) (q_f : ℝ[X])
      (Z : Matrix ↥(Fᶜ) F ℝ) (coarse : AirgSolveData ↥(Fᶜ)) : AirgSolveData n

/-- Extract solve-time-only matrices from `AirgHierarchy A`, discarding `A_cf`, `A_cc`, and
`A_coarse` on every non-coarsest level. -/
def toSolveData.{v} : ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → AirgSolveData n
  | _, A, .coarsest _ q_coarse => .coarsest A q_coarse
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F q_f Z _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      .refine F (cfBlock₁₁ A F) (cfBlock₁₂ A F) q_f Z (toSolveData coarse)

@[simp] theorem toSolveData_coarsest.{v} {n : Type v} (A : Matrix n n ℝ) (q_coarse : ℝ[X]) :
    toSolveData (.coarsest A q_coarse) = .coarsest A q_coarse := by rfl

@[simp] theorem toSolveData_refine.{v} {n : Type v} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (F : Finset n) (q_f : ℝ[X]) (Z : Matrix ↥(Fᶜ) F ℝ)
    (A_coarse : Matrix ↥(Fᶜ) ↥(Fᶜ) ℝ) (coarse : AirgHierarchy A_coarse) :
    toSolveData (.refine A F q_f Z A_coarse coarse) =
      .refine F (cfBlock₁₁ A F) (cfBlock₁₂ A F) q_f Z (toSolveData coarse) :=
  by rfl

/-- Evaluate the AIRG V-cycle correction using only `AirgSolveData`. -/
noncomputable def airgSolveDataCorrection.{v} :
    ∀ {n : Type v} [Fintype n] [DecidableEq n], AirgSolveData n → (n → ℝ) → (n → ℝ)
  | _, _, _, .coarsest A_coarsest q_coarse, r => (aeval A_coarsest q_coarse) *ᵥ r
  | _, _, _, @AirgSolveData.refine _ instFn instDn F A_ff A_fc q_f Z coarse, r =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      let r_fc := r ∘ cfEquiv F
      let r_f := r_fc ∘ Sum.inl
      let b_c := restrictionOp Z *ᵥ r_fc
      let e_c := airgSolveDataCorrection coarse b_c
      let e_f := fPointSmoothStep A_ff A_fc (aeval A_ff q_f) r_f e_c 0
      (Sum.elim e_f e_c) ∘ (cfEquiv F).symm

/-- **Solve-time matrix non-storage theorem**: `airgVCycleCorrection H r` coincides identically
with `airgSolveDataCorrection (toSolveData H) r`, proving `A_cf`, `A_cc`, and `A_coarse` are never
accessed on non-coarsest levels. -/
theorem airgVCycleCorrection_eq_solveDataCorrection.{v} :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
      (H : AirgHierarchy A) (r : n → ℝ),
      airgVCycleCorrection H r = airgSolveDataCorrection (toSolveData H) r
  | _, _, _, A, .coarsest _ q_coarse, r => rfl
  | _, _, _, A, @AirgHierarchy.refine _ instFn instDn _ F q_f Z _ coarse, r => by
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      dsimp only [airgVCycleCorrection, toSolveData, airgSolveDataCorrection]
      rw [airgVCycleCorrection_eq_solveDataCorrection coarse]

/-- Replacing `A_cf`, `A_cc`, and `A_coarse` on any refined level leaves `airgVCycleCorrection`
strictly invariant whenever `cfBlock₁₁ A' F = cfBlock₁₁ A F` and
`cfBlock₁₂ A' F = cfBlock₁₂ A F`. -/
theorem airgVCycleCorrection_eq_of_eq_ff_fc {n : Type*} [Fintype n] [DecidableEq n]
    {A A' : Matrix n n ℝ} {F : Finset n} (q_f : ℝ[X]) (Z : Matrix ↥(Fᶜ) F ℝ)
    {A_coarse A_coarse' : Matrix ↥(Fᶜ) ↥(Fᶜ) ℝ}
    (coarse : AirgHierarchy A_coarse) (coarse' : AirgHierarchy A_coarse')
    (h11 : cfBlock₁₁ A' F = cfBlock₁₁ A F) (h12 : cfBlock₁₂ A' F = cfBlock₁₂ A F)
    (hchild : toSolveData coarse' = toSolveData coarse) (r : n → ℝ) :
    airgVCycleCorrection (.refine A' F q_f Z A_coarse' coarse') r =
      airgVCycleCorrection (.refine A F q_f Z A_coarse coarse) r := by
  rw [airgVCycleCorrection_eq_solveDataCorrection, airgVCycleCorrection_eq_solveDataCorrection]
  dsimp only [toSolveData]
  rw [h11, h12, hchild]

end NonStorage

end AirgHierarchyAndVCycle

end Papers.arxiv_2508_17517
