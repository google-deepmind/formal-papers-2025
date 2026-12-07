module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Deregowska, Simon Foucart, Barbara
   Lewandowska, "When is a subspace of $\ell_\infty^N$ isometrically isomorphic to
   $\ell_\infty^n$?", arXiv:2509.16807, https://arxiv.org/abs/2509.16807. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Intrinsic Basis of the Orthogonal Complement and Submatrix Algebra

This module formalizes the linear-algebraic infrastructure of
B. Deręgowska, S. Foucart, and B. Lewandowska,
*"When is a subspace of $\ell_\infty^N$ isometrically isomorphic to $\ell_\infty^n$?"*
(`arXiv:2509.16807`, `Codim_v3.tex`, Prelude / Notation / Main Result setup):

- The ambient space $\ell_\infty^N$ (`PiLp ∞ (fun _ : Fin N ↦ ℝ)`), the orthogonal complement
  `V^\perp` (`orthoComplement V`), subspaces cut out by matrix columns (`subspaceOfCols F`), and
  their codimension duality (`finrank_orthoComplement_add_finrank`,
  `subspaceOfCols_eq_of_span_cols`, `orthoComplement_subspaceOfCols_eq_span`,
  `finrank_subspaceOfCols_add_eq`, `exists_basisMatrix_of_finrank_add_eq`,
  `exists_rowSubmatrix_det_ne_zero_of_linearIndependent`).
- Row, complementary-row, and principal submatrices (`rowSubmatrix`, `complRowSubmatrix`,
  `principalSubmatrix`) and the positional index map `rowIndexPos`.
- The intrinsic basis `(h(S)^k, k ∈ S)` (`intrinsicBasisVec`, `intrinsicBasisMatrix`) associated
  with a nonsingular `m × m` row-submatrix `F_S` (`rowSubmatrix F S hS`), together with:
  - the matrix inverse representation `H(S) = F F_S⁻¹` (`intrinsicBasisMatrix_eq_mul_inv`) and
    the factorization `F = H(S) F_S` (`eq_intrinsicBasisMatrix_mul_rowSubmatrix`);
  - basis independence (`intrinsicBasisVec_mul_right_eq`, `intrinsicBasisVec_basis_independent`);
  - membership in `V^\perp` (`intrinsicBasisVec_mem_orthoComplement`);
  - position-indexed Laplace expansion (`intrinsicBasisVec_eq_laplace_sum`, repairing the
    ambient-index sign mismatch of `Codim_v3.tex` line 455);
  - the Kronecker-delta property on `S` (`intrinsicBasisVec_apply_mem_eq_ite`), linear
    independence (`linearIndependent_intrinsicBasisVec`), and expansion
    `f = ∑ k ∈ S, f_k h(S)^k` (`eq_sum_intrinsicBasisVec`);
  - the `Sᶜ` $\ell_1$-norm identity (`sum_compl_abs_intrinsicBasisVec_eq`) and the maximum
    row-$\ell_1$ norm correspondence (`maxIntrinsicL1Norm`,
    `maxIntrinsicL1Norm_sub_one_eq_maxRowL1Norm`, `max_one_maxIntrinsicL1Norm_sub_one_eq`).

## Main declarations

- `Papers.arxiv_2509_16807.l1Norm`, `Papers.arxiv_2509_16807.linfNorm`
- `Papers.arxiv_2509_16807.orthoComplement`, `Papers.arxiv_2509_16807.subspaceOfCols`
- `Papers.arxiv_2509_16807.rowSubmatrix`, `Papers.arxiv_2509_16807.complRowSubmatrix`,
  `Papers.arxiv_2509_16807.principalSubmatrix`, `Papers.arxiv_2509_16807.rowIndexPos`
- `Papers.arxiv_2509_16807.intrinsicBasisVec`,
  `Papers.arxiv_2509_16807.intrinsicBasisMatrix`,
  `Papers.arxiv_2509_16807.maxIntrinsicL1Norm`

## Source correspondence

- `Codim_v3.tex`:
  - `Prelude` / `Notation` setup (lines 327--385): `orthoComplement`, `subspaceOfCols`,
    `rowSubmatrix`, `finrank_orthoComplement_add_finrank`, `subspaceOfCols_eq_of_span_cols`,
    `exists_basisMatrix_of_finrank_add_eq`.
  - `The main result` intrinsic basis identities (lines 437--472, 530--552): `intrinsicBasisVec`,
    `intrinsicBasisMatrix`, `intrinsicBasisMatrix_eq_mul_inv`,
    `eq_intrinsicBasisMatrix_mul_rowSubmatrix`, `intrinsicBasisVec_mul_right_eq`,
    `intrinsicBasisVec_basis_independent`, `intrinsicBasisVec_eq_laplace_sum`,
    `intrinsicBasisVec_mem_orthoComplement`, `intrinsicBasisVec_apply_mem_eq_ite`,
    `linearIndependent_intrinsicBasisVec`, `eq_sum_intrinsicBasisVec`,
    `sum_compl_abs_intrinsicBasisVec_eq`, `maxIntrinsicL1Norm`,
    `maxIntrinsicL1Norm_sub_one_eq_maxRowL1Norm`, `max_one_maxIntrinsicL1Norm_sub_one_eq`.

## Formalization Notes

- `Codim_v3.tex`, line 455 (and inside `|·|` at line 536): the Laplace-expansion formula writes
  `(-1)^{k+j}` using the ambient index `k ∈ S ⊆ {1, ..., N}` rather than the position of `k`
  within `S`. The corrected statement `intrinsicBasisVec_eq_laplace_sum` uses `rowIndexPos S hS k`.
-/

public section

open Matrix
open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_16807

/-! ### 1. Finite $\ell_1$ and $\ell_\infty$ vector norms -/

section Norms

/-- The $\ell_1$ norm `∑ i, |f i|` on `Fin N → ℝ`. -/
@[expose] def l1Norm {N : ℕ} (f : Fin N → ℝ) : ℝ := ∑ i : Fin N, |f i|

/-- Definitional formula for `l1Norm`. -/
theorem l1Norm_def {N : ℕ} (f : Fin N → ℝ) : l1Norm f = ∑ i : Fin N, |f i| := rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {N : ℕ} (f : Fin N → ℝ) : 0 ≤ l1Norm f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
theorem l1Norm_zero (N : ℕ) : l1Norm (0 : Fin N → ℝ) = 0 := by
  simp [l1Norm_def]

@[simp, grind =]
theorem l1Norm_neg {N : ℕ} (f : Fin N → ℝ) : l1Norm (-f) = l1Norm f := by
  simp [l1Norm_def]

@[simp, grind =]
theorem l1Norm_smul {N : ℕ} (c : ℝ) (f : Fin N → ℝ) : l1Norm (c • f) = |c| * l1Norm f := by
  simp [l1Norm_def, abs_mul, Finset.mul_sum]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {N : ℕ} (f g : Fin N → ℝ) : l1Norm (f + g) ≤ l1Norm f + l1Norm g := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (f i) (g i)

/-- Identification of `l1Norm` with the `PiLp 1` norm. -/
theorem l1Norm_eq_piLp {N : ℕ} (f : Fin N → ℝ) : l1Norm f = ‖WithLp.toLp 1 f‖ := by
  rw [l1Norm_def, PiLp.norm_eq_of_L1]
  simp

/-- Vanishing characterization for `l1Norm`. -/
@[simp, grind =]
theorem l1Norm_eq_zero_iff {N : ℕ} (f : Fin N → ℝ) : l1Norm f = 0 ↔ f = 0 := by
  rw [l1Norm_eq_piLp, norm_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ congrArg (fun u : PiLp 1 (fun _ : Fin N ↦ ℝ) ↦ u i) h,
    fun h ↦ by subst h; rfl⟩

/-- Splitting `l1Norm f` over a finset `S` and its complement `Sᶜ`. -/
theorem l1Norm_eq_sum_add_sum_compl {N : ℕ} (f : Fin N → ℝ) (S : Finset (Fin N)) :
    l1Norm f = (∑ i ∈ S, |f i|) + ∑ i ∈ Sᶜ, |f i| := by
  rw [l1Norm_def, ← Finset.sum_add_sum_compl (s := S) fun i ↦ |f i|]

/-- The $\ell_\infty$ norm on `Fin N → ℝ`, defined as the norm of `WithLp.toLp ∞ f`. -/
@[expose] noncomputable def linfNorm {N : ℕ} (f : Fin N → ℝ) : ℝ := ‖WithLp.toLp ∞ f‖

/-- Definitional formula for `linfNorm`. -/
theorem linfNorm_def {N : ℕ} (f : Fin N → ℝ) : linfNorm f = ‖WithLp.toLp ∞ f‖ := rfl

/-- Supremum characterization of `linfNorm`. -/
theorem linfNorm_eq_ciSup {N : ℕ} (f : Fin N → ℝ) : linfNorm f = ⨆ i : Fin N, |f i| := by
  rw [linfNorm_def, PiLp.norm_eq_ciSup]
  simp

/-- Nonnegativity of `linfNorm`. -/
theorem linfNorm_nonneg {N : ℕ} (f : Fin N → ℝ) : 0 ≤ linfNorm f :=
  norm_nonneg _

/-- Entrywise absolute value bound by `linfNorm`. -/
theorem abs_apply_le_linfNorm {N : ℕ} (f : Fin N → ℝ) (i : Fin N) : |f i| ≤ linfNorm f :=
  PiLp.norm_apply_le (WithLp.toLp ∞ f) i

/-- Upper bound criterion for `linfNorm`. -/
theorem linfNorm_le_iff {N : ℕ} {f : Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    linfNorm f ≤ c ↔ ∀ i : Fin N, |f i| ≤ c := by
  refine ⟨fun h i ↦ (abs_apply_le_linfNorm f i).trans h, fun h ↦ ?_⟩
  rw [linfNorm_eq_ciSup]
  exact Real.iSup_le h hc

@[simp, grind =]
theorem linfNorm_zero (N : ℕ) : linfNorm (0 : Fin N → ℝ) = 0 := by
  simp [linfNorm_def]

@[simp, grind =]
theorem linfNorm_neg {N : ℕ} (f : Fin N → ℝ) : linfNorm (-f) = linfNorm f := by
  rw [linfNorm_def, linfNorm_def]
  change ‖-WithLp.toLp ∞ f‖ = ‖WithLp.toLp ∞ f‖
  exact norm_neg _

@[simp, grind =]
theorem linfNorm_smul {N : ℕ} (c : ℝ) (f : Fin N → ℝ) : linfNorm (c • f) = |c| * linfNorm f := by
  rw [linfNorm_def, linfNorm_def]
  change ‖c • WithLp.toLp ∞ f‖ = ‖c‖ * ‖WithLp.toLp ∞ f‖
  exact norm_smul c _

/-- Vanishing characterization for `linfNorm`. -/
@[simp, grind =]
theorem linfNorm_eq_zero_iff {N : ℕ} (f : Fin N → ℝ) : linfNorm f = 0 ↔ f = 0 := by
  rw [linfNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ congrArg (fun u : PiLp ∞ (fun _ : Fin N ↦ ℝ) ↦ u i) h,
    fun h ↦ by subst h; rfl⟩

/-- Entrywise `l1Norm` bound `l1Norm f ≤ N * linfNorm f`. -/
theorem l1Norm_le_card_mul_linfNorm {N : ℕ} (f : Fin N → ℝ) :
    l1Norm f ≤ (N : ℝ) * linfNorm f := by
  rw [l1Norm_def]
  calc ∑ i : Fin N, |f i|
      ≤ ∑ _i : Fin N, linfNorm f := Finset.sum_le_sum fun i _ ↦ abs_apply_le_linfNorm f i
    _ = (N : ℝ) * linfNorm f := by simp

end Norms

/-! ### 2. Orthogonal complements and subspaces defined by matrix columns -/

section Subspaces

private def dotDualEquiv (N : ℕ) :
    (Fin N → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) where
  toFun f :=
    { toFun := fun v ↦ f ⬝ᵥ v.ofLp
      map_add' := fun u v ↦ by simp [dotProduct_add]
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  invFun φ i := φ (PiLp.single ∞ i 1)
  map_add' f g := LinearMap.ext fun v ↦ by simp [add_dotProduct]
  map_smul' c f := LinearMap.ext fun v ↦ by simp [smul_dotProduct]
  left_inv f := funext fun i ↦ by
    change f ⬝ᵥ (PiLp.single ∞ i (1 : ℝ) : PiLp ∞ (fun _ : Fin N ↦ ℝ)).ofLp = f i
    simp [dotProduct, PiLp.single_apply]
  right_inv φ := LinearMap.ext fun v ↦ by
    have hv : v =
        ∑ i : Fin N, v.ofLp i • (PiLp.single ∞ i (1 : ℝ) : PiLp ∞ (fun _ : Fin N ↦ ℝ)) := by
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    conv_rhs => rw [hv]
    rw [map_sum]
    change (∑ i : Fin N, φ (PiLp.single ∞ i 1) * v.ofLp i) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]

private lemma dotDualEquiv_apply {N : ℕ} (f : Fin N → ℝ) (v : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    dotDualEquiv N f v = f ⬝ᵥ v.ofLp := rfl

private lemma finiteDimensional_piLp_top (N : ℕ) :
    FiniteDimensional ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) :=
  (PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin N ↦ ℝ)).symm.toLinearEquiv.finiteDimensional

/-- The orthogonal complement `V^\perp ⊆ ℝ^N` of a subspace `V ⊆ ℓ_∞^N`. -/
def orthoComplement {N : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) :
    Submodule ℝ (Fin N → ℝ) where
  carrier := {f : Fin N → ℝ | ∀ v ∈ V, f ⬝ᵥ v.ofLp = 0}
  zero_mem' v _ := by simp
  add_mem' hf hg v hv := by simp [add_dotProduct, hf v hv, hg v hv]
  smul_mem' c f hf v hv := by simp [smul_dotProduct, hf v hv]

/-- Membership characterization for `orthoComplement`. -/
@[simp, grind =]
theorem mem_orthoComplement_iff {N : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)))
    (f : Fin N → ℝ) :
    f ∈ orthoComplement V ↔ ∀ v ∈ V, f ⬝ᵥ v.ofLp = 0 := Iff.rfl

private lemma orthoComplement_eq_comap_dualAnnihilator {N : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) :
    orthoComplement V = V.dualAnnihilator.comap (dotDualEquiv N).toLinearMap := by
  ext f
  simp [Submodule.mem_dualAnnihilator, dotDualEquiv_apply]

/-- The subspace `V = {x ∈ ℓ_∞^N : ⟨f^1, x⟩ = ... = ⟨f^m, x⟩ = 0}` cut out by the columns
`f^1, ..., f^m` of a matrix `F : Matrix (Fin N) (Fin m) ℝ`. -/
def subspaceOfCols {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) :
    Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) where
  carrier := {x | ∀ j : Fin m, (fun i ↦ F i j) ⬝ᵥ x.ofLp = 0}
  zero_mem' j := by simp
  add_mem' hx hy j := by simp [dotProduct_add, hx j, hy j]
  smul_mem' c x hx j := by simp [dotProduct_smul, hx j]

/-- Membership characterization for `subspaceOfCols`. -/
@[simp, grind =]
theorem mem_subspaceOfCols_iff {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (x : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    x ∈ subspaceOfCols F ↔ ∀ j : Fin m, (fun i ↦ F i j) ⬝ᵥ x.ofLp = 0 := Iff.rfl

/-- Matrix-vector characterization `x ∈ subspaceOfCols F ↔ Fᵀ *ᵥ x.ofLp = 0`. -/
theorem mem_subspaceOfCols_iff_transpose_mulVec {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (x : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    x ∈ subspaceOfCols F ↔ Fᵀ *ᵥ x.ofLp = 0 := by
  rw [mem_subspaceOfCols_iff, funext_iff]
  rfl

private lemma subspaceOfCols_eq_dualCoannihilator {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) :
    subspaceOfCols F =
      ((Submodule.span ℝ (Set.range fun j i ↦ F i j)).map
        (dotDualEquiv N).toLinearMap).dualCoannihilator := by
  rw [Submodule.map_span, ← Set.range_comp]
  ext x
  rw [mem_subspaceOfCols_iff, ← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span]
  simp only [Set.mem_ofPred_eq, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    Function.comp_apply, LinearEquiv.coe_coe, dotDualEquiv_apply]

/-- Codimension identity `dim V^\perp + dim V = N` for every subspace `V ⊆ ℓ_∞^N`. -/
theorem finrank_orthoComplement_add_finrank {N : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) :
    Module.finrank ℝ (orthoComplement V) + Module.finrank ℝ V = N := by
  have _ := finiteDimensional_piLp_top N
  have h1 : Module.finrank ℝ (orthoComplement V) = Module.finrank ℝ V.dualAnnihilator := by
    rw [orthoComplement_eq_comap_dualAnnihilator, Submodule.comap_equiv_eq_map_symm]
    exact ((dotDualEquiv N).symm.submoduleMap V.dualAnnihilator).finrank_eq.symm
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  have hdim : Module.finrank ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) = N := by
    rw [(PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin N ↦ ℝ)).toLinearEquiv.finrank_eq,
      Module.finrank_fin_fun]
  omega

/-- If the columns of `F` span `orthoComplement V`, then `subspaceOfCols F = V`. -/
theorem subspaceOfCols_eq_of_span_cols {N m : ℕ}
    {V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))} {F : Matrix (Fin N) (Fin m) ℝ}
    (hspan : Submodule.span ℝ (Set.range fun j i ↦ F i j) = orthoComplement V) :
    subspaceOfCols F = V := by
  rw [subspaceOfCols_eq_dualCoannihilator, hspan, orthoComplement_eq_comap_dualAnnihilator,
    Submodule.map_comap_eq_of_surjective (dotDualEquiv N).surjective]
  exact Subspace.dualAnnihilator_dualCoannihilator_eq

/-- The orthogonal complement of `subspaceOfCols F` equals the span of the columns of `F`. -/
theorem orthoComplement_subspaceOfCols_eq_span {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) :
    orthoComplement (subspaceOfCols F) = Submodule.span ℝ (Set.range fun j i ↦ F i j) := by
  have _ := finiteDimensional_piLp_top N
  have _ : FiniteDimensional ℝ (Module.Dual ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) :=
    inferInstance
  let W : Submodule ℝ (Module.Dual ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) :=
    (Submodule.span ℝ (Set.range fun j i ↦ F i j)).map (dotDualEquiv N).toLinearMap
  have _ : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le le_top
  rw [orthoComplement_eq_comap_dualAnnihilator, subspaceOfCols_eq_dualCoannihilator]
  change W.dualCoannihilator.dualAnnihilator.comap (dotDualEquiv N).toLinearMap = _
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq]
  exact Submodule.comap_map_eq_of_injective (dotDualEquiv N).injective _

/-- Two matrices whose columns have the same span cut out the same subspace of `ℓ_∞^N`. -/
theorem subspaceOfCols_eq_of_span_eq {N m k : ℕ}
    {F : Matrix (Fin N) (Fin m) ℝ} {G : Matrix (Fin N) (Fin k) ℝ}
    (hspan : Submodule.span ℝ (Set.range fun j i ↦ F i j) =
      Submodule.span ℝ (Set.range fun j i ↦ G i j)) :
    subspaceOfCols F = subspaceOfCols G := by
  rw [subspaceOfCols_eq_dualCoannihilator, hspan, ← subspaceOfCols_eq_dualCoannihilator]

/-- Codimension of `subspaceOfCols F` when the columns of `F` are linearly independent:
`m + dim (subspaceOfCols F) = N`. -/
theorem finrank_subspaceOfCols_add_eq {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ}
    (hli : LinearIndependent ℝ (fun j i ↦ F i j)) :
    m + Module.finrank ℝ (subspaceOfCols F) = N := by
  have h1 := finrank_orthoComplement_add_finrank (subspaceOfCols F)
  have h2 : Module.finrank ℝ (orthoComplement (subspaceOfCols F)) = m := by
    rw [orthoComplement_subspaceOfCols_eq_span, finrank_span_eq_card hli, Fintype.card_fin]
  omega

/-- Every `m`-codimensional subspace `V ⊆ ℓ_∞^N` (`m + dim V = N`) is cut out by the linearly
independent columns of a matrix `F : Matrix (Fin N) (Fin m) ℝ` spanning `orthoComplement V`. -/
theorem exists_basisMatrix_of_finrank_add_eq {N m : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hcodim : m + Module.finrank ℝ V = N) :
    ∃ F : Matrix (Fin N) (Fin m) ℝ,
      LinearIndependent ℝ (fun j i ↦ F i j) ∧
      Submodule.span ℝ (Set.range fun j i ↦ F i j) = orthoComplement V ∧
      subspaceOfCols F = V := by
  have hdim_sum := finrank_orthoComplement_add_finrank V
  have hdim_orth : Module.finrank ℝ (orthoComplement V) = m := by omega
  have _ : FiniteDimensional ℝ (orthoComplement V) :=
    Submodule.finiteDimensional_of_le (le_top : orthoComplement V ≤ ⊤)
  let b : Module.Basis (Fin m) ℝ (orthoComplement V) :=
    (Module.finBasis ℝ (orthoComplement V)).reindex (finCongr hdim_orth)
  let F : Matrix (Fin N) (Fin m) ℝ := Matrix.of fun i j ↦ (b j : Fin N → ℝ) i
  have hcols : (fun j i ↦ F i j) = fun j ↦ (b j : Fin N → ℝ) := rfl
  have hli : LinearIndependent ℝ (fun j i ↦ F i j) := by
    rw [hcols]
    exact b.linearIndependent.map' (orthoComplement V).subtype (Submodule.ker_subtype _)
  have hspan : Submodule.span ℝ (Set.range fun j i ↦ F i j) = orthoComplement V := by
    rw [hcols]
    have hrange : Set.range (fun j : Fin m ↦ ((b j : orthoComplement V) : Fin N → ℝ)) =
        (orthoComplement V).subtype '' Set.range b := by
      ext x
      simp
    rw [hrange, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact ⟨F, hli, hspan, subspaceOfCols_eq_of_span_cols hspan⟩

end Subspaces

/-! ### 3. Row submatrices and the intrinsic basis of `V^\perp` -/

section IntrinsicBasis

/-- The `m × m` row-submatrix `F_S` obtained by restricting `F : Matrix (Fin N) (Fin m) ℝ` to the
rows indexed by `S` in increasing order. -/
@[expose] def rowSubmatrix {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) : Matrix (Fin m) (Fin m) ℝ :=
  F.submatrix (S.orderEmbOfFin hS) id

/-- Definitional expansion of `rowSubmatrix`. -/
theorem rowSubmatrix_def {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) :
    rowSubmatrix F S hS = F.submatrix (S.orderEmbOfFin hS) id := rfl

@[simp, grind =]
theorem rowSubmatrix_apply {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (a j : Fin m) :
    rowSubmatrix F S hS a j = F (S.orderEmbOfFin hS a) j := rfl

/-- Right matrix multiplication commutes with `rowSubmatrix`. -/
theorem rowSubmatrix_mul {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) :
    rowSubmatrix (F * M) S hS = rowSubmatrix F S hS * M := by
  ext a j
  simp [rowSubmatrix_apply, Matrix.mul_apply]

/-- The `(N - m) × m` complementary row-submatrix `F_{Sᶜ}` obtained by restricting `F` to rows
outside `S` in increasing order. -/
@[expose] def complRowSubmatrix {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) : Matrix (Fin (N - m)) (Fin m) ℝ :=
  F.submatrix (Sᶜ.orderEmbOfFin (by simp [Finset.card_compl, hS])) id

/-- Definitional expansion of `complRowSubmatrix`. -/
theorem complRowSubmatrix_def {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) :
    complRowSubmatrix F S hS =
      F.submatrix (Sᶜ.orderEmbOfFin (by simp [Finset.card_compl, hS])) id := rfl

@[simp, grind =]
theorem complRowSubmatrix_apply {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (b : Fin (N - m)) (j : Fin m) :
    complRowSubmatrix F S hS b j =
      F (Sᶜ.orderEmbOfFin (by simp [Finset.card_compl, hS]) b) j := rfl

/-- The `m × m` principal submatrix `P_S^S` of a square matrix `P : Matrix (Fin N) (Fin N) ℝ`. -/
@[expose] def principalSubmatrix {N m : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) : Matrix (Fin m) (Fin m) ℝ :=
  P.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)

/-- Definitional expansion of `principalSubmatrix`. -/
theorem principalSubmatrix_def {N m : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) :
    principalSubmatrix P S hS = P.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS) := rfl

@[simp, grind =]
theorem principalSubmatrix_apply {N m : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (a b : Fin m) :
    principalSubmatrix P S hS a b = P (S.orderEmbOfFin hS a) (S.orderEmbOfFin hS b) := rfl

@[simp]
theorem principalSubmatrix_one {N m : ℕ} (S : Finset (Fin N)) (hS : S.card = m) :
    principalSubmatrix (1 : Matrix (Fin N) (Fin N) ℝ) S hS = 1 := by
  ext a b
  simp [Matrix.one_apply]

@[simp]
theorem principalSubmatrix_sub {N m : ℕ} (P Q : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) :
    principalSubmatrix (P - Q) S hS = principalSubmatrix P S hS - principalSubmatrix Q S hS := by
  ext a b
  simp

/-- Splitting `Fᵀ *ᵥ v` into `F_Sᵀ *ᵥ v_S + F_{Sᶜ}ᵀ *ᵥ v_{Sᶜ}`. -/
theorem transpose_mulVec_eq_rowSubmatrix_add_compl {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (v : Fin N → ℝ) :
    Fᵀ *ᵥ v =
      (rowSubmatrix F S hS)ᵀ *ᵥ (v ∘ S.orderEmbOfFin hS) +
      (complRowSubmatrix F S hS)ᵀ *ᵥ
        (v ∘ Sᶜ.orderEmbOfFin (by simp [Finset.card_compl, hS])) := by
  ext j
  simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply]
  rw [← Finset.sum_add_sum_compl (s := S) (fun i ↦ F i j * v i)]
  have h1 : (∑ i ∈ S, F i j * v i) =
      ∑ a : Fin m, rowSubmatrix F S hS a j * (v ∘ S.orderEmbOfFin hS) a := by
    conv_lhs => rw [← S.map_orderEmbOfFin_univ hS]
    rw [Finset.sum_map]
    rfl
  have hSc : Sᶜ.card = N - m := by simp [Finset.card_compl, hS]
  have h2 : (∑ i ∈ Sᶜ, F i j * v i) =
      ∑ b : Fin (N - m), complRowSubmatrix F S hS b j *
        (v ∘ Sᶜ.orderEmbOfFin hSc) b := by
    conv_lhs => rw [← Sᶜ.map_orderEmbOfFin_univ hSc]
    rw [Finset.sum_map]
    rfl
  rw [h1, h2]

/-- The 0-based position of `k ∈ S` in the increasing enumeration of `S`. -/
@[expose] def rowIndexPos {N m : ℕ} (S : Finset (Fin N)) (hS : S.card = m)
    (k : Fin N) (hk : k ∈ S) : Fin m :=
  (S.orderIsoOfFin hS).symm ⟨k, hk⟩

/-- Definitional formula for `rowIndexPos`. -/
theorem rowIndexPos_def {N m : ℕ} (S : Finset (Fin N)) (hS : S.card = m)
    (k : Fin N) (hk : k ∈ S) :
    rowIndexPos S hS k hk = (S.orderIsoOfFin hS).symm ⟨k, hk⟩ := rfl

@[simp]
theorem orderEmbOfFin_rowIndexPos {N m : ℕ} (S : Finset (Fin N)) (hS : S.card = m)
    (k : Fin N) (hk : k ∈ S) :
    S.orderEmbOfFin hS (rowIndexPos S hS k hk) = k := by
  rw [rowIndexPos_def, ← Finset.coe_orderIsoOfFin_apply, (S.orderIsoOfFin hS).apply_symm_apply]

@[simp]
theorem rowIndexPos_orderEmbOfFin {N m : ℕ} (S : Finset (Fin N)) (hS : S.card = m)
    (a : Fin m) :
    rowIndexPos S hS (S.orderEmbOfFin hS a) (S.orderEmbOfFin_mem hS a) = a := by
  apply (S.orderEmbOfFin hS).injective
  rw [orderEmbOfFin_rowIndexPos]

/-- If the columns of `F : Matrix (Fin N) (Fin m) ℝ` are linearly independent, then there exists
an `m`-element row subset `S` such that `(rowSubmatrix F S hS).det ≠ 0`. -/
theorem exists_rowSubmatrix_det_ne_zero_of_linearIndependent {N m : ℕ}
    {F : Matrix (Fin N) (Fin m) ℝ} (hli : LinearIndependent ℝ (fun j i ↦ F i j)) :
    ∃ (S : Finset (Fin N)) (hS : S.card = m), (rowSubmatrix F S hS).det ≠ 0 := by
  obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
    (show LinearIndependent ℝ Fᵀ.row from hli)
  have he' : (F.submatrix e id).det ≠ 0 := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
    exact he
  let S : Finset (Fin N) := Finset.univ.image e
  have hS : S.card = m := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  let φ : Fin m → S := fun a ↦ ⟨e a, Finset.mem_image_of_mem e (Finset.mem_univ a)⟩
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    e.injective (congrArg Subtype.val hab)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by simp [Fintype.card_coe, hS]⟩
  let σ : Equiv.Perm (Fin m) := (S.orderIsoOfFin hS).toEquiv.trans (Equiv.ofBijective φ hφ_bij).symm
  have hcomp : ∀ b : Fin m, e (σ b) = S.orderEmbOfFin hS b := fun b ↦ by
    have hval : φ (σ b) = S.orderIsoOfFin hS b := by
      change (Equiv.ofBijective φ hφ_bij)
        ((Equiv.ofBijective φ hφ_bij).symm (S.orderIsoOfFin hS b)) = _
      exact (Equiv.ofBijective φ hφ_bij).apply_symm_apply _
    simpa [φ] using congrArg Subtype.val hval
  have hrow : rowSubmatrix F S hS = (F.submatrix e id).submatrix σ id := by
    ext b j
    simp [rowSubmatrix_apply, hcomp]
  refine ⟨S, hS, ?_⟩
  rw [hrow, Matrix.det_permute]
  exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) he'

/-- If `(rowSubmatrix F S hS).det ≠ 0`, then the columns of `F` are linearly independent. -/
theorem linearIndependent_cols_of_det_rowSubmatrix_ne_zero {N m : ℕ}
    {F : Matrix (Fin N) (Fin m) ℝ} {S : Finset (Fin N)} {hS : S.card = m}
    (hdet : (rowSubmatrix F S hS).det ≠ 0) :
    LinearIndependent ℝ (fun j i ↦ F i j) := by
  have hli_sub := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  rw [Fintype.linearIndependent_iff] at hli_sub ⊢
  intro c hc
  refine hli_sub c (funext fun a ↦ ?_)
  have hval := congrFun hc (S.orderEmbOfFin hS a)
  simpa [Matrix.col, rowSubmatrix_apply] using hval

/-- The `k`-th intrinsic basis vector `h(S)^k ∈ ℝ^N` associated with a subset `S ⊆ Fin N` of
size `m`, defined entrywise by `det(F_S[row_k ← row_i]) / det(F_S)` for `k ∈ S` (and `0` off `S`).
-/
@[expose] noncomputable def intrinsicBasisVec {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (k : Fin N) : Fin N → ℝ :=
  fun i ↦ by
    classical
    exact if hk : k ∈ S then
      ((rowSubmatrix F S hS).updateRow (rowIndexPos S hS k hk) (F i)).det /
        (rowSubmatrix F S hS).det
    else 0

/-- Definitional formula for `intrinsicBasisVec`. -/
theorem intrinsicBasisVec_def {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (k : Fin N) (i : Fin N) :
    intrinsicBasisVec F S hS k i = by
      classical
      exact if hk : k ∈ S then
        ((rowSubmatrix F S hS).updateRow (rowIndexPos S hS k hk) (F i)).det /
          (rowSubmatrix F S hS).det
      else 0 := rfl

/-- Evaluation of `intrinsicBasisVec` when `k ∈ S`. -/
@[simp, grind =]
theorem intrinsicBasisVec_apply {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) {k : Fin N} (hk : k ∈ S) (i : Fin N) :
    intrinsicBasisVec F S hS k i =
      ((rowSubmatrix F S hS).updateRow (rowIndexPos S hS k hk) (F i)).det /
        (rowSubmatrix F S hS).det := by
  rw [intrinsicBasisVec_def]
  split_ifs
  rfl

/-- Evaluation of `intrinsicBasisVec` when `k ∉ S`. -/
@[simp, grind =]
theorem intrinsicBasisVec_apply_not_mem {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) {k : Fin N} (hk : k ∉ S) :
    intrinsicBasisVec F S hS k = 0 := by
  ext i
  rw [intrinsicBasisVec_def]
  split_ifs
  rfl

/-- The `N × m` intrinsic basis matrix `H(S)` whose `a`-th column is `h(S)^{S_a}`. -/
@[expose] noncomputable def intrinsicBasisMatrix {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) : Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun i a ↦ intrinsicBasisVec F S hS (S.orderEmbOfFin hS a) i

/-- Definitional formula for `intrinsicBasisMatrix`. -/
theorem intrinsicBasisMatrix_def {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) :
    intrinsicBasisMatrix F S hS =
      Matrix.of fun i a ↦ intrinsicBasisVec F S hS (S.orderEmbOfFin hS a) i := rfl

@[simp, grind =]
theorem intrinsicBasisMatrix_apply {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (i : Fin N) (a : Fin m) :
    intrinsicBasisMatrix F S hS i a = intrinsicBasisVec F S hS (S.orderEmbOfFin hS a) i := rfl

/-- When `det(F_S) ≠ 0`, `H(S) = F * F_S⁻¹`. -/
theorem intrinsicBasisMatrix_eq_mul_inv {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0) :
    intrinsicBasisMatrix F S hS = F * (rowSubmatrix F S hS)⁻¹ := by
  ext i a
  have ha : S.orderEmbOfFin hS a ∈ S := S.orderEmbOfFin_mem hS a
  rw [intrinsicBasisMatrix_apply, intrinsicBasisVec_apply F S hS ha i, rowIndexPos_orderEmbOfFin]
  have hcramer := Matrix.submatrix_mul_inv_apply (A := F) (S := S.orderEmbOfFin hS)
    (T := (id : Fin m → Fin m)) (isUnit_iff_ne_zero.mpr hdet) i a
  have hsubF : F.submatrix id id = F := by ext x y; rfl
  have hsubU : F.submatrix (Function.update (S.orderEmbOfFin hS) a i) id =
      (rowSubmatrix F S hS).updateRow a (F i) := by
    ext b j
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb, rowSubmatrix_apply]
  rw [hsubF, ← rowSubmatrix_def, hsubU] at hcramer
  exact hcramer.symm

/-- Matrix factorization `F = H(S) * F_S` when `det(F_S) ≠ 0`. -/
theorem eq_intrinsicBasisMatrix_mul_rowSubmatrix {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0) :
    F = intrinsicBasisMatrix F S hS * rowSubmatrix F S hS := by
  rw [intrinsicBasisMatrix_eq_mul_inv F S hS hdet, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]

/-- Restricting `H(S)` to the rows indexed by `S` yields the `m × m` identity matrix. -/
@[simp]
theorem rowSubmatrix_intrinsicBasisMatrix {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0) :
    rowSubmatrix (intrinsicBasisMatrix F S hS) S hS = 1 := by
  rw [intrinsicBasisMatrix_eq_mul_inv F S hS hdet, rowSubmatrix_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]

/-- Expansion of `h(S)^k` in the columns of `F`: `h(S)^k = ∑ j, (F_S⁻¹) j (pos k) • f^j`. -/
theorem intrinsicBasisVec_eq_sum_cols {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0)
    {k : Fin N} (hk : k ∈ S) :
    intrinsicBasisVec F S hS k =
      ∑ j : Fin m, (rowSubmatrix F S hS)⁻¹ j (rowIndexPos S hS k hk) • fun i ↦ F i j := by
  ext i
  have h := congrFun (congrFun (intrinsicBasisMatrix_eq_mul_inv F S hS hdet) i)
    (rowIndexPos S hS k hk)
  simp only [intrinsicBasisMatrix_apply, orderEmbOfFin_rowIndexPos, Matrix.mul_apply] at h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Every intrinsic basis vector `h(S)^k` (`k ∈ S`) lies in the column span of `F`. -/
theorem intrinsicBasisVec_mem_span_cols {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0)
    {k : Fin N} (hk : k ∈ S) :
    intrinsicBasisVec F S hS k ∈ Submodule.span ℝ (Set.range fun j i ↦ F i j) := by
  rw [intrinsicBasisVec_eq_sum_cols F S hS hdet hk]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Every intrinsic basis vector `h(S)^k` (`k ∈ S`) belongs to `(subspaceOfCols F)^\perp`. -/
theorem intrinsicBasisVec_mem_orthoComplement {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0)
    {k : Fin N} (hk : k ∈ S) :
    intrinsicBasisVec F S hS k ∈ orthoComplement (subspaceOfCols F) := by
  rw [orthoComplement_subspaceOfCols_eq_span]
  exact intrinsicBasisVec_mem_span_cols F S hS hdet hk

/-- Position-indexed Laplace expansion of `h(S)^k_i` (`Codim_v3.tex`, line 455, using
`rowIndexPos S hS k hk` rather than ambient `k`):
`h(S)^k_i = (det F_S)⁻¹ * ∑ j, (-1)^(pos(k) + j) * F i j * det(F_{S \ {k}}^{[1:m] \ {j}})`. -/
theorem intrinsicBasisVec_eq_laplace_sum {N r : ℕ} (F : Matrix (Fin N) (Fin (r + 1)) ℝ)
    (S : Finset (Fin N)) (hS : S.card = r + 1) {k : Fin N} (hk : k ∈ S) (i : Fin N) :
    intrinsicBasisVec F S hS k i =
      ((rowSubmatrix F S hS).det)⁻¹ *
        ∑ j : Fin (r + 1),
          (-1 : ℝ) ^ ((rowIndexPos S hS k hk : ℕ) + (j : ℕ)) * F i j *
            (F.submatrix
              ((S.erase k).orderEmbOfFin (by rw [Finset.card_erase_of_mem hk, hS]; rfl))
              ((Finset.univ.erase j).orderEmbOfFin (k := r)
                (by simp [Finset.card_erase_of_mem]))).det := by
  let a : Fin (r + 1) := rowIndexPos S hS k hk
  have hSk : (S.erase k).card = r := by rw [Finset.card_erase_of_mem hk, hS]; rfl
  have hrow_emb : (S.orderEmbOfFin hS) ∘ a.succAbove = (S.erase k).orderEmbOfFin hSk := by
    refine Finset.orderEmbOfFin_unique hSk (fun b ↦ ?_) ?_
    · rw [Finset.mem_erase]
      refine ⟨fun heq ↦ ?_, S.orderEmbOfFin_mem hS _⟩
      have heq' : S.orderEmbOfFin hS (a.succAbove b) = S.orderEmbOfFin hS a := by
        simpa [a] using heq
      exact Fin.succAbove_ne a b ((S.orderEmbOfFin hS).injective heq')
    · exact (S.orderEmbOfFin hS).strictMono.comp (Fin.strictMono_succAbove a)
  have hcol_emb (j : Fin (r + 1)) :
      j.succAbove = (Finset.univ.erase j).orderEmbOfFin (k := r)
        (by simp [Finset.card_erase_of_mem]) :=
    Finset.orderEmbOfFin_unique
      (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        rfl)
      (fun b ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne j b, Finset.mem_univ _⟩)
      (Fin.strictMono_succAbove j)
  rw [intrinsicBasisVec_apply F S hS hk i,
    Matrix.det_succ_row ((rowSubmatrix F S hS).updateRow a (F i)) a, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hupd_sub : ((rowSubmatrix F S hS).updateRow a (F i)).submatrix a.succAbove j.succAbove =
      F.submatrix ((S.erase k).orderEmbOfFin hSk)
        ((Finset.univ.erase j).orderEmbOfFin (k := r) (by simp [Finset.card_erase_of_mem])) := by
    ext x y
    rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne a x), rowSubmatrix_apply,
      Matrix.submatrix_apply, ← hrow_emb, ← hcol_emb j]
    rfl
  rw [Matrix.updateRow_self, hupd_sub]

/-- Kronecker-delta property on `S`: `h(S)^k_i = if i = k then 1 else 0` for `i, k ∈ S`. -/
theorem intrinsicBasisVec_apply_mem_eq_ite {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0)
    {k i : Fin N} (hk : k ∈ S) (hi : i ∈ S) :
    intrinsicBasisVec F S hS k i = if i = k then 1 else 0 := by
  let a := rowIndexPos S hS k hk
  let b := rowIndexPos S hS i hi
  have hsub := congrFun (congrFun (rowSubmatrix_intrinsicBasisMatrix F S hS hdet) b) a
  simp only [a, b, rowSubmatrix_apply, intrinsicBasisMatrix_apply, orderEmbOfFin_rowIndexPos,
    Matrix.one_apply] at hsub
  rw [hsub]
  have hab : rowIndexPos S hS i hi = rowIndexPos S hS k hk ↔ i = k := by
    constructor
    · intro h
      have h' := congrArg (S.orderEmbOfFin hS) h
      simpa using h'
    · intro h
      subst h
      rfl
  simp [hab]

/-- Linear independence of the intrinsic basis `(h(S)^k, k ∈ S)`. -/
theorem linearIndependent_intrinsicBasisVec {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0) :
    LinearIndependent ℝ (fun a : Fin m ↦ intrinsicBasisVec F S hS (S.orderEmbOfFin hS a)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have hval := congrFun hc (S.orderEmbOfFin hS a)
  rw [Finset.sum_apply, Pi.zero_apply] at hval
  have hterm (b : Fin m) :
      c b • intrinsicBasisVec F S hS (S.orderEmbOfFin hS b) (S.orderEmbOfFin hS a) =
        if b = a then c a else 0 := by
    rw [smul_eq_mul, intrinsicBasisVec_apply_mem_eq_ite F S hS hdet
      (S.orderEmbOfFin_mem hS b) (S.orderEmbOfFin_mem hS a)]
    by_cases hba : b = a
    · subst hba; simp
    · have hne : S.orderEmbOfFin hS a ≠ S.orderEmbOfFin hS b :=
        fun heq ↦ hba ((S.orderEmbOfFin hS).injective heq).symm
      simp [hba, hne]
  simp only [Pi.smul_apply] at hval
  simp_rw [hterm] at hval
  simpa using hval

/-- Any `f` in the column span of `F` expands in the intrinsic basis as `f = ∑ k ∈ S, f k • h(S)^k`.
-/
theorem eq_sum_intrinsicBasisVec {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0)
    {f : Fin N → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range fun j i ↦ F i j)) :
    f = ∑ k ∈ S, f k • intrinsicBasisVec F S hS k := by
  let d : Fin N → ℝ := f - ∑ k ∈ S, f k • intrinsicBasisVec F S hS k
  have hd_mem : d ∈ Submodule.span ℝ (Set.range fun j i ↦ F i j) := by
    refine Submodule.sub_mem _ hf (Submodule.sum_mem _ fun k hk ↦ ?_)
    exact Submodule.smul_mem _ _ (intrinsicBasisVec_mem_span_cols F S hS hdet hk)
  have hd_zero_S : ∀ i ∈ S, d i = 0 := by
    intro i hi
    simp only [d, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
    symm
    rw [Finset.sum_eq_single i]
    · rw [intrinsicBasisVec_apply_mem_eq_ite F S hS hdet hi hi]; simp
    · intro k hk hki
      rw [intrinsicBasisVec_apply_mem_eq_ite F S hS hdet hk hi]; simp [hki.symm]
    · intro hni; exact (hni hi).elim
  rw [Submodule.mem_span_range_iff_exists_fun] at hd_mem
  obtain ⟨c, hc⟩ := hd_mem
  have hc_sub : rowSubmatrix F S hS *ᵥ c = 0 := by
    ext a
    simp only [mulVec, dotProduct, rowSubmatrix_apply, Pi.zero_apply]
    have hca : (∑ j : Fin m, c j • fun i ↦ F i j) (S.orderEmbOfFin hS a) =
        d (S.orderEmbOfFin hS a) := congrFun hc _
    rw [hd_zero_S _ (S.orderEmbOfFin_mem hS a)] at hca
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hca
    calc ∑ j : Fin m, F (S.orderEmbOfFin hS a) j * c j
        = ∑ j : Fin m, c j * F (S.orderEmbOfFin hS a) j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = 0 := hca
  have hc_zero : c = 0 := by
    have hmul := congrArg ((rowSubmatrix F S hS)⁻¹ *ᵥ ·) hc_sub
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  have hd0 : d = 0 := by
    rw [← hc, hc_zero]
    simp
  exact sub_eq_zero.mp hd0

/-- Multiplying `F` on the right by an invertible `m × m` matrix `M` leaves `intrinsicBasisVec`
unchanged. -/
theorem intrinsicBasisVec_mul_right_eq {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (S : Finset (Fin N)) (hS : S.card = m)
    (hdet : (rowSubmatrix F S hS).det ≠ 0) (hM : M.det ≠ 0) (k : Fin N) :
    intrinsicBasisVec (F * M) S hS k = intrinsicBasisVec F S hS k := by
  by_cases hk : k ∈ S
  · have hdetFM : (rowSubmatrix (F * M) S hS).det ≠ 0 := by
      rw [rowSubmatrix_mul, Matrix.det_mul]
      exact mul_ne_zero hdet hM
    have hmat : intrinsicBasisMatrix (F * M) S hS = intrinsicBasisMatrix F S hS := by
      have h1 := eq_intrinsicBasisMatrix_mul_rowSubmatrix F S hS hdet
      have h2 := intrinsicBasisMatrix_eq_mul_inv (F * M) S hS hdetFM
      calc intrinsicBasisMatrix (F * M) S hS
          = (F * M) * (rowSubmatrix (F * M) S hS)⁻¹ := h2
        _ = ((intrinsicBasisMatrix F S hS * rowSubmatrix F S hS) * M) *
              (rowSubmatrix F S hS * M)⁻¹ := by rw [← h1, rowSubmatrix_mul]
        _ = intrinsicBasisMatrix F S hS *
              ((rowSubmatrix F S hS * M) * (rowSubmatrix F S hS * M)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = intrinsicBasisMatrix F S hS * (1 : Matrix (Fin m) (Fin m) ℝ) := by
            have hdetFM' : IsUnit (rowSubmatrix F S hS * M).det := by
              rw [isUnit_iff_ne_zero, Matrix.det_mul]
              exact mul_ne_zero hdet hM
            rw [Matrix.mul_nonsing_inv _ hdetFM']
        _ = intrinsicBasisMatrix F S hS := Matrix.mul_one _
    ext i
    have hval := congrFun (congrFun hmat i) (rowIndexPos S hS k hk)
    simpa [intrinsicBasisMatrix_apply] using hval
  · simp [hk]

/-- Basis independence of `intrinsicBasisVec`: if `F` and `G` have the same column span and both
have nonsingular `S`-row submatrices, then `h_F(S)^k = h_G(S)^k` for all `k`. -/
theorem intrinsicBasisVec_basis_independent {N m : ℕ}
    (F G : Matrix (Fin N) (Fin m) ℝ) (S : Finset (Fin N)) (hS : S.card = m)
    (hFdet : (rowSubmatrix F S hS).det ≠ 0) (hGdet : (rowSubmatrix G S hS).det ≠ 0)
    (hspan : Submodule.span ℝ (Set.range fun j i ↦ F i j) =
      Submodule.span ℝ (Set.range fun j i ↦ G i j)) (k : Fin N) :
    intrinsicBasisVec F S hS k = intrinsicBasisVec G S hS k := by
  by_cases hk : k ∈ S
  · have hG_eq : G = intrinsicBasisMatrix F S hS * rowSubmatrix G S hS := by
      ext i j
      have hcol_mem : (fun r ↦ G r j) ∈ Submodule.span ℝ (Set.range fun c r ↦ F r c) := by
        rw [hspan]
        exact Submodule.subset_span ⟨j, rfl⟩
      have hexp := congrFun (eq_sum_intrinsicBasisVec F S hS hFdet hcol_mem) i
      rw [Finset.sum_apply] at hexp
      conv_lhs => rw [hexp]
      calc ∑ c ∈ S, (G c j • intrinsicBasisVec F S hS c) i
          = ∑ c : ↥S, G c.1 j * intrinsicBasisVec F S hS c.1 i := by
            rw [← Finset.sum_coe_sort S]
            rfl
        _ = ∑ a : Fin m, G (S.orderEmbOfFin hS a) j *
              intrinsicBasisVec F S hS (S.orderEmbOfFin hS a) i := by
            refine Fintype.sum_equiv (S.orderIsoOfFin hS).symm.toEquiv _ _ fun c ↦ ?_
            have hc : S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm c) = c.1 := by
              rw [← Finset.coe_orderIsoOfFin_apply, (S.orderIsoOfFin hS).apply_symm_apply]
            dsimp
            rw [hc]
        _ = (intrinsicBasisMatrix F S hS * rowSubmatrix G S hS) i j := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [intrinsicBasisMatrix_apply, rowSubmatrix_apply, mul_comm]
    have hmat : intrinsicBasisMatrix G S hS = intrinsicBasisMatrix F S hS := by
      calc intrinsicBasisMatrix G S hS
          = G * (rowSubmatrix G S hS)⁻¹ := intrinsicBasisMatrix_eq_mul_inv G S hS hGdet
        _ = (intrinsicBasisMatrix F S hS * rowSubmatrix G S hS) * (rowSubmatrix G S hS)⁻¹ := by
            conv_lhs => arg 1; rw [hG_eq]
        _ = intrinsicBasisMatrix F S hS * (rowSubmatrix G S hS * (rowSubmatrix G S hS)⁻¹) :=
            Matrix.mul_assoc _ _ _
        _ = intrinsicBasisMatrix F S hS * (1 : Matrix (Fin m) (Fin m) ℝ) := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hGdet)]
        _ = intrinsicBasisMatrix F S hS := Matrix.mul_one _
    ext i
    have hval := congrFun (congrFun hmat i) (rowIndexPos S hS k hk)
    simpa [intrinsicBasisMatrix_apply] using hval.symm
  · simp [hk]

/-- On `Sᶜ`, `∑ i ∈ Sᶜ, |h(S)^k_i| = ‖h(S)^k‖₁ - 1` whenever `k ∈ S` and `det(F_S) ≠ 0`. -/
theorem sum_compl_abs_intrinsicBasisVec_eq {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0)
    {k : Fin N} (hk : k ∈ S) :
    ∑ i ∈ Sᶜ, |intrinsicBasisVec F S hS k i| = l1Norm (intrinsicBasisVec F S hS k) - 1 := by
  have hS_sum : ∑ i ∈ S, |intrinsicBasisVec F S hS k i| = 1 := by
    have hcongr : ∑ i ∈ S, |intrinsicBasisVec F S hS k i| =
        ∑ i ∈ S, (if i = k then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [intrinsicBasisVec_apply_mem_eq_ite F S hS hdet hk hi]
      split_ifs <;> simp
    rw [hcongr, Finset.sum_ite_eq']
    simp [hk]
  rw [l1Norm_eq_sum_add_sum_compl _ S, hS_sum]
  ring

/-- Lower bound `1 ≤ ‖h(S)^k‖₁` for `k ∈ S` when `det(F_S) ≠ 0`. -/
theorem one_le_l1Norm_intrinsicBasisVec {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0)
    {k : Fin N} (hk : k ∈ S) :
    1 ≤ l1Norm (intrinsicBasisVec F S hS k) := by
  have h := sum_compl_abs_intrinsicBasisVec_eq F S hS hdet hk
  have hnn : 0 ≤ ∑ i ∈ Sᶜ, |intrinsicBasisVec F S hS k i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

/-- The maximum `ℓ₁` norm `sup_{k ∈ S} ‖h(S)^k‖₁` of the intrinsic basis vectors, taking value `0`
when `S` is empty. -/
@[expose] noncomputable def maxIntrinsicL1Norm {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) : ℝ :=
  sSup ((fun k ↦ l1Norm (intrinsicBasisVec F S hS k)) '' (S : Set (Fin N)))

/-- Definitional formula for `maxIntrinsicL1Norm`. -/
theorem maxIntrinsicL1Norm_def {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) :
    maxIntrinsicL1Norm F S hS =
      sSup ((fun k ↦ l1Norm (intrinsicBasisVec F S hS k)) '' (S : Set (Fin N))) := rfl

/-- Nonnegativity of `maxIntrinsicL1Norm`. -/
theorem maxIntrinsicL1Norm_nonneg {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) : 0 ≤ maxIntrinsicL1Norm F S hS := by
  rw [maxIntrinsicL1Norm_def]
  exact Real.sSup_nonneg fun y ⟨k, _, hk⟩ ↦ hk ▸ l1Norm_nonneg _

/-- Each `‖h(S)^k‖₁` (`k ∈ S`) is bounded above by `maxIntrinsicL1Norm F S hS`. -/
theorem l1Norm_intrinsicBasisVec_le_maxIntrinsicL1Norm {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) {k : Fin N} (hk : k ∈ S) :
    l1Norm (intrinsicBasisVec F S hS k) ≤ maxIntrinsicL1Norm F S hS := by
  rw [maxIntrinsicL1Norm_def]
  exact le_csSup (S.finite_toSet.image _).bddAbove ⟨k, hk, rfl⟩

/-- Upper-bound characterization for `maxIntrinsicL1Norm` when `S` is nonempty. -/
theorem maxIntrinsicL1Norm_le_iff {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hSne : S.Nonempty) (c : ℝ) :
    maxIntrinsicL1Norm F S hS ≤ c ↔ ∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ c := by
  refine ⟨fun h k hk ↦ (l1Norm_intrinsicBasisVec_le_maxIntrinsicL1Norm F S hS hk).trans h,
    fun h ↦ ?_⟩
  rw [maxIntrinsicL1Norm_def]
  exact csSup_le (hSne.to_set.image _) fun y ⟨k, hk, hky⟩ ↦ hky ▸ h k hk

/-- Equivalence between `maxIntrinsicL1Norm F S hS ≤ c` and `∀ k ∈ S, ‖h(S)^k‖₁ ≤ c` for any
nonnegative bound `0 ≤ c` (including `m = 0`). -/
theorem maxIntrinsicL1Norm_le_iff_of_nonneg {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) {c : ℝ} (hc : 0 ≤ c) :
    maxIntrinsicL1Norm F S hS ≤ c ↔ ∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ c := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [maxIntrinsicL1Norm_def, hc]
  · exact maxIntrinsicL1Norm_le_iff F S hS hSne c

/-- Operator-norm correspondence (`Codim_v3.tex`, lines 530--539): when `1 ≤ m` and `det(F_S) ≠ 0`,
`max_{k ∈ S} ‖h(S)^k‖₁ - 1` equals the maximum row `ℓ₁` norm of `-(F_S⁻¹ᵀ * F_{Sᶜ}ᵀ)`. -/
theorem maxIntrinsicL1Norm_sub_one_eq_maxRowL1Norm {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hm : 1 ≤ m) (hdet : (rowSubmatrix F S hS).det ≠ 0) :
    maxIntrinsicL1Norm F S hS - 1 =
      maxRowL1Norm (-((rowSubmatrix F S hS)⁻¹ᵀ * (complRowSubmatrix F S hS)ᵀ)) := by
  let B := -((rowSubmatrix F S hS)⁻¹ᵀ * (complRowSubmatrix F S hS)ᵀ)
  have hSc : Sᶜ.card = N - m := by simp [Finset.card_compl, hS]
  have hrow (a : Fin m) :
      rowL1Norm B a = l1Norm (intrinsicBasisVec F S hS (S.orderEmbOfFin hS a)) - 1 := by
    rw [rowL1Norm_def, ← sum_compl_abs_intrinsicBasisVec_eq F S hS hdet (S.orderEmbOfFin_mem hS a)]
    conv_rhs => rw [← Sᶜ.map_orderEmbOfFin_univ hSc, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hmul : (F * (rowSubmatrix F S hS)⁻¹) (Sᶜ.orderEmbOfFin hSc b) a =
        -(B a b) := by
      simp only [B, Matrix.neg_apply, neg_neg, Matrix.mul_apply, Matrix.transpose_apply,
        complRowSubmatrix_apply]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hint := congrFun (congrFun (intrinsicBasisMatrix_eq_mul_inv F S hS hdet)
      (Sᶜ.orderEmbOfFin hSc b)) a
    rw [intrinsicBasisMatrix_apply] at hint
    change ‖B a b‖ = |intrinsicBasisVec F S hS (S.orderEmbOfFin hS a) (Sᶜ.orderEmbOfFin hSc b)|
    rw [Real.norm_eq_abs, hint, hmul, abs_neg]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add, maxIntrinsicL1Norm_le_iff F S hS hSne]
    intro k hk
    let a := rowIndexPos S hS k hk
    have ha : S.orderEmbOfFin hS a = k := orderEmbOfFin_rowIndexPos S hS k hk
    have hle : rowL1Norm B a ≤ maxRowL1Norm B := rowL1Norm_le_maxRowL1Norm B a
    rw [hrow a, ha] at hle
    linarith
  · obtain ⟨k₀, hk₀⟩ := hSne
    have h1 : 1 ≤ maxIntrinsicL1Norm F S hS :=
      (one_le_l1Norm_intrinsicBasisVec F S hS hdet hk₀).trans
        (l1Norm_intrinsicBasisVec_le_maxIntrinsicL1Norm F S hS hk₀)
    refine (maxRowL1Norm_le_iff _).mpr ⟨sub_nonneg.mpr h1, fun a ↦ ?_⟩
    rw [hrow a]
    linarith [l1Norm_intrinsicBasisVec_le_maxIntrinsicL1Norm F S hS (S.orderEmbOfFin_mem hS a)]

/-- Unconditional `max {1, ·}` variant of `maxIntrinsicL1Norm_sub_one_eq_maxRowL1Norm` valid for
all `m ≥ 0` (including `m = 0`). -/
theorem max_one_maxIntrinsicL1Norm_sub_one_eq {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (S : Finset (Fin N)) (hS : S.card = m) (hdet : (rowSubmatrix F S hS).det ≠ 0) :
    max 1 (maxIntrinsicL1Norm F S hS - 1) =
      max 1 (maxRowL1Norm (-((rowSubmatrix F S hS)⁻¹ᵀ * (complRowSubmatrix F S hS)ᵀ))) := by
  by_cases hm : 1 ≤ m
  · rw [maxIntrinsicL1Norm_sub_one_eq_maxRowL1Norm F S hS hm hdet]
  · obtain rfl : m = 0 := by omega
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
    have h1 : maxIntrinsicL1Norm F ∅ hS = 0 := by simp [maxIntrinsicL1Norm_def]
    have h2 : maxRowL1Norm (-((rowSubmatrix F ∅ hS)⁻¹ᵀ * (complRowSubmatrix F ∅ hS)ᵀ)) = 0 := by
      exact maxRowL1Norm_of_isEmpty _
    rw [h1, h2]
    norm_num

end IntrinsicBasis

end Papers.arxiv_2509_16807
