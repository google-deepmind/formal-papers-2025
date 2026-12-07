module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Sebastian Degen, "The
   polytope of all $q$-rank functions", arXiv:2505.08018, https://arxiv.org/abs/2505.08018v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Duality
public import PaperLib.Combinatorics.QMatroid.Polymatroid
public import PaperLib.Combinatorics.QMatroid.Representable
public import PaperLib.InformationTheory.Coding.Gabidulin
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2505_08018.ConvexCombination
public import Papers.arxiv_2505_08018.Polytope

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Representable $q$-Polymatroids from Rank-Metric Codes

Section 8 (`\label{sec: rep_q_polymats}`, lines 1268–1416) of Gianira N. Alfarano and Sebastian
Degen, *The polytope of all $q$-rank functions* (`arXiv:2505.08018`): matrix-code and
vector-code $q$-(poly)matroids, distance bounds, MRD rank formulas, convex combinations of
$[n \times (n - 1)]$ MRD codes, Gabidulin witnesses, and extremal vs. non-extremal codes.

## Main declarations

- Matrix & vector codes: `orthCompl`, `codeSupportSubspace`, `qPolymatroidOfCode`,
  `IsRepresentableQPolymatroid`, `isRepresentableQPolymatroid_qPolymatroidOfCode`,
  `vectorCodeSubspace`, `mem_vectorCodeSubspace_iff_span_cols`, `qMatroidOfVectorCode`,
  `qPolymatroidOfCode_basisCoordMatrixTranspose`, `qMatroidOfVectorCode_span_range_eq_ofMatrix`.
- Distance & MRD results: `qPolymatroidOfCode_rk_of_gt_sub_minRankDist`,
  `qPolymatroidOfCode_rk_of_lt_dual_minRankDist`, `qPolymatroidOfCode_top_eq_free`,
  `prop84_literal_dim_div_counterexample`, `minRankDist_delsarteDual_of_isMRD`,
  `qPolymatroidOfCode_mrd_le`, `qPolymatroidOfCode_mrd_lt`, `qPolymatroidOfCode_mrd_pred`,
  `qPolymatroidOfCode_mrd_pred_not_isDenominator_one`, `finrank_of_isMRD_pred`,
  `qPolymatroidOfCode_mrd_pred_rk_cases`, `mrdPredConvComb_isDenominator_and_isMuIndep`,
  `mrdPredConvComb_isDenominator_and_isMuIndep_of_finrank_lt`, `remark89_witness`.
- Binary `[3 × 2]` codes: `ex810MRDCode`, `ex810MRDCode_params`,
  `qPolymatroidOfCode_mrd_three_two_eq_convComb`,
  `qPolymatroidOfCode_mrd_three_two_notMem_extremePoints`, `ex810MRDCode_notMem_extremePoints`,
  `ex810VertexCode`, `ex810VertexCode_params`, `ex810VertexCode_rk_line`,
  `ex810VertexCode_rk_plane`, `ex810VertexCode_rk_top`,
  `ex810VertexCode_not_strict_convComb_isQRankFunction`, `ex810VertexCode_mem_extremePoints`,
  `ex810VertexCode_isRepresentable`.

## Source correspondence

In `main.tex` (`arXiv:2505.08018`,
L1268–1416): Defs. 8.1–8.2 (`\label{def:codepoly}`, L1275–1296): `qPolymatroidOfCode`,
`IsRepresentableQPolymatroid`; Def. 8.3 (`\label{def:vector_codes}`, L1300–1306):
`mem_vectorCodeSubspace_iff_span_cols`, `qMatroidOfVectorCode`,
`qPolymatroidOfCode_basisCoordMatrixTranspose`, `qMatroidOfVectorCode_span_range_eq_ofMatrix`;
Prop. 8.4 (L1310–1317): `qPolymatroidOfCode_rk_of_gt_sub_minRankDist`,
`qPolymatroidOfCode_rk_of_lt_dual_minRankDist`, `prop84_literal_dim_div_counterexample`;
Prop. 8.5 (L1323–1327): `qPolymatroidOfCode_mrd_le`; Thm. 8.6 & Cor. 8.7
(`\label{cor:rank_function_special_MRD}`, L1332–1353): `qPolymatroidOfCode_mrd_lt`,
`qPolymatroidOfCode_mrd_pred`, `qPolymatroidOfCode_mrd_pred_not_isDenominator_one`; Thm. 8.8
(`\label{thm: mu_indep_poly}`, L1355–1387) & Rem. 8.9 (L1391–1393):
`mrdPredConvComb_isDenominator_and_isMuIndep`,
`mrdPredConvComb_isDenominator_and_isMuIndep_of_finrank_lt`, `remark89_witness`; Ex. 8.10
(L1398–1415): `ex810MRDCode`, `qPolymatroidOfCode_mrd_three_two_eq_convComb`,
`qPolymatroidOfCode_mrd_three_two_notMem_extremePoints`, `ex810MRDCode_notMem_extremePoints`,
`ex810VertexCode`, `ex810VertexCode_rk_top`, `ex810VertexCode_not_strict_convComb_isQRankFunction`,
`ex810VertexCode_mem_extremePoints`, `ex810VertexCode_isRepresentable`.

## Formalization notes

In `main.tex` (`arXiv:2505.08018`, line 1314, Proposition 8.4), the
first case prints $\rho_{\mathcal{M}[C]}(U) = \frac{\dim(U)}{m}$ for $\dim(U) > n - d$, whereas the
rank value is $\frac{k}{m} = \frac{\dim(C)}{m}$ (`qPolymatroidOfCode_rk_of_gt_sub_minRankDist`). For
`C = F_2 ∙ I_2 ≤ F_2^{2 × 2}` (`k = 1`, `d = 2`) and `U = ⊤`, `dim(U) = 2 > 2 - 2` holds while
`rk ⊤ = 1 / 2 ≠ 2 / 2` (`prop84_literal_dim_div_counterexample`).
-/

public section
namespace Papers.arxiv_2505_08018
open Combinatorics Submodule
open scoped Matrix

private lemma sum_algebraMap_mul_eq_zero_of_basis {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} {W : Submodule F (Fin n → F)} {x : Fin n → K}
    (hx : ∀ r, ∑ i : Fin n, algebraMap F K ((Module.finBasis F W r).1 i) * x i = 0)
    {w : Fin n → F} (hw : w ∈ W) : ∑ i : Fin n, algebraMap F K (w i) * x i = 0 := by
  let b := Module.finBasis F W
  rw [show w = ∑ r, b.repr ⟨w, hw⟩ r • (b r).1 from by
    simpa only [coe_sum, coe_smul] using (congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)).symm]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun r _ ↦ by
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, hx r, mul_zero]
private lemma sub_finrank_submodular {R M α : Type*} [DivisionRing R] [AddCommGroup M] [Module R M]
    [Lattice α] [FiniteDimensional R M] (C : Submodule R M) (f : α → Submodule R M)
    (hle : ∀ x, f x ≤ C) (hsup : ∀ x y, f (x ⊔ y) = f x ⊓ f y)
    (hinf : ∀ x y, f x ⊔ f y ≤ f (x ⊓ y)) (u v : α) :
    Module.finrank R C - Module.finrank R (f (u ⊓ v)) + (Module.finrank R C -
      Module.finrank R (f (u ⊔ v))) ≤ Module.finrank R C - Module.finrank R (f u) +
        (Module.finrank R C - Module.finrank R (f v)) := by
  have hmod := finrank_sup_add_finrank_inf_eq (f u) (f v); rw [← hsup u v] at hmod
  have := finrank_mono (hinf u v); have := finrank_mono (hle u); have := finrank_mono (hle v)
  have := finrank_mono (hle (u ⊓ v)); have := finrank_mono (hle (u ⊔ v)); omega

/-! ### 1. Orthogonal Complements and Matrix Code $q$-Polymatroids (Definitions 8.1–8.2) -/
private noncomputable abbrev dotB (F : Type*) [Field F] (n : ℕ) :=
  QMatroid.stdDotBilinForm F (Fin n)
private lemma dotB_nd (F : Type*) [Field F] (n : ℕ) : (dotB F n).Nondegenerate :=
  QMatroid.stdDotBilinForm_nondegenerate F (Fin n)
section CodePolymatroid
variable {F : Type*} [Field F] {n m : ℕ}

/-- The Euclidean orthogonal complement `U^⊥` in `Fin n → F`. -/
def orthCompl (U : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  (QMatroid.stdDotBilinForm F (Fin n)).orthogonal U
theorem orthCompl_def (U : Submodule F (Fin n → F)) :
    orthCompl U = (QMatroid.stdDotBilinForm F (Fin n)).orthogonal U := by rfl
@[simp] theorem mem_orthCompl_iff {U : Submodule F (Fin n → F)} {v : Fin n → F} :
    v ∈ orthCompl U ↔ ∀ u ∈ U, ∑ i : Fin n, u i * v i = 0 := by
  simp [orthCompl_def, LinearMap.BilinForm.mem_orthogonal_iff]
/-- Dimension formula `dim(U^⊥) = n - dim(U)`. -/
theorem finrank_orthCompl (U : Submodule F (Fin n → F)) :
    Module.finrank F (orthCompl U) = n - Module.finrank F U := by
  rw [orthCompl_def, (dotB F n).finrank_orthogonal (dotB_nd F n) U, Module.finrank_fin_fun]
@[simp] theorem orthCompl_orthCompl (U : Submodule F (Fin n → F)) : orthCompl (orthCompl U) = U :=
  (dotB F n).orthogonal_orthogonal (dotB_nd F n) (QMatroid.stdDotBilinForm_isSymm F _).isRefl U
@[simp] theorem orthCompl_bot : orthCompl (⊥ : Submodule F (Fin n → F)) = ⊤ := by ext v; simp
@[simp] theorem orthCompl_top : orthCompl (⊤ : Submodule F (Fin n → F)) = ⊥ :=
  (dotB F n).orthogonal_top_eq_bot (dotB_nd F n)
@[simp] theorem orthCompl_sup (U V : Submodule F (Fin n → F)) :
    orthCompl (U ⊔ V) = orthCompl U ⊓ orthCompl V := (dotB F n).orthogonal_sup U V
@[simp] theorem orthCompl_inf (U V : Submodule F (Fin n → F)) :
    orthCompl (U ⊓ V) = orthCompl U ⊔ orthCompl V := by
  simpa only [orthCompl_orthCompl] using
    congrArg orthCompl (orthCompl_sup (orthCompl U) (orthCompl V)).symm
theorem orthCompl_anti : Antitone (orthCompl (F := F) (n := n)) :=
  fun _ _ h ↦ (dotB F n).orthogonal_le h
theorem orthCompl_le_orthCompl_iff {U V : Submodule F (Fin n → F)} :
    orthCompl V ≤ orthCompl U ↔ U ≤ V :=
  (dotB F n).orthogonal_le_orthogonal_iff (dotB_nd F n) (QMatroid.stdDotBilinForm_isSymm F _)

/-- The support subcode `C(U) = {M ∈ C | colsp(M) ≤ U^⊥}`. -/
def codeSupportSubspace (C : Submodule F (Matrix (Fin n) (Fin m) F))
    (U : Submodule F (Fin n → F)) : Submodule F (Matrix (Fin n) (Fin m) F) where
  carrier := {M ∈ C | ∀ j : Fin m, M.col j ∈ orthCompl U}
  zero_mem' := ⟨C.zero_mem, fun _ ↦ by simp [Matrix.col]⟩
  add_mem' h₁ h₂ := ⟨C.add_mem h₁.1 h₂.1, fun j ↦ (orthCompl U).add_mem (h₁.2 j) (h₂.2 j)⟩
  smul_mem' c _ hM := ⟨C.smul_mem c hM.1, fun j ↦ (orthCompl U).smul_mem c (hM.2 j)⟩
@[simp] theorem mem_codeSupportSubspace_iff {C : Submodule F (Matrix (Fin n) (Fin m) F)}
    {U : Submodule F (Fin n → F)} {M : Matrix (Fin n) (Fin m) F} :
    M ∈ codeSupportSubspace C U ↔ M ∈ C ∧ ∀ j : Fin m, M.col j ∈ orthCompl U := Iff.rfl
theorem mem_codeSupportSubspace_iff_span_cols {C : Submodule F (Matrix (Fin n) (Fin m) F)}
    {U : Submodule F (Fin n → F)} {M : Matrix (Fin n) (Fin m) F} :
    M ∈ codeSupportSubspace C U ↔ M ∈ C ∧ span F (Set.range M.col) ≤ orthCompl U := by
  rw [mem_codeSupportSubspace_iff, span_le, Set.range_subset_iff]; rfl
theorem codeSupportSubspace_le (C : Submodule F (Matrix (Fin n) (Fin m) F))
    (U : Submodule F (Fin n → F)) : codeSupportSubspace C U ≤ C := fun _ hM ↦ hM.1
theorem codeSupportSubspace_anti (C : Submodule F (Matrix (Fin n) (Fin m) F)) :
    Antitone (codeSupportSubspace C) := fun _ _ h _ hM ↦ ⟨hM.1, fun j ↦ orthCompl_anti h (hM.2 j)⟩
@[simp] theorem codeSupportSubspace_bot (C : Submodule F (Matrix (Fin n) (Fin m) F)) :
    codeSupportSubspace C ⊥ = C := by ext M; simp
@[simp] theorem codeSupportSubspace_top (C : Submodule F (Matrix (Fin n) (Fin m) F)) :
    codeSupportSubspace C ⊤ = ⊥ := by
  ext M; simp only [mem_codeSupportSubspace_iff, orthCompl_top, mem_bot]
  exact ⟨fun ⟨_, h⟩ ↦ Matrix.ext fun i j ↦ congrFun (h j) i,
    fun h ↦ by subst h; exact ⟨C.zero_mem, fun _ ↦ rfl⟩⟩
@[simp] theorem codeSupportSubspace_sup (C : Submodule F (Matrix (Fin n) (Fin m) F))
    (U V : Submodule F (Fin n → F)) :
    codeSupportSubspace C (U ⊔ V) = codeSupportSubspace C U ⊓ codeSupportSubspace C V := by
  ext M; simp only [mem_codeSupportSubspace_iff, orthCompl_sup, mem_inf, forall_and]; tauto
theorem sup_codeSupportSubspace_le_inf (C : Submodule F (Matrix (Fin n) (Fin m) F))
    (U V : Submodule F (Fin n → F)) :
    codeSupportSubspace C U ⊔ codeSupportSubspace C V ≤ codeSupportSubspace C (U ⊓ V) :=
  sup_le (codeSupportSubspace_anti C inf_le_left) (codeSupportSubspace_anti C inf_le_right)

private noncomputable def basisRowMatrix (U : Submodule F (Fin n → F)) :
    Matrix (Fin (Module.finrank F U)) (Fin n) F := Matrix.of fun i j ↦ (Module.finBasis F U i).1 j
private noncomputable def rowMulCodeMap (C : Submodule F (Matrix (Fin n) (Fin m) F))
    (U : Submodule F (Fin n → F)) : C →ₗ[F] Matrix (Fin (Module.finrank F U)) (Fin m) F where
  toFun M := basisRowMatrix U * M.1; map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _
private lemma finrank_ker_rowMulCodeMap (C : Submodule F (Matrix (Fin n) (Fin m) F))
    (U : Submodule F (Fin n → F)) : Module.finrank F (LinearMap.ker (rowMulCodeMap C U)) =
      Module.finrank F (codeSupportSubspace C U) := by
  rw [(equivMapOfInjective C.subtype C.injective_subtype
    (LinearMap.ker (rowMulCodeMap C U))).finrank_eq, show (LinearMap.ker (rowMulCodeMap C U)).map
    C.subtype = codeSupportSubspace C U from by
    ext M; simp only [mem_map, LinearMap.mem_ker, coe_subtype, Subtype.exists,
      mem_codeSupportSubspace_iff, mem_orthCompl_iff]
    exact ⟨fun ⟨_, ha, hker, hM⟩ ↦ hM ▸ ⟨ha, fun j _ hu ↦ sum_algebraMap_mul_eq_zero_of_basis
        (K := F) (W := U) (fun i ↦ congrFun (congrFun hker i) j) hu⟩, fun ⟨hMC, hcol⟩ ↦ ⟨M, hMC,
      Matrix.ext fun i j ↦ hcol j (Module.finBasis F U i).1 (Module.finBasis F U i).2, rfl⟩⟩]

/-- The $q$-polymatroid `M[C]` on `Fin n → F` associated to a linear matrix code
`C ≤ Matrix (Fin n) (Fin m) F` (`0 < m`) (Gorla--Jurrius--López--Ravagnani). -/
noncomputable def qPolymatroidOfCode (hm : 0 < m)
    (C : Submodule F (Matrix (Fin n) (Fin m) F)) : QPolymatroid F (Fin n → F) where
  rk U := ((Module.finrank F C - Module.finrank F (codeSupportSubspace C U) : ℕ) : ℝ) / (m : ℝ)
  rk_nonneg _ := by positivity
  rk_le_finrank U := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (rowMulCodeMap C U)
    have hle := finrank_le (LinearMap.range (rowMulCodeMap C U))
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at hle
    rw [finrank_ker_rowMulCodeMap] at hrn; rw [div_le_iff₀ (by exact_mod_cast hm)]
    exact_mod_cast (by omega : Module.finrank F C - _ ≤ Module.finrank F U * m)
  rk_mono _ _ hUV := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left
    (finrank_mono (codeSupportSubspace_anti C hUV)) _)) (Nat.cast_nonneg m)
  rk_submodular U V := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (mod_cast sub_finrank_submodular C (codeSupportSubspace C)
      (codeSupportSubspace_le C) (codeSupportSubspace_sup C) (sup_codeSupportSubspace_le_inf C)
      U V) (Nat.cast_nonneg m)
theorem qPolymatroidOfCode_def (hm : 0 < m) (C : Submodule F (Matrix (Fin n) (Fin m) F))
    (U : Submodule F (Fin n → F)) : (qPolymatroidOfCode hm C).rk U = ((Module.finrank F C -
      Module.finrank F (codeSupportSubspace C U) : ℕ) : ℝ) / (m : ℝ) := by rfl
@[simp] theorem qPolymatroidOfCode_rk_apply (hm : 0 < m)
    (C : Submodule F (Matrix (Fin n) (Fin m) F)) (U : Submodule F (Fin n → F)) :
    (qPolymatroidOfCode hm C).rk U = ((Module.finrank F C -
      Module.finrank F (codeSupportSubspace C U) : ℕ) : ℝ) / (m : ℝ) := by rfl
@[simp] theorem qPolymatroidOfCode_rank (hm : 0 < m) (C : Submodule F (Matrix (Fin n) (Fin m) F)) :
    (qPolymatroidOfCode hm C).rank = (Module.finrank F C : ℝ) / (m : ℝ) := by
  rw [QPolymatroid.rank_def, qPolymatroidOfCode_rk_apply, codeSupportSubspace_top, finrank_bot,
    Nat.sub_zero]
theorem qPolymatroidOfCode_isDenominator (hm : 0 < m) (C : Submodule F (Matrix (Fin n) (Fin m) F)) :
    (qPolymatroidOfCode hm C).IsDenominator (m : ℚ) := (QPolymatroid.isDenominator_def _ _).mpr
  ⟨by exact_mod_cast hm, fun U ↦ ⟨_, by
    rw [qPolymatroidOfCode_rk_apply, Rat.cast_natCast]
    exact mul_div_cancel₀ _ (by exact_mod_cast hm.ne')⟩⟩
theorem qPolymatroidOfCode_isRational (hm : 0 < m) (C : Submodule F (Matrix (Fin n) (Fin m) F)) :
    (qPolymatroidOfCode hm C).IsRational := (qPolymatroidOfCode_isDenominator hm C).isRational
end CodePolymatroid

section Representable
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A $q$-polymatroid `M` on `E` is representable if it is linearly equivalent to `M[C]` for some
rank-metric code `C ≤ Matrix (Fin (finrank F E)) (Fin m) F` (`0 < m`). -/
def IsRepresentableQPolymatroid (M : QPolymatroid F E) : Prop :=
  ∃ (m : ℕ) (hm : 0 < m) (C : Submodule F (Matrix (Fin (Module.finrank F E)) (Fin m) F)),
    Nonempty (M.Equiv (qPolymatroidOfCode hm C))
theorem isRepresentableQPolymatroid_def (M : QPolymatroid F E) :
    IsRepresentableQPolymatroid M ↔ ∃ (m : ℕ) (hm : 0 < m)
      (C : Submodule F (Matrix (Fin (Module.finrank F E)) (Fin m) F)),
      Nonempty (M.Equiv (qPolymatroidOfCode hm C)) := Iff.rfl
/-- Every representable $q$-polymatroid is rational. -/
theorem IsRepresentableQPolymatroid.isRational {M : QPolymatroid F E}
    (hM : IsRepresentableQPolymatroid M) : M.IsRational := by
  obtain ⟨m, hm, C, ⟨e⟩⟩ := hM
  exact QPolymatroid.IsDenominator.isRational (μ := (m : ℚ))
    ((QPolymatroid.isDenominator_def _ _).mpr ⟨by exact_mod_cast hm, fun X ↦ by
      simpa [← e.map_rk] using
        ((QPolymatroid.isDenominator_def _ _).mp (qPolymatroidOfCode_isDenominator hm C)).2 _⟩)
end Representable

/-- Every matrix-code $q$-polymatroid `M[C]` is representable. -/
theorem isRepresentableQPolymatroid_qPolymatroidOfCode {F : Type*} [Field F] {n m : ℕ} (hm : 0 < m)
    (C : Submodule F (Matrix (Fin n) (Fin m) F)) :
    IsRepresentableQPolymatroid (qPolymatroidOfCode hm C) := by
  let eFin := finCongr (Module.finrank_fin_fun (R := F) (n := n)).symm
  let eVec := LinearEquiv.funCongrLeft F F eFin.symm
  let eMat := Matrix.reindexLinearEquiv F F eFin (_root_.Equiv.refl (Fin m))
  refine ⟨m, hm, C.map eMat.toLinearMap, ⟨{ toLinearEquiv := eVec, map_rk' := fun U ↦ ?_ }⟩⟩
  have hsup : codeSupportSubspace (C.map eMat.toLinearMap) (U.map eVec.toLinearMap) =
      (codeSupportSubspace C U).map eMat.toLinearMap := by
    ext N; simp only [mem_codeSupportSubspace_iff, mem_map, LinearEquiv.coe_toLinearMap,
      mem_orthCompl_iff]
    exact ⟨fun ⟨⟨M, hC, hM⟩, hN⟩ ↦ ⟨M, ⟨hC, fun j u hu ↦ by
        simpa [eVec, eMat, eFin, ← (Equiv.sum_comp eFin.symm), ← hM] using
          hN j (eVec u) (mem_map_of_mem hu)⟩, hM⟩,
      fun ⟨M, ⟨hC, hM⟩, hN⟩ ↦ ⟨⟨M, hC, hN⟩, fun j _ hv ↦ by
        rcases mem_map.mp hv with ⟨u, hu, rfl⟩
        simpa [eVec, eMat, eFin, ← (Equiv.sum_comp eFin.symm), ← hN] using hM j u hu⟩⟩
  rw [qPolymatroidOfCode_rk_apply, qPolymatroidOfCode_rk_apply, hsup, LinearEquiv.finrank_map_eq,
    LinearEquiv.finrank_map_eq]

/-! ### 2. Vector Rank-Metric Codes and $q$-Matroids (Definition 8.3) -/
private lemma finrank_restrictScalars_eq_mul {F K V : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V] (S : Submodule K V) :
    Module.finrank F (S.restrictScalars F) = Module.finrank F K * Module.finrank K S := by
  let e : ↥(S.restrictScalars F) ≃ₗ[F] ↥S :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_mul_finrank F K S]
section VectorCodeMatroid
variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}

/-- The support subcode `C(W) = {x ∈ C | ∀ w ∈ W, ∑ i, w_i x_i = 0}` for a vector code
`C ≤ Fin n → K`. -/
def vectorCodeSubspace (C : Submodule K (Fin n → K)) (W : Submodule F (Fin n → F)) :
    Submodule K (Fin n → K) where
  carrier := {x ∈ C | ∀ w ∈ W, ∑ i : Fin n, algebraMap F K (w i) * x i = 0}
  zero_mem' := ⟨C.zero_mem, fun _ _ ↦ by simp⟩
  add_mem' hx hy := ⟨C.add_mem hx.1 hy.1, fun w hw ↦ by
    simp [mul_add, Finset.sum_add_distrib, hx.2 w hw, hy.2 w hw]⟩
  smul_mem' c _ hx := ⟨C.smul_mem c hx.1, fun w hw ↦ by
    simp [mul_left_comm, ← Finset.mul_sum, hx.2 w hw]⟩
@[simp] theorem mem_vectorCodeSubspace_iff {C : Submodule K (Fin n → K)}
    {W : Submodule F (Fin n → F)} {x : Fin n → K} : x ∈ vectorCodeSubspace C W ↔
      x ∈ C ∧ ∀ w ∈ W, ∑ i : Fin n, algebraMap F K (w i) * x i = 0 := Iff.rfl
theorem vectorCodeSubspace_le (C : Submodule K (Fin n → K)) (W : Submodule F (Fin n → F)) :
    vectorCodeSubspace C W ≤ C := fun _ hx ↦ hx.1
theorem vectorCodeSubspace_anti (C : Submodule K (Fin n → K)) :
    Antitone (vectorCodeSubspace (F := F) C) := fun _ _ h _ hx ↦ ⟨hx.1, fun w hw ↦ hx.2 w (h hw)⟩
@[simp] theorem vectorCodeSubspace_bot (C : Submodule K (Fin n → K)) :
    vectorCodeSubspace C (⊥ : Submodule F (Fin n → F)) = C := by ext x; simp
@[simp] theorem vectorCodeSubspace_top (C : Submodule K (Fin n → K)) :
    vectorCodeSubspace C (⊤ : Submodule F (Fin n → F)) = ⊥ := by
  ext x; simp only [mem_vectorCodeSubspace_iff, mem_top, forall_true_left, mem_bot]
  exact ⟨fun ⟨_, h⟩ ↦ funext fun j ↦ by simpa [Pi.single_apply] using h (Pi.single j 1),
    fun h ↦ by subst h; simp⟩
@[simp] theorem vectorCodeSubspace_sup (C : Submodule K (Fin n → K))
    (W₁ W₂ : Submodule F (Fin n → F)) :
    vectorCodeSubspace C (W₁ ⊔ W₂) = vectorCodeSubspace C W₁ ⊓ vectorCodeSubspace C W₂ := by
  ext x; simp only [mem_vectorCodeSubspace_iff, mem_inf]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨⟨hx, fun w hw ↦ h w (mem_sup_left hw)⟩,
      ⟨hx, fun w hw ↦ h w (mem_sup_right hw)⟩⟩,
    fun ⟨⟨hx, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hx, fun w hw ↦ by
      rcases mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      simp [add_mul, Finset.sum_add_distrib, h₁ w₁ hw₁, h₂ w₂ hw₂]⟩⟩
theorem sup_vectorCodeSubspace_le_inf (C : Submodule K (Fin n → K))
    (W₁ W₂ : Submodule F (Fin n → F)) :
    vectorCodeSubspace C W₁ ⊔ vectorCodeSubspace C W₂ ≤ vectorCodeSubspace C (W₁ ⊓ W₂) :=
  sup_le (vectorCodeSubspace_anti C inf_le_left) (vectorCodeSubspace_anti C inf_le_right)

/-- Characterization of `vectorCodeSubspace C W` via the column space of the transposed
`F`-coordinate matrix of a codeword in an `F`-basis `γ` of `K`. -/
theorem mem_vectorCodeSubspace_iff_span_cols {m : ℕ} (γ : Module.Basis (Fin m) F K)
    (C : Submodule K (Fin n → K)) (W : Submodule F (Fin n → F)) (x : Fin n → K) :
    x ∈ vectorCodeSubspace C W ↔
      x ∈ C ∧ span F (Set.range ((RankMetric.basisCoordMatrix γ x)ᵀ.col)) ≤ orthCompl W := by
  rw [mem_vectorCodeSubspace_iff, span_le, Set.range_subset_iff]
  refine and_congr_right fun _ ↦ ?_
  have hdot (w : Fin n → F) (j : Fin m) :
      (γ.repr (∑ i : Fin n, algebraMap F K (w i) * x i)) j =
        ∑ i : Fin n, w i * (RankMetric.basisCoordMatrix γ x)ᵀ.col j i := by
    rw [map_sum]; simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, Matrix.transpose_apply, RankMetric.basisCoordMatrix_apply]
  simp only [SetLike.mem_coe, mem_orthCompl_iff]
  refine ⟨fun h j w hw ↦ by rw [← hdot w j, h w hw, map_zero]; rfl, fun h w hw ↦ ?_⟩
  exact γ.repr.injective (Finsupp.ext fun j ↦ by
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, hdot w j]; exact h j w hw)

private noncomputable def vectorCodeEvalMap (C : Submodule K (Fin n → K))
    (W : Submodule F (Fin n → F)) : C →ₗ[K] (Fin (Module.finrank F W) → K) where
  toFun x r := ∑ i : Fin n, algebraMap F K ((Module.finBasis F W r).1 i) * x.1 i
  map_add' _ _ := by ext _; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext _; simp [mul_left_comm, ← Finset.mul_sum]

/-- The $q$-matroid `M[C]` on `Fin n → F` associated to a `K`-linear vector rank-metric code
`C ≤ Fin n → K` (Jurrius--Pellikaan). -/
noncomputable def qMatroidOfVectorCode (C : Submodule K (Fin n → K)) : QMatroid F (Fin n → F) where
  rk W := Module.finrank K C - Module.finrank K (vectorCodeSubspace C W)
  rk_le_finrank W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (vectorCodeEvalMap C W)
    have hle := finrank_le (LinearMap.range (vectorCodeEvalMap C W))
    rw [Module.finrank_fin_fun] at hle
    have hfk := (equivMapOfInjective C.subtype C.injective_subtype
      (LinearMap.ker (vectorCodeEvalMap C W))).finrank_eq
    rw [show (LinearMap.ker (vectorCodeEvalMap C W)).map C.subtype = vectorCodeSubspace C W from by
      ext x; simp only [mem_map, LinearMap.mem_ker, coe_subtype, Subtype.exists,
        mem_vectorCodeSubspace_iff]
      exact ⟨fun ⟨_, ha, hk, hx⟩ ↦ hx ▸ ⟨ha, fun _ hw ↦ sum_algebraMap_mul_eq_zero_of_basis
          (W := W) (congrFun hk) hw⟩, fun ⟨hxC, h⟩ ↦ ⟨x, hxC, funext fun r ↦
          h _ (Module.finBasis F W r).2, rfl⟩⟩] at hfk
    omega
  rk_mono _ _ hW :=
    Nat.sub_le_sub_left (finrank_mono (vectorCodeSubspace_anti C hW)) (Module.finrank K C)
  rk_submodular U V := by
    rw [add_comm]; exact sub_finrank_submodular C (vectorCodeSubspace C) (vectorCodeSubspace_le C)
      (vectorCodeSubspace_sup C) (sup_vectorCodeSubspace_le_inf C) U V
theorem qMatroidOfVectorCode_def (C : Submodule K (Fin n → K)) (W : Submodule F (Fin n → F)) :
    (qMatroidOfVectorCode (F := F) C).rk W =
      Module.finrank K C - Module.finrank K (vectorCodeSubspace C W) := by rfl
@[simp] theorem qMatroidOfVectorCode_rk_apply (C : Submodule K (Fin n → K))
    (W : Submodule F (Fin n → F)) : (qMatroidOfVectorCode (F := F) C).rk W =
      Module.finrank K C - Module.finrank K (vectorCodeSubspace C W) := by rfl
@[simp] theorem qMatroidOfVectorCode_rank (C : Submodule K (Fin n → K)) :
    (qMatroidOfVectorCode (F := F) C).rank = Module.finrank K C := by
  rw [QMatroid.rank_def, qMatroidOfVectorCode_rk_apply, vectorCodeSubspace_top, finrank_bot,
    Nat.sub_zero]

/-- Expanding `C ≤ Fin n → K` in an `F`-basis `γ` of `K` yields a matrix code whose
$q$-polymatroid equals `(qMatroidOfVectorCode C).toQPolymatroid`. -/
theorem qPolymatroidOfCode_basisCoordMatrixTranspose {m : ℕ} (hm : 0 < m)
    (γ : Module.Basis (Fin m) F K) (C : Submodule K (Fin n → K)) :
    let e : (Fin n → K) ≃ₗ[F] Matrix (Fin n) (Fin m) F :=
      (RankMetric.basisCoordMatrixLinearEquiv γ).trans
        (Matrix.transposeLinearEquiv (Fin m) (Fin n) F F)
    qPolymatroidOfCode hm ((C.restrictScalars F).map e.toLinearMap) =
      (qMatroidOfVectorCode C).toQPolymatroid := by
  intro e; have _ : FiniteDimensional F K := Module.Finite.of_basis γ
  have hFK : Module.finrank F K = m := by rw [Module.finrank_eq_card_basis γ, Fintype.card_fin]
  refine QPolymatroid.ext_rk fun W ↦ ?_
  have hdot (x : Fin n → K) (w : Fin n → F) (j : Fin m) : (γ.repr (∑ i : Fin n,
      algebraMap F K (w i) * x i)) j = ∑ i : Fin n, w i * (e x).col j i := by
    rw [map_sum]; simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; rfl
  have hsub_eq : codeSupportSubspace ((C.restrictScalars F).map e.toLinearMap) W =
      ((vectorCodeSubspace C W).restrictScalars F).map e.toLinearMap := by
    ext M; simp only [mem_codeSupportSubspace_iff, mem_map, LinearEquiv.coe_toLinearMap,
      restrictScalars_mem, mem_orthCompl_iff]
    exact ⟨fun ⟨⟨x, hxC, hM⟩, hcol⟩ ↦ ⟨x, ⟨hxC, fun w hw ↦ γ.repr.injective <| Finsupp.ext fun j ↦
        by rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, hdot, hM]; exact hcol j w hw⟩, hM⟩,
      fun ⟨x, ⟨hxC, hxW⟩, hM⟩ ↦ ⟨⟨x, hxC, hM⟩, fun j w hw ↦ by
        rw [← hM, ← hdot, hxW w hw, map_zero]; rfl⟩⟩
  rw [qPolymatroidOfCode_rk_apply, hsub_eq, LinearEquiv.finrank_map_eq,
    LinearEquiv.finrank_map_eq, finrank_restrictScalars_eq_mul, finrank_restrictScalars_eq_mul,
    hFK, ← Nat.mul_sub_left_distrib, QMatroid.toQPolymatroid_rk, qMatroidOfVectorCode_rk_apply,
    Nat.cast_mul, mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne')]

/-- For a generator matrix `G : Matrix (Fin k) (Fin n) K`, the vector-code $q$-matroid of the
row space `span K (Set.range G)` equals `QMatroid.ofMatrix F G`. -/
theorem qMatroidOfVectorCode_span_range_eq_ofMatrix {k : ℕ} (G : Matrix (Fin k) (Fin n) K) :
    qMatroidOfVectorCode (F := F) (span K (Set.range G)) = QMatroid.ofMatrix F G := by
  refine QMatroid.ext_rk fun W ↦ ?_
  let C : Submodule K (Fin n → K) := span K (Set.range G)
  let b := Module.finBasis F W
  let φ := QMatroid.matrixToLinearMap F G
  let A : Matrix (Fin k) (Fin (Module.finrank F W)) K := Matrix.of fun r j ↦ φ (b j).1 r
  have hcol : span K (φ '' (W : Set (Fin n → F))) = span K (Set.range A.col) := by
    refine le_antisymm (span_le.mpr ?_) (span_le.mpr (Set.range_subset_iff.mpr fun j ↦
      subset_span ⟨(b j).1, (b j).2, rfl⟩))
    rintro _ ⟨w, hw, rfl⟩
    rw [show w = ∑ j, b.repr ⟨w, hw⟩ j • (b j).1 from by
      simpa only [coe_sum, coe_smul] using (congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)).symm,
      map_sum]
    refine sum_mem fun j _ ↦ ?_
    rw [map_smul, ← algebraMap_smul K]
    exact smul_mem _ _ (subset_span ⟨j, rfl⟩)
  have hrow : LinearMap.range (vectorCodeEvalMap C W) = span K (Set.range Aᵀ.col) := by
    have hgen (r : Fin k) : vectorCodeEvalMap C W ⟨G r, subset_span ⟨r, rfl⟩⟩ = Aᵀ.col r := by
      ext j
      simp only [vectorCodeEvalMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply,
        Matrix.transpose_apply, A, Matrix.of_apply, φ, QMatroid.matrixToLinearMap_apply,
        Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    refine le_antisymm ?_ (span_le.mpr (Set.range_subset_iff.mpr fun r ↦
      ⟨⟨G r, subset_span ⟨r, rfl⟩⟩, hgen r⟩))
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    refine Submodule.span_induction (p := fun x hx ↦ vectorCodeEvalMap C W ⟨x, hx⟩ ∈
      span K (Set.range Aᵀ.col)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨r, rfl⟩; rw [hgen r]; exact subset_span ⟨r, rfl⟩
    · change vectorCodeEvalMap C W 0 ∈ _; rw [map_zero]; exact zero_mem _
    · intro x y hx hy hxm hym
      change vectorCodeEvalMap C W (⟨x, hx⟩ + ⟨y, hy⟩) ∈ _
      rw [map_add]; exact add_mem hxm hym
    · intro c x hx hxm
      change vectorCodeEvalMap C W (c • ⟨x, hx⟩) ∈ _
      rw [map_smul]; exact smul_mem _ c hxm
  have hker : Module.finrank K (LinearMap.ker (vectorCodeEvalMap C W)) =
      Module.finrank K (vectorCodeSubspace C W) := by
    rw [(equivMapOfInjective C.subtype C.injective_subtype
      (LinearMap.ker (vectorCodeEvalMap C W))).finrank_eq,
      show (LinearMap.ker (vectorCodeEvalMap C W)).map C.subtype = vectorCodeSubspace C W from by
        ext x; simp only [mem_map, LinearMap.mem_ker, coe_subtype, Subtype.exists,
          mem_vectorCodeSubspace_iff]
        exact ⟨fun ⟨_, ha, hk, hx⟩ ↦ hx ▸ ⟨ha, fun _ hw ↦ sum_algebraMap_mul_eq_zero_of_basis
            (W := W) (congrFun hk) hw⟩, fun ⟨hxC, h⟩ ↦ ⟨x, hxC, funext fun r ↦
            h _ (b r).2, rfl⟩⟩]
  have hrn := LinearMap.finrank_range_add_finrank_ker (vectorCodeEvalMap C W)
  rw [hrow, hker, ← Matrix.rank_eq_finrank_span_cols Aᵀ, Matrix.rank_transpose A] at hrn
  rw [qMatroidOfVectorCode_rk_apply, QMatroid.ofMatrix_rk_apply, hcol,
    ← Matrix.rank_eq_finrank_span_cols A]
  dsimp only [C] at hrn
  omega
end VectorCodeMatroid


/-! ### 3. Minimum Distance and Dual Distance Rank Bounds (Proposition 8.4) -/
section DistanceBounds
variable {F : Type*} [Field F] {n m : ℕ}

private lemma traceInner_mul_left {r : ℕ} (Y : Matrix (Fin r) (Fin n) F)
    (M : Matrix (Fin n) (Fin m) F) (Z : Matrix (Fin r) (Fin m) F) :
    RankMetric.traceInner (Y * M) Z = RankMetric.traceInner M (Yᵀ * Z) := by
  calc RankMetric.traceInner (Y * M) Z
      = ∑ i, ∑ j, ∑ k, Y i k * M k j * Z i j := by
          simp only [RankMetric.traceInner_eq_sum, Matrix.mul_apply, Finset.sum_mul]
    _ = ∑ j, ∑ k, ∑ i, M k j * (Y i k * Z i j) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans ?_
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = RankMetric.traceInner M (Yᵀ * Z) := by
          rw [Finset.sum_comm]; simp only [RankMetric.traceInner_eq_sum, Matrix.mul_apply,
            Matrix.transpose_apply, Finset.mul_sum]
private lemma mem_delsarteDual_range_rowMulCodeMap_iff
    (C : Submodule F (Matrix (Fin n) (Fin m) F)) (U : Submodule F (Fin n → F))
    (Z : Matrix (Fin (Module.finrank F U)) (Fin m) F) :
    Z ∈ RankMetric.delsarteDual (LinearMap.range (rowMulCodeMap C U)) ↔
      (basisRowMatrix U)ᵀ * Z ∈ RankMetric.delsarteDual C := by
  rw [RankMetric.mem_delsarteDual_iff, RankMetric.mem_delsarteDual_iff]
  simp only [LinearMap.mem_range, Subtype.exists, forall_exists_index]
  exact ⟨fun h M hMC ↦ by simpa [rowMulCodeMap, traceInner_mul_left] using h _ M hMC rfl,
    fun h _ M hMC hM ↦ hM ▸ by simpa [rowMulCodeMap, traceInner_mul_left] using h M hMC⟩
private lemma eq_zero_of_basisRowMatrix_transpose_mul_eq_zero (U : Submodule F (Fin n → F))
    {Z : Matrix (Fin (Module.finrank F U)) (Fin m) F} (hZ : (basisRowMatrix U)ᵀ * Z = 0) : Z = 0 :=
  Matrix.ext fun i j ↦ Fintype.linearIndependent_iff.mp (Module.finBasis F U).linearIndependent
    (fun r ↦ Z r j) (Subtype.ext <| funext fun k ↦ by
      simpa [basisRowMatrix, Matrix.mul_apply, mul_comm] using congrFun (congrFun hZ k) j) i
private lemma rk_eq_finrank_of_forall_delsarteDual_rank_le (hm : 0 < m)
    (C : Submodule F (Matrix (Fin n) (Fin m) F)) (U : Submodule F (Fin n → F))
    (hdual : ∀ Y ∈ RankMetric.delsarteDual C, Y.rank ≤ Module.finrank F U → Y = 0) :
    (qPolymatroidOfCode hm C).rk U = (Module.finrank F U : ℝ) := by
  have hbot : RankMetric.delsarteDual (LinearMap.range (rowMulCodeMap C U)) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun Z hZ ↦ eq_zero_of_basisRowMatrix_transpose_mul_eq_zero U
      (hdual _ ((mem_delsarteDual_range_rowMulCodeMap_iff C U Z).mp hZ) <|
        (Matrix.rank_mul_le_left _ _).trans <| (Matrix.rank_transpose _).le.trans <|
          (basisRowMatrix U).rank_le_card_height.trans_eq (Fintype.card_fin _))
  have hfd := RankMetric.finrank_add_finrank_delsarteDual (LinearMap.range (rowMulCodeMap C U))
  rw [hbot, finrank_bot, add_zero, Fintype.card_fin, Fintype.card_fin] at hfd
  have hrn := LinearMap.finrank_range_add_finrank_ker (rowMulCodeMap C U)
  rw [hfd, finrank_ker_rowMulCodeMap] at hrn
  rw [qPolymatroidOfCode_rk_apply, show Module.finrank F C -
    Module.finrank F (codeSupportSubspace C U) = Module.finrank F U * m by omega,
    Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast hm.ne')]
private lemma codeSupportSubspace_eq_bot_of_gt_sub_minRankDist
    {C : Submodule F (Matrix (Fin n) (Fin m) F)} {U : Submodule F (Fin n → F)}
    (hU : n - RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F)) < Module.finrank F U) :
    codeSupportSubspace C U = ⊥ := (Submodule.eq_bot_iff _).mpr fun M hM ↦ by_contra fun hMne ↦ by
  have := RankMetric.minRankDist_le_rank_of_mem (mem_codeSupportSubspace_iff.mp hM).1 hMne
  have : M.rank ≤ n - Module.finrank F U := (Matrix.rank_eq_finrank_span_cols M ▸
    finrank_orthCompl U ▸ finrank_mono (mem_codeSupportSubspace_iff_span_cols.mp hM).2)
  have : Module.finrank F U ≤ n := by simpa [Module.finrank_fin_fun] using finrank_le U
  omega

/-- Upper distance threshold for `M[C]`: if `n - d(C) < dim(U)`, then `M[C].rk U = dim(C) / m`
(Gorla--Jurrius--López--Ravagnani). -/
theorem qPolymatroidOfCode_rk_of_gt_sub_minRankDist (hm : 0 < m)
    {C : Submodule F (Matrix (Fin n) (Fin m) F)} {U : Submodule F (Fin n → F)}
    (hU : n - RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F)) < Module.finrank F U) :
    (qPolymatroidOfCode hm C).rk U = (Module.finrank F C : ℝ) / (m : ℝ) := by
  rw [qPolymatroidOfCode_rk_apply, codeSupportSubspace_eq_bot_of_gt_sub_minRankDist hU,
    finrank_bot, Nat.sub_zero]

/-- Lower distance threshold for `M[C]`: if `dim(U) < d(C^⊥)`, then `M[C].rk U = dim(U)`
(Gorla--Jurrius--López--Ravagnani). -/
theorem qPolymatroidOfCode_rk_of_lt_dual_minRankDist (hm : 0 < m)
    {C : Submodule F (Matrix (Fin n) (Fin m) F)} {U : Submodule F (Fin n → F)}
    (hU : Module.finrank F U <
      RankMetric.minRankDist (RankMetric.delsarteDual C : Set (Matrix (Fin n) (Fin m) F))) :
    (qPolymatroidOfCode hm C).rk U = (Module.finrank F U : ℝ) :=
  rk_eq_finrank_of_forall_delsarteDual_rank_le hm C U fun _ hY hrk ↦ by
    by_contra hYne; have := RankMetric.minRankDist_le_rank_of_mem hY hYne; omega

/-- Full-space code `⊤ ≤ Matrix (Fin n) (Fin m) F` induces the free $q$-matroid on `Fin n → F`. -/
theorem qPolymatroidOfCode_top_eq_free (hm : 0 < m) :
    qPolymatroidOfCode hm (⊤ : Submodule F (Matrix (Fin n) (Fin m) F)) =
      (QMatroid.free F (Fin n → F)).toQPolymatroid :=
  QPolymatroid.ext_rk fun U ↦ by
    rw [QMatroid.toQPolymatroid_rk, QMatroid.free_rk_apply]
    exact rk_eq_finrank_of_forall_delsarteDual_rank_le hm (⊤ : Submodule F _) U fun _ hY _ ↦ by
      simpa [RankMetric.delsarteDual_top] using hY

/-- Witness refuting literal `\dim(U) / m` in the upper distance threshold: for
`C = F_2 ∙ I_2 ≤ F_2^{2 × 2}` (`k = 1`, `d = 2`) and `U = ⊤` (`dim(U) = 2 > 2 - 2`),
`M[C].rk ⊤ = 1 / 2 ≠ 2 / 2`. -/
theorem prop84_literal_dim_div_counterexample :
    let C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
      (ZMod 2) ∙ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
    let U : Submodule (ZMod 2) (Fin 2 → ZMod 2) := ⊤
    C ≠ ⊥ ∧ Module.finrank (ZMod 2) C = 1 ∧
      RankMetric.minRankDist (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) = 2 ∧
      2 - RankMetric.minRankDist (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) <
        Module.finrank (ZMod 2) U ∧
      (qPolymatroidOfCode (by norm_num : 0 < 2) C).rk U = 1 / 2 ∧
      (qPolymatroidOfCode (by norm_num : 0 < 2) C).rk U ≠
        (Module.finrank (ZMod 2) U : ℝ) / 2 := by
  intro C U; have hCdim : Module.finrank (ZMod 2) C = 1 := finrank_span_singleton (by decide)
  have hCne : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hCdim; omega
  have hd : RankMetric.minRankDist (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) = 2 :=
    le_antisymm ((RankMetric.minRankDist_le_rank_of_mem (mem_span_singleton_self _)
        (by decide)).trans (by simp))
      ((RankMetric.le_minRankDist_iff_forall_ne_zero hCne).mpr fun M hM hMne ↦ by
        rcases mem_span_singleton.mp hM with ⟨c, rfl⟩
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl <;> simp_all)
  have hUdim : Module.finrank (ZMod 2) U = 2 := by simp [U]
  have hrk : (qPolymatroidOfCode (by norm_num : 0 < 2) C).rk U = 1 / 2 := by
    rw [qPolymatroidOfCode_rk_of_gt_sub_minRankDist (by norm_num) (by omega), hCdim]; norm_num
  exact ⟨hCne, hCdim, hd, by omega, hrk, by rw [hrk, hUdim]; norm_num⟩
end DistanceBounds

/-! ### 4. Delsarte MRD Duality and MRD Rank Characterizations (Prop. 8.5, Thm. 8.6, Cor. 8.7) -/
private abbrev trEquiv (F : Type*) [Field F] (n m : ℕ) :=
  Matrix.transposeLinearEquiv (Fin n) (Fin m) F F
section MRDCodes
variable {F : Type*} [Field F] {n m : ℕ}

private lemma minRankDist_le_min {C : Submodule F (Matrix (Fin n) (Fin m) F)} (hC : C ≠ ⊥) :
    RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F)) ≤ min n m := by
  simpa [Fintype.card_fin] using RankMetric.minRankDist_le_min_card hC
private lemma eq_top_of_isMRD_minRankDist_eq_one {C : Submodule F (Matrix (Fin n) (Fin m) F)}
    (hMRD : RankMetric.IsMRD C)
    (hd : RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F)) = 1) : C = ⊤ := by
  obtain ⟨M, -, hM⟩ := exists_mem_ne_zero_of_ne_bot hMRD.ne_bot
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hM (by subst h; exact Subsingleton.elim _ _)
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ hM (by subst h; exact Subsingleton.elim _ _)
  refine eq_top_of_finrank_eq ?_; have hdim := hMRD.finrank_eq
  rw [hd, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel (le_min hn hm)] at hdim
  simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, hdim]
  rcases le_total n m with h | h <;> simp [h, mul_comm]
private lemma minRankDist_delsarteDual_of_isMRD_le (hnm : n ≤ m)
    {C : Submodule F (Matrix (Fin n) (Fin m) F)} (hMRD : RankMetric.IsMRD C)
    (hd : 2 ≤ RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F))) :
    RankMetric.minRankDist (RankMetric.delsarteDual C : Set (Matrix (Fin n) (Fin m) F)) =
      n - RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F)) + 2 := by
  set d := RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F))
  have hdn : d ≤ n := (minRankDist_le_min hMRD.ne_bot).trans (min_le_left _ _)
  have hCdim : Module.finrank F C = m * (n - d + 1) := by
    simpa [Fintype.card_fin, max_eq_right hnm, min_eq_left hnm] using hMRD.finrank_eq
  have hdual_dim : Module.finrank F (RankMetric.delsarteDual C) = m * (d - 1) := by
    rw [RankMetric.finrank_delsarteDual, Fintype.card_fin, Fintype.card_fin, hCdim, mul_comm n m,
      ← Nat.mul_sub_left_distrib]; congr 1; omega
  have hdual_ne : RankMetric.delsarteDual C ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdual_dim; nlinarith [show 0 < m by omega, show 0 < d - 1 by omega]
  have hge : n - d + 2 ≤
      RankMetric.minRankDist (RankMetric.delsarteDual C : Set (Matrix (Fin n) (Fin m) F)) := by
    rw [RankMetric.le_minRankDist_iff_forall_ne_zero hdual_ne]; intro Y₀ hY₀ hY₀ne; by_contra hlt
    let U₀ := span F (Set.range Y₀.col)
    have hU₀dim : Module.finrank F U₀ ≤ n - d + 1 := Matrix.rank_eq_finrank_span_cols Y₀ ▸ by omega
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl U₀
    have := U₀.finrank_add_eq_of_isCompl hW; rw [Module.finrank_fin_fun] at this
    obtain ⟨W', hW'W, hW'dim⟩ := exists_le_and_finrank_eq W
      (by omega : n - d + 1 - Module.finrank F U₀ ≤ Module.finrank F W)
    let U := U₀ ⊔ W'; have hUdim : Module.finrank F U = n - d + 1 := by
      have h := finrank_sup_add_finrank_inf_eq U₀ W'
      rw [disjoint_iff.mp (hW.disjoint.mono_right hW'W), finrank_bot, add_zero] at h
      dsimp [U]; omega
    have hrange_top : LinearMap.range (rowMulCodeMap C U) = ⊤ := eq_top_of_finrank_eq <| by
      have hrn := LinearMap.finrank_range_add_finrank_ker (rowMulCodeMap C U)
      rw [finrank_ker_rowMulCodeMap, codeSupportSubspace_eq_bot_of_gt_sub_minRankDist (by omega),
        finrank_bot, add_zero, hCdim, mul_comm m] at hrn
      simpa [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, hUdim] using hrn
    let b := Module.finBasis F U
    have hcolU : ∀ j, Y₀.col j ∈ U := fun j ↦ mem_sup_left (subset_span ⟨j, rfl⟩)
    let Z := Matrix.of fun i j ↦ b.repr ⟨Y₀.col j, hcolU j⟩ i
    have hYZ : (basisRowMatrix U)ᵀ * Z = Y₀ := Matrix.ext fun k j ↦ by
      have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨Y₀.col j, hcolU j⟩)) k
      simp only [coe_sum, coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      simpa [basisRowMatrix, Z, Matrix.mul_apply, mul_comm] using h
    have hZmem := (mem_delsarteDual_range_rowMulCodeMap_iff C U Z).mpr (hYZ ▸ hY₀)
    rw [hrange_top, RankMetric.delsarteDual_top, mem_bot] at hZmem
    exact hY₀ne (hYZ ▸ hZmem ▸ Matrix.mul_zero _)
  have hsing := RankMetric.finrank_le_singleton_bound hdual_ne
  rw [Fintype.card_fin, Fintype.card_fin, max_eq_right hnm, min_eq_left hnm, hdual_dim] at hsing
  have := Nat.le_of_mul_le_mul_left hsing (by omega : 0 < m)
  have := (minRankDist_le_min hdual_ne).trans (min_le_left _ _); omega
private lemma minRankDist_map_transpose (C : Submodule F (Matrix (Fin n) (Fin m) F)) :
    RankMetric.minRankDist ((C.map (trEquiv F n m).toLinearMap :
        Submodule F (Matrix (Fin m) (Fin n) F)) : Set (Matrix (Fin m) (Fin n) F)) =
      RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F)) := by
  rw [RankMetric.minRankDist_submodule_eq_sInf_rank, RankMetric.minRankDist_submodule_eq_sInf_rank]
  congr 1; ext d; simp only [Set.mem_ofPred_eq, mem_map, LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨_, ⟨M, hMC, rfl⟩, hne, hd⟩ ↦ ⟨M, hMC, fun h ↦ hne (by simp [h]),
      hd ▸ (Matrix.rank_transpose M).symm⟩, fun ⟨M, hMC, hne, hd⟩ ↦ ⟨Mᵀ, ⟨M, hMC, rfl⟩,
      fun h ↦ hne ((trEquiv F n m).injective (h.trans (map_zero _).symm)),
      hd ▸ Matrix.rank_transpose M⟩⟩
private lemma delsarteDual_map_transpose (C : Submodule F (Matrix (Fin n) (Fin m) F)) :
    (RankMetric.delsarteDual C).map (trEquiv F n m).toLinearMap =
      RankMetric.delsarteDual (C.map (trEquiv F n m).toLinearMap) := by
  have htr (X : Matrix (Fin n) (Fin m) F) (Y : Matrix (Fin m) (Fin n) F) :
      RankMetric.traceInner Xᵀ Y = RankMetric.traceInner X Yᵀ := by
    simp only [RankMetric.traceInner_eq_sum, Matrix.transpose_apply]; rw [Finset.sum_comm]
  ext Y; simp only [mem_map, LinearEquiv.coe_toLinearMap, RankMetric.mem_delsarteDual_iff]
  exact ⟨fun ⟨X, hX, hXY⟩ _ ⟨M, hMC, hMN⟩ ↦ hXY ▸ hMN ▸ (htr M _).trans
      (by simpa [trEquiv, Matrix.transposeLinearEquiv] using hX M hMC),
    fun hY ↦ ⟨Yᵀ, fun M hMC ↦ (htr M Y).symm.trans (hY Mᵀ ⟨M, hMC, rfl⟩),
      Matrix.transpose_transpose Y⟩⟩

/-- Delsarte's MRD dual-distance theorem: if `C ≤ Matrix (Fin n) (Fin m) F` is MRD with minimum
distance `d ≥ 2`, then `C^⊥` has minimum rank distance `min n m - d + 2`. -/
theorem minRankDist_delsarteDual_of_isMRD {C : Submodule F (Matrix (Fin n) (Fin m) F)}
    (hMRD : RankMetric.IsMRD C)
    (hd : 2 ≤ RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F))) :
    RankMetric.minRankDist (RankMetric.delsarteDual C : Set (Matrix (Fin n) (Fin m) F)) =
      min n m - RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F)) + 2 := by
  rcases le_total n m with hnm | hmn
  · rw [min_eq_left hnm]; exact minRankDist_delsarteDual_of_isMRD_le hnm hMRD hd
  · rw [min_eq_right hmn]
    have h := minRankDist_delsarteDual_of_isMRD_le hmn ⟨fun hbot ↦ hMRD.ne_bot <|
        (Submodule.eq_bot_iff _).mpr fun M hM ↦ ((trEquiv F n m).map_eq_zero_iff).mp <|
          (Submodule.eq_bot_iff _).mp hbot _ (mem_map_of_mem hM), by
        rw [LinearEquiv.finrank_map_eq, minRankDist_map_transpose, Fintype.card_fin,
          Fintype.card_fin, max_comm, min_comm]; simpa [Fintype.card_fin] using hMRD.finrank_eq⟩
      (by rwa [minRankDist_map_transpose])
    rwa [← delsarteDual_map_transpose, minRankDist_map_transpose, minRankDist_map_transpose] at h

private lemma qPolymatroidOfCode_mrd_rk_le_min (hm : 0 < m)
    {C : Submodule F (Matrix (Fin n) (Fin m) F)} (hMRD : RankMetric.IsMRD C)
    {V : Submodule F (Fin n → F)} (hV : Module.finrank F V ≤
      min n m - RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F)) + 1) :
    (qPolymatroidOfCode hm C).rk V = (Module.finrank F V : ℝ) := by
  rcases eq_or_lt_of_le (RankMetric.minRankDist_pos_of_ne_bot hMRD.ne_bot) with hd | hd
  · rw [eq_top_of_isMRD_minRankDist_eq_one hMRD hd.symm, qPolymatroidOfCode_top_eq_free,
      QMatroid.toQPolymatroid_rk, QMatroid.free_rk_apply]
  · have := minRankDist_delsarteDual_of_isMRD hMRD hd
    exact qPolymatroidOfCode_rk_of_lt_dual_minRankDist hm (by omega)

/-- For `0 < m` and `n ≤ m`, every MRD code `C ≤ Matrix (Fin n) (Fin m) F` induces the uniform
$q$-matroid `U_{n - d + 1, n}` (Gorla--Jurrius--López--Ravagnani). -/
theorem qPolymatroidOfCode_mrd_le (hm : 0 < m) (hnm : n ≤ m)
    {C : Submodule F (Matrix (Fin n) (Fin m) F)} (hMRD : RankMetric.IsMRD C) :
    qPolymatroidOfCode hm C =
      (QMatroid.uniform F (Fin n → F)
        (n - RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F)) + 1)).toQPolymatroid := by
  set d := RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F))
  have hdn : d ≤ n := (minRankDist_le_min hMRD.ne_bot).trans (min_le_left _ _)
  refine QPolymatroid.ext_rk fun U ↦ ?_; rw [QMatroid.toQPolymatroid_rk, QMatroid.uniform_rk_apply]
  have hUn : Module.finrank F U ≤ n := by simpa [Module.finrank_fin_fun] using finrank_le U
  by_cases hU : n - d < Module.finrank F U
  · have hCdim : Module.finrank F C = m * (n - d + 1) := by
      simpa [Fintype.card_fin, max_eq_right hnm, min_eq_left hnm] using hMRD.finrank_eq
    rw [qPolymatroidOfCode_rk_of_gt_sub_minRankDist hm hU, hCdim, Nat.cast_mul,
      mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne'), min_eq_left (by omega)]
  · rw [min_eq_right (by omega : Module.finrank F U ≤ n - d + 1)]
    exact qPolymatroidOfCode_mrd_rk_le_min hm hMRD (by rw [min_eq_left hnm]; omega)

private lemma finrank_codeSupportSubspace_le_mul_sub
    {C : Submodule F (Matrix (Fin n) (Fin m) F)} (U : Submodule F (Fin n → F))
    {d : ℕ} (hd : 1 ≤ d) (hrank : ∀ M ∈ C, M ≠ 0 → d ≤ M.rank) :
    Module.finrank F (codeSupportSubspace C U) ≤ (n - Module.finrank F U) * (m - d + 1) := by
  let b := Module.finBasis F (orthCompl U); let r := Module.finrank F (orthCompl U)
  let ψ : (Fin r → F) →ₗ[F] (Fin n → F) := (orthCompl U).subtype.comp b.equivFun.symm.toLinearMap
  have hψ : Function.Injective ψ := (orthCompl U).injective_subtype.comp b.equivFun.symm.injective
  let φ : codeSupportSubspace C U →ₗ[F] Matrix (Fin r) (Fin m) F :=
    { toFun := fun M ↦ Matrix.of fun i j ↦
        b.repr ⟨M.1.col j, (mem_codeSupportSubspace_iff.mp M.2).2 j⟩ i
      map_add' := fun M₁ M₂ ↦ Matrix.ext fun i j ↦ by
        change (b.repr (⟨M₁.1.col j, (mem_codeSupportSubspace_iff.mp M₁.2).2 j⟩ +
          ⟨M₂.1.col j, (mem_codeSupportSubspace_iff.mp M₂.2).2 j⟩)) i = _
        rw [map_add, Finsupp.coe_add, Pi.add_apply]; rfl
      map_smul' := fun c M ↦ Matrix.ext fun i j ↦ by
        change (b.repr (c • ⟨M.1.col j, (mem_codeSupportSubspace_iff.mp M.2).2 j⟩)) i = _
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; rfl }
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun M hM ↦ Subtype.ext <|
    Matrix.ext fun k j ↦ congrFun (congrArg Subtype.val (b.repr.injective (Finsupp.ext fun i ↦
      (congrFun (congrFun hM i) j).trans (by simp)) :
        (⟨M.1.col j, (mem_codeSupportSubspace_iff.mp M.2).2 j⟩ : orthCompl U) = 0)) k
  have hsing : Module.finrank F (LinearMap.range φ) ≤
      Fintype.card (Fin r) * (Fintype.card (Fin m) - d + 1) := by
    refine RankMetric.finrank_le_card_mul_sub_of_forall_rank_ge hd ?_
    rintro _ ⟨M, rfl⟩ hne
    have hMne : M.1 ≠ 0 := fun h0 ↦ hne (by rw [show M = 0 from Subtype.ext h0, map_zero])
    have hrange : Set.range M.1.col = ψ '' Set.range (φ M).col := by
      rw [← Set.range_comp]; exact congrArg Set.range (funext fun j ↦ (congrArg Subtype.val
        (b.equivFun.symm_apply_apply ⟨M.1.col j, (mem_codeSupportSubspace_iff.mp M.2).2 j⟩)).symm)
    rw [(by rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hrange,
      ← map_span]; exact (equivMapOfInjective ψ hψ _).finrank_eq : (φ M).rank = M.1.rank)]
    exact hrank M.1 (mem_codeSupportSubspace_iff.mp M.2).1 hMne
  rw [LinearMap.finrank_range_of_inj hinj, Fintype.card_fin, Fintype.card_fin] at hsing
  simpa [r, finrank_orthCompl U] using hsing

/-- Rank formulas and intermediate lower bound for an MRD code `C ≤ Matrix (Fin n) (Fin m) F`
with `0 < m < n` (Gluesing-Luerssen--Jany). -/
theorem qPolymatroidOfCode_mrd_lt (hm : 0 < m) (hmn : m < n)
    {C : Submodule F (Matrix (Fin n) (Fin m) F)} (hMRD : RankMetric.IsMRD C)
    (U : Submodule F (Fin n → F)) :
    let d := RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin m) F))
    (n - d + 1 ≤ Module.finrank F U →
        (qPolymatroidOfCode hm C).rk U = ((n * (m - d + 1) : ℕ) : ℝ) / (m : ℝ)) ∧
      (Module.finrank F U ≤ m - d + 1 →
        (qPolymatroidOfCode hm C).rk U = (Module.finrank F U : ℝ)) ∧
      (m - d + 2 ≤ Module.finrank F U ∧ Module.finrank F U ≤ n - d →
        max (1 : ℝ) ((Module.finrank F U : ℝ) / (m : ℝ)) * ((m - d + 1 : ℕ) : ℝ) ≤
          (qPolymatroidOfCode hm C).rk U) := by
  intro d; have hd1 : 1 ≤ d := RankMetric.minRankDist_pos_of_ne_bot hMRD.ne_bot
  have hdm : d ≤ m := (minRankDist_le_min hMRD.ne_bot).trans (min_le_right _ _)
  have hCdim : Module.finrank F C = n * (m - d + 1) := by
    simpa [Fintype.card_fin, max_eq_left hmn.le, min_eq_right hmn.le] using hMRD.finrank_eq
  have hle_m (V : Submodule F (Fin n → F)) (hV : Module.finrank F V ≤ m - d + 1) :=
    qPolymatroidOfCode_mrd_rk_le_min hm hMRD (by rw [min_eq_right hmn.le]; exact hV)
  refine ⟨fun hU ↦ by rw [qPolymatroidOfCode_rk_of_gt_sub_minRankDist hm (by omega), hCdim],
    hle_m U, fun ⟨hlo, _⟩ ↦ ?_⟩
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _), one_mul, max_le_iff]; refine ⟨?_, ?_⟩
  · obtain ⟨V, hVU, hVdim⟩ := exists_le_and_finrank_eq U (by omega : m - d + 1 ≤ _)
    exact (hVdim ▸ hle_m V (by omega)) ▸ (qPolymatroidOfCode hm C).rk_mono hVU
  · have hsub_le := finrank_codeSupportSubspace_le_mul_sub U hd1
      ((RankMetric.le_minRankDist_iff_forall_ne_zero hMRD.ne_bot).mp le_rfl)
    have hUn : Module.finrank F U ≤ n := by simpa [Module.finrank_fin_fun] using finrank_le U
    have : (n - Module.finrank F U) * (m - d + 1) + Module.finrank F U * (m - d + 1) =
        n * (m - d + 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel hUn]
    rw [div_mul_eq_mul_div, qPolymatroidOfCode_rk_apply]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : Module.finrank F U *
      (m - d + 1) ≤ Module.finrank F C - Module.finrank F (codeSupportSubspace C U)))
      (by positivity)

/-- Piecewise rank formula for an MRD code `C ≤ Matrix (Fin n) (Fin (n - 1)) F` (`2 ≤ n`). -/
theorem qPolymatroidOfCode_mrd_pred (hn : 2 ≤ n)
    {C : Submodule F (Matrix (Fin n) (Fin (n - 1)) F)} (hMRD : RankMetric.IsMRD C)
    (U : Submodule F (Fin n → F)) :
    let hm : 0 < n - 1 := by omega
    let d := RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin (n - 1)) F))
    (n - d + 1 ≤ Module.finrank F U →
        (qPolymatroidOfCode hm C).rk U = ((n * (n - d) : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ∧
      (Module.finrank F U ≤ n - d →
        (qPolymatroidOfCode hm C).rk U = (Module.finrank F U : ℝ)) := by
  intro hm d; have h1 := qPolymatroidOfCode_mrd_lt hm (by omega : n - 1 < n) hMRD U
  have hdm : d ≤ n - 1 := (minRankDist_le_min hMRD.ne_bot).trans (min_le_right _ _)
  exact ⟨fun hU ↦ by have hrhs := h1.1 hU; rwa [show n - 1 - d + 1 = n - d by omega] at hrhs,
    fun hU ↦ h1.2.1 (by omega)⟩

/-- An `[n × (n - 1)]` MRD code with `1 < d` never yields a `1`-denominator $q$-polymatroid. -/
theorem qPolymatroidOfCode_mrd_pred_not_isDenominator_one (hn : 2 ≤ n)
    {C : Submodule F (Matrix (Fin n) (Fin (n - 1)) F)} (hMRD : RankMetric.IsMRD C)
    (hd : 1 < RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin (n - 1)) F))) :
    ¬ (qPolymatroidOfCode (by omega : 0 < n - 1) C).IsDenominator 1 := by
  set d := RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin (n - 1)) F))
  have hdm : d ≤ n - 1 := (minRankDist_le_min hMRD.ne_bot).trans (min_le_right _ _)
  intro hden; obtain ⟨k, hk⟩ := (QPolymatroid.isDenominator_one_iff _).mp hden ⊤
  rw [(qPolymatroidOfCode_mrd_pred hn hMRD ⊤).1 (by simp; omega)] at hk
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hnat : n * (n - d) = k * (n - 1) := by exact_mod_cast (by
    simpa [d, Nat.cast_mul] using ((eq_div_iff hn1).mp hk.symm).symm :
      ((n * (n - d) : ℕ) : ℝ) = ((k * (n - 1) : ℕ) : ℝ))
  have hcop : Nat.Coprime (n - 1) n :=
    (show n = (n - 1) + 1 by omega) ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left ⟨k, hnat.trans (mul_comm _ _)⟩); omega
end MRDCodes

/-! ### 5. Convex Combinations of `[n × (n - 1)]` MRD Codes (Theorem 8.8 & Remark 8.9) -/
private noncomputable def gf2Basis (n : ℕ) [NeZero n] :
    Module.Basis (Fin n) (ZMod 2) (GaloisField 2 n) :=
  (Module.finBasis (ZMod 2) (GaloisField 2 n)).reindex
    (finCongr (GaloisField.finrank (p := 2) (n := n) (NeZero.ne n)))
section MRDCombinations
variable {F : Type*} [Field F] {n : ℕ}

/-- Every MRD code `C ≤ Matrix (Fin n) (Fin (n - 1)) F` (`2 ≤ n`) has dimension `n * (n - d)`,
divisible by `n`, and strictly greater than `1`. -/
theorem finrank_of_isMRD_pred (hn : 2 ≤ n)
    {C : Submodule F (Matrix (Fin n) (Fin (n - 1)) F)} (hMRD : RankMetric.IsMRD C) :
    Module.finrank F C =
        n * (n - RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin (n - 1)) F))) ∧
      n ∣ Module.finrank F C ∧ 1 < Module.finrank F C := by
  set d := RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin (n - 1)) F))
  have hdm : d ≤ n - 1 := (minRankDist_le_min hMRD.ne_bot).trans (min_le_right _ _)
  have hdim : Module.finrank F C = n * (n - d) := by
    simpa [Fintype.card_fin, max_eq_left (by omega : n - 1 ≤ n), min_eq_right
      (by omega : n - 1 ≤ n), d, show n - 1 - d + 1 = n - d by omega] using hMRD.finrank_eq
  exact ⟨hdim, ⟨n - d, hdim⟩,
    hdim ▸ lt_of_lt_of_le (by omega : 1 < n) (Nat.le_mul_of_pos_right n (by omega))⟩

/-- Dimension-cutoff form of the `[n × (n - 1)]` MRD rank formula using `k / n = n - d`. -/
theorem qPolymatroidOfCode_mrd_pred_rk_cases (hn : 2 ≤ n)
    {C : Submodule F (Matrix (Fin n) (Fin (n - 1)) F)} (hMRD : RankMetric.IsMRD C)
    (U : Submodule F (Fin n → F)) :
    let hm : 0 < n - 1 := by omega
    let k := Module.finrank F C
    (Module.finrank F U ≤ k / n → (qPolymatroidOfCode hm C).rk U = (Module.finrank F U : ℝ)) ∧
      (k / n < Module.finrank F U →
        (qPolymatroidOfCode hm C).rk U = (k : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  intro hm k; obtain ⟨hdim, -, -⟩ := finrank_of_isMRD_pred hn hMRD
  have hdiv : k / n = n - RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin (n - 1)) F)) := by
    dsimp [k]; rw [hdim, Nat.mul_div_cancel_left _ (by omega)]
  have hcor := qPolymatroidOfCode_mrd_pred hn hMRD U
  exact ⟨fun _ ↦ hcor.2 (by omega), fun _ ↦ by rw [hcor.1 (by omega)]; dsimp [k]; rw [hdim]⟩

/-- For any two `[n × (n - 1)]` MRD codes `C₁, C₂` (`2 ≤ n`) and `λ = a / b` (`1 ≤ a < b`),
`μ = b(n - 1)` is a denominator for `M = (1 - λ) • M[C₁] + λ • M[C₂]` and every subspace of
`Fin n → F` is `μ`-independent in `M`. -/
theorem mrdPredConvComb_isDenominator_and_isMuIndep (hn : 2 ≤ n)
    {C₁ C₂ : Submodule F (Matrix (Fin n) (Fin (n - 1)) F)}
    (hC₁ : RankMetric.IsMRD C₁) (hC₂ : RankMetric.IsMRD C₂) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    let hm : 0 < n - 1 := by omega
    let lam : ℚ := (a : ℚ) / (b : ℚ)
    let hl0 : 0 ≤ 1 - (lam : ℝ) := sub_nonneg.mpr (by
      simpa [lam] using
        (div_le_one (by exact_mod_cast (by omega : 0 < b))).mpr (by exact_mod_cast hab.le))
    let hl1 : 1 - (lam : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    let M := (qPolymatroidOfCode hm C₁).convComb (qPolymatroidOfCode hm C₂) (1 - (lam : ℝ)) hl0 hl1
    let μ : ℚ := ((b * (n - 1) : ℕ) : ℚ)
    M.IsDenominator μ ∧ ∀ X : Submodule F (Fin n → F), M.IsMuIndep μ X := by
  intro hm lam hl0 hl1 M μ
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hn1pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm
  have hlamR : (lam : ℝ) = (a : ℝ) / (b : ℝ) := by simp [lam, Rat.cast_div, Rat.cast_natCast]
  have hmul_eq (X : Submodule F (Fin n → F)) : (μ : ℝ) * M.rk X = ((b - a : ℕ) : ℝ) *
      (((n - 1 : ℕ) : ℝ) * (qPolymatroidOfCode hm C₁).rk X) + (a : ℝ) * (((n - 1 : ℕ) : ℝ) *
        (qPolymatroidOfCode hm C₂).rk X) := by
    simp only [M, QPolymatroid.convComb_rk_apply, μ, hlamR, Nat.cast_sub hab.le]
    rw [Rat.cast_natCast, Nat.cast_mul]; field_simp [hb0.ne']; ring
  rw [QPolymatroid.isDenominator_def]
  refine ⟨⟨by dsimp [μ]; exact_mod_cast Nat.mul_pos (by omega : 0 < b) hm, fun X ↦ ?_⟩, fun X ↦ ?_⟩
  · obtain ⟨r₁, hr₁⟩ := ((QPolymatroid.isDenominator_def _ _).mp
      (qPolymatroidOfCode_isDenominator hm C₁)).2 X
    obtain ⟨r₂, hr₂⟩ := ((QPolymatroid.isDenominator_def _ _).mp
      (qPolymatroidOfCode_isDenominator hm C₂)).2 X
    exact ⟨(b - a) * r₁ + a * r₂, by
      rw [Rat.cast_natCast] at hr₁ hr₂; rw [hmul_eq X, hr₁, hr₂]; push_cast; rfl⟩
  · rw [QPolymatroid.isMuIndep_def]; intro J _
    have hμpos : (0 : ℝ) < (μ : ℝ) := by
      dsimp [μ]; rw [Rat.cast_natCast]; exact_mod_cast Nat.mul_pos (by omega : 0 < b) hm
    rw [div_le_iff₀ hμpos, mul_comm, hmul_eq J]
    have hrk_ge {C : Submodule F (Matrix (Fin n) (Fin (n - 1)) F)} (hC : RankMetric.IsMRD C) :
        (Module.finrank F J : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (qPolymatroidOfCode hm C).rk J := by
      by_cases hJ : Module.finrank F J ≤
          n - RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin (n - 1)) F))
      · rw [(qPolymatroidOfCode_mrd_pred hn hC J).2 hJ]
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ n - 1))
      · rw [(qPolymatroidOfCode_mrd_pred hn hC J).1 (by omega), mul_div_cancel₀ _ hn1pos.ne']
        have hdm := (minRankDist_le_min hC.ne_bot).trans (min_le_right n (n - 1))
        have hJn : Module.finrank F J ≤ n := by simpa [Module.finrank_fin_fun] using finrank_le J
        exact_mod_cast hJn.trans (Nat.le_mul_of_pos_right n (by omega))
    have : ((b - a : ℕ) : ℝ) + (a : ℝ) = (b : ℝ) := by rw [Nat.cast_sub hab.le]; ring
    nlinarith [hrk_ge hC₁, hrk_ge hC₂, Nat.cast_nonneg (α := ℝ) (Module.finrank F J),
      Nat.cast_nonneg (α := ℝ) (b - a), Nat.cast_nonneg (α := ℝ) a,
      show (1 : ℝ) ≤ (b : ℝ) from by exact_mod_cast (by omega : 1 ≤ b)]

/-- For any two `[n × (n - 1)]` MRD codes `C₁, C₂` (`2 ≤ n`) with `1 < dim(C₁) < dim(C₂)`,
`n ≤ dim(C₁) + dim(C₂)`, and `λ = a / b` (`1 ≤ a < b`, `Nat.Coprime a b`), `μ = b(n - 1)` is a
denominator for `M = (1 - λ) • M[C₁] + λ • M[C₂]` and every subspace of `Fin n → F` is
`μ`-independent in `M`. -/
theorem mrdPredConvComb_isDenominator_and_isMuIndep_of_finrank_lt (hn : 2 ≤ n)
    {C₁ C₂ : Submodule F (Matrix (Fin n) (Fin (n - 1)) F)}
    (hC₁ : RankMetric.IsMRD C₁) (hC₂ : RankMetric.IsMRD C₂)
    (_hk₁ : 1 < Module.finrank F C₁) (_hk₁₂ : Module.finrank F C₁ < Module.finrank F C₂)
    (_hk_sum : n ≤ Module.finrank F C₁ + Module.finrank F C₂)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (_hcop : Nat.Coprime a b) :
    let hm : 0 < n - 1 := by omega
    let lam : ℚ := (a : ℚ) / (b : ℚ)
    let hl0 : 0 ≤ 1 - (lam : ℝ) := sub_nonneg.mpr (by
      simpa [lam] using
        (div_le_one (by exact_mod_cast (by omega : 0 < b))).mpr (by exact_mod_cast hab.le))
    let hl1 : 1 - (lam : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    let M := (qPolymatroidOfCode hm C₁).convComb (qPolymatroidOfCode hm C₂) (1 - (lam : ℝ)) hl0 hl1
    let μ : ℚ := ((b * (n - 1) : ℕ) : ℚ)
    M.IsDenominator μ ∧ ∀ X : Submodule F (Fin n → F), M.IsMuIndep μ X :=
  mrdPredConvComb_isDenominator_and_isMuIndep hn hC₁ hC₂ ha hab

/-- Explicit `[5 × 4]` binary Gabidulin MRD codes `C₁` (`k₁ = 10`, `d₁ = 3`) and `C₂` (`k₂ = 15`,
`d₂ = 2`) jointly witnessing all hypotheses and conclusions of the `[n × (n - 1)]` MRD convex
combination theorem. -/
theorem remark89_witness {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ C₁ C₂ : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 4) (ZMod 2)),
      RankMetric.IsMRD C₁ ∧ Module.finrank (ZMod 2) C₁ = 10 ∧
      RankMetric.minRankDist (C₁ : Set (Matrix (Fin 5) (Fin 4) (ZMod 2))) = 3 ∧
      RankMetric.IsMRD C₂ ∧ Module.finrank (ZMod 2) C₂ = 15 ∧
      RankMetric.minRankDist (C₂ : Set (Matrix (Fin 5) (Fin 4) (ZMod 2))) = 2 ∧
      1 < Module.finrank (ZMod 2) C₁ ∧ Module.finrank (ZMod 2) C₁ < Module.finrank (ZMod 2) C₂ ∧
      5 ≤ Module.finrank (ZMod 2) C₁ + Module.finrank (ZMod 2) C₂ ∧
      let lam : ℚ := (a : ℚ) / (b : ℚ)
      let hl0 : 0 ≤ 1 - (lam : ℝ) := sub_nonneg.mpr (by
        simpa [lam] using
          (div_le_one (by exact_mod_cast (by omega : 0 < b))).mpr (by exact_mod_cast hab.le))
      let hl1 : 1 - (lam : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
      let M := (qPolymatroidOfCode (by norm_num : 0 < 5 - 1) C₁).convComb
        (qPolymatroidOfCode (by norm_num : 0 < 5 - 1) C₂) (1 - (lam : ℝ)) hl0 hl1
      M.IsDenominator ((b * 4 : ℕ) : ℚ) ∧
        ∀ X : Submodule (ZMod 2) (Fin 5 → ZMod 2), M.IsMuIndep ((b * 4 : ℕ) : ℚ) X := by
  let γ := gf2Basis 5; let g : Fin 4 → GaloisField 2 5 := fun j ↦ γ j.castSucc
  have hg : LinearIndependent (ZMod 2) g :=
    γ.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective 4)
  let C₁ := RankMetric.matrixGabidulinCode γ g 2; let C₂ := RankMetric.matrixGabidulinCode γ g 3
  have h1m := RankMetric.isMRD_matrixGabidulinCode γ hg (by norm_num : 1 ≤ 2) (by norm_num)
  have h2m := RankMetric.isMRD_matrixGabidulinCode γ hg (by norm_num : 1 ≤ 3) (by norm_num)
  have h1k := RankMetric.finrank_matrixGabidulinCode γ hg (κ := 2) (by norm_num)
  have h2k := RankMetric.finrank_matrixGabidulinCode γ hg (κ := 3) (by norm_num)
  have h1d := RankMetric.minRankDist_matrixGabidulinCode γ hg (κ := 2) (by norm_num) (by norm_num)
  have h2d := RankMetric.minRankDist_matrixGabidulinCode γ hg (κ := 3) (by norm_num) (by norm_num)
  simp only [Fintype.card_fin] at h1k h2k h1d h2d; norm_num at h1k h2k h1d h2d
  have hcomb := mrdPredConvComb_isDenominator_and_isMuIndep (by omega : 2 ≤ 5) h1m h2m ha hab
  refine ⟨C₁, C₂, h1m, h1k, h1d, h2m, h2k, h2d, ?_, ?_, ?_, hcomb.1, hcomb.2⟩ <;>
    dsimp only [C₁, C₂] <;> omega
end MRDCombinations

/-! ### 6. Extremal vs. Non-Extremal Representable Codes in $\mathcal{P}_2^3$ (Example 8.10) -/
section Example810

/-- Explicit `[3 × 2, 3, 2]` binary Gabidulin MRD code. -/
noncomputable def ex810MRDCode : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 2) (ZMod 2)) :=
  RankMetric.matrixGabidulinCode (gf2Basis 3) (fun j : Fin 2 ↦ gf2Basis 3 j.castSucc) 1

/-- Rank-metric parameters `[3 × 2, 3, 2]` and MRD property of `ex810MRDCode`. -/
theorem ex810MRDCode_params : RankMetric.IsMRD ex810MRDCode ∧
    Module.finrank (ZMod 2) ex810MRDCode = 3 ∧
    RankMetric.minRankDist (ex810MRDCode : Set (Matrix (Fin 3) (Fin 2) (ZMod 2))) = 2 := by
  have hg : LinearIndependent (ZMod 2) (fun j : Fin 2 ↦ gf2Basis 3 j.castSucc) :=
    (gf2Basis 3).linearIndependent.comp Fin.castSucc (Fin.castSucc_injective 2)
  exact ⟨RankMetric.isMRD_matrixGabidulinCode (gf2Basis 3) hg (by norm_num) (by norm_num),
    (by dsimp [ex810MRDCode]
        exact RankMetric.finrank_matrixGabidulinCode (gf2Basis 3) hg (κ := 1) (by norm_num)),
    by simpa [ex810MRDCode] using
      RankMetric.minRankDist_matrixGabidulinCode (gf2Basis 3) hg (by norm_num) (by norm_num)⟩

/-- Every `[3 × 2, 3, 2]` binary MRD code `C` induces the strict midpoint
`(1 / 2) • U_{1, 3}(2) + (1 / 2) • U_{2, 3}(2)` with rank values `0`, `1`, and `3 / 2`. -/
theorem qPolymatroidOfCode_mrd_three_two_eq_convComb
    {C : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 2) (ZMod 2))} (hMRD : RankMetric.IsMRD C)
    (hd : RankMetric.minRankDist (C : Set (Matrix (Fin 3) (Fin 2) (ZMod 2))) = 2) :
    qPolymatroidOfCode (by norm_num : 0 < 2) C =
      qMatroidRatConvComb (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 1)
        (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2) (1 / 2) (by norm_num) (by norm_num) ∧
      IsStrictConvCombOf (qPolymatroidOfCode (by norm_num : 0 < 2) C)
        (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 1).toQPolymatroid
        (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2).toQPolymatroid ∧
      (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 1).toQPolymatroid ≠
        (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2).toQPolymatroid ∧
      (∀ U : Submodule (ZMod 2) (Fin 3 → ZMod 2),
        (U = ⊥ → (qPolymatroidOfCode (by norm_num : 0 < 2) C).rk U = 0) ∧
        (Module.finrank (ZMod 2) U = 1 → (qPolymatroidOfCode (by norm_num : 0 < 2) C).rk U = 1) ∧
        (2 ≤ Module.finrank (ZMod 2) U →
          (qPolymatroidOfCode (by norm_num : 0 < 2) C).rk U = 3 / 2)) := by
  have h0 (U : Submodule (ZMod 2) (Fin 3 → ZMod 2)) (e : U = ⊥) :
      (qPolymatroidOfCode (by norm_num : 0 < 2) C).rk U = 0 := by rw [e, QPolymatroid.rk_bot]
  have h1 (U : Submodule (ZMod 2) (Fin 3 → ZMod 2)) (e : Module.finrank (ZMod 2) U = 1) :
      (qPolymatroidOfCode (by norm_num : 0 < 2) C).rk U = 1 := by
    rw [(qPolymatroidOfCode_mrd_pred (by omega : 2 ≤ 3) hMRD U).2 (by omega), e]; simp
  have h2 (U : Submodule (ZMod 2) (Fin 3 → ZMod 2)) (e : 2 ≤ Module.finrank (ZMod 2) U) :
      (qPolymatroidOfCode (by norm_num : 0 < 2) C).rk U = 3 / 2 := by
    rw [(qPolymatroidOfCode_mrd_pred (by omega : 2 ≤ 3) hMRD U).1 (by omega), hd]; norm_num
  have heq : qPolymatroidOfCode (by norm_num : 0 < 2) C =
      qMatroidRatConvComb (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 1)
        (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2) (1 / 2) (by norm_num) (by norm_num) :=
    QPolymatroid.ext_rk fun U ↦ by
      have : Module.finrank (ZMod 2) U ≤ 3 := by simpa [Module.finrank_fin_fun] using finrank_le U
      rw [qMatroidRatConvComb_rk_apply, QMatroid.uniform_rk_apply, QMatroid.uniform_rk_apply]
      interval_cases hdim : Module.finrank (ZMod 2) U <;> [rw [h0 U (finrank_eq_zero.mp hdim)];
        rw [h1 U hdim]; rw [h2 U (by omega)]; rw [h2 U (by omega)]] <;> norm_num
  exact ⟨heq, heq ▸ isStrictConvCombOf_qMatroidRatConvComb _ _ (by norm_num) (by norm_num),
    fun h ↦ by simpa using congrArg (fun M : QPolymatroid (ZMod 2) (Fin 3 → ZMod 2) ↦ M.rk ⊤) h,
    fun U ↦ ⟨h0 U, h1 U, h2 U⟩⟩

/-- Every `[3 × 2, 3, 2]` binary MRD code `C` gives the midpoint of `U_{1, 3}(2)` and `U_{2, 3}(2)`
in $\mathcal{P}_2^3$, hence is not an extreme point of $\mathcal{P}_2^3$ (Example 8.10). -/
theorem qPolymatroidOfCode_mrd_three_two_notMem_extremePoints
    {C : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 2) (ZMod 2))} (hMRD : RankMetric.IsMRD C)
    (hd : RankMetric.minRankDist (C : Set (Matrix (Fin 3) (Fin 2) (ZMod 2))) = 2) :
    let U₁ := QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 1
    let U₂ := QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2
    pointOfQPolymatroid (qPolymatroidOfCode (by norm_num : 0 < 2) C) =
        (1 / 2 : ℝ) • pointOfQMatroid U₁ + (1 / 2 : ℝ) • pointOfQMatroid U₂ ∧
      pointOfQPolymatroid (qPolymatroidOfCode (by norm_num : 0 < 2) C) ∉
        (qRankPolytope (ZMod 2) (Fin 3 → ZMod 2)).extremePoints ℝ := by
  intro U₁ U₂
  have hconv := qPolymatroidOfCode_mrd_three_two_eq_convComb hMRD hd
  have hpt : pointOfQPolymatroid (qPolymatroidOfCode (by norm_num : 0 < 2) C) =
      (1 / 2 : ℝ) • pointOfQMatroid U₁ + (1 / 2 : ℝ) • pointOfQMatroid U₂ := by
    ext X; simp only [pointOfQPolymatroid_apply, hconv.1, qMatroidRatConvComb_rk_apply,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      pointOfQMatroid_apply, U₁, U₂]; ring
  refine ⟨hpt, fun hmem ↦ ?_⟩
  have h12 := (mem_extremePoints.mp hmem).2 (pointOfQMatroid U₁)
    (pointOfQMatroid_mem_qRankPolytope U₁) (pointOfQMatroid U₂)
    (pointOfQMatroid_mem_qRankPolytope U₂) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      hpt.symm⟩
  have htop := congrFun (h12.1.trans h12.2.symm) ⊤
  simp [U₁, U₂, QMatroid.uniform_rk_apply] at htop

/-- `M[ex810MRDCode]` is not an extreme point of $\mathcal{P}_2^3$ (Example 8.10). -/
theorem ex810MRDCode_notMem_extremePoints :
    pointOfQPolymatroid (qPolymatroidOfCode (by norm_num : 0 < 2) ex810MRDCode) ∉
      (qRankPolytope (ZMod 2) (Fin 3 → ZMod 2)).extremePoints ℝ :=
  (qPolymatroidOfCode_mrd_three_two_notMem_extremePoints ex810MRDCode_params.1
    ex810MRDCode_params.2.2).2

/-- First generator matrix of the `[3 × 2, 3, 1]` vertex code `ex810VertexCode`. -/
def ex810Mat0 : Matrix (Fin 3) (Fin 2) (ZMod 2) := ![![1, 0], ![0, 0], ![0, 0]]
/-- Second generator matrix of the `[3 × 2, 3, 1]` vertex code `ex810VertexCode`. -/
def ex810Mat1 : Matrix (Fin 3) (Fin 2) (ZMod 2) := ![![0, 1], ![0, 1], ![0, 0]]
/-- Third generator matrix of the `[3 × 2, 3, 1]` vertex code `ex810VertexCode`. -/
def ex810Mat2 : Matrix (Fin 3) (Fin 2) (ZMod 2) := ![![0, 0], ![1, 1], ![1, 0]]
/-- Binary `[3 × 2, 3, 1]` rank-metric code spanning an extreme point of $\mathcal{P}_2^3$. -/
def ex810VertexCode : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 2) (ZMod 2)) :=
  span (ZMod 2) {ex810Mat0, ex810Mat1, ex810Mat2}

private def ex810ParamMap : (Fin 3 → ZMod 2) →ₗ[ZMod 2] Matrix (Fin 3) (Fin 2) (ZMod 2) where
  toFun c := c 0 • ex810Mat0 + c 1 • ex810Mat1 + c 2 • ex810Mat2
  map_add' _ _ := by simp only [Pi.add_apply, add_smul]; module
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
private lemma ex810ParamMap_injective : Function.Injective ex810ParamMap := by
  rw [injective_iff_map_eq_zero]; decide
private lemma range_ex810ParamMap : LinearMap.range ex810ParamMap = ex810VertexCode := by
  refine le_antisymm ?_ (span_le.mpr fun M hM ↦ ?_)
  · rintro _ ⟨c, rfl⟩; exact add_mem (add_mem (smul_mem _ _ (subset_span (by simp)))
      (smul_mem _ _ (subset_span (by simp)))) (smul_mem _ _ (subset_span (by simp)))
  · rcases hM with rfl | rfl | rfl
    exacts [⟨![1, 0, 0], by decide⟩, ⟨![0, 1, 0], by decide⟩, ⟨![0, 0, 1], by decide⟩]

/-- Dimension `3` and minimum rank distance `1` of `ex810VertexCode`. -/
theorem ex810VertexCode_params : Module.finrank (ZMod 2) ex810VertexCode = 3 ∧
    RankMetric.minRankDist (ex810VertexCode : Set (Matrix (Fin 3) (Fin 2) (ZMod 2))) = 1 := by
  have hdim : Module.finrank (ZMod 2) ex810VertexCode = 3 := by
    rw [← range_ex810ParamMap, LinearMap.finrank_range_of_inj ex810ParamMap_injective,
      Module.finrank_fin_fun]
  have h0rk : ex810Mat0.rank ≤ 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (finrank_mono (t := (ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2))
      (span_le.mpr (Set.range_subset_iff.mpr fun j ↦ by
        fin_cases j <;> exact mem_span_singleton.mpr (by decide)))).trans
      (finrank_span_singleton (by decide : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0)).le
  exact ⟨hdim, le_antisymm ((RankMetric.minRankDist_le_rank_of_mem (subset_span (by simp))
    (by decide : ex810Mat0 ≠ 0)).trans h0rk)
    (RankMetric.minRankDist_pos_of_ne_bot fun h ↦ by rw [h, finrank_bot] at hdim; omega)⟩

private def ex810Ker (U : Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
  (codeSupportSubspace ex810VertexCode U).comap ex810ParamMap
private lemma exists_smul_zmod2 {v w : Fin 3 → ZMod 2} :
    (∃ a : ZMod 2, a • w = v) ↔ v = 0 ∨ v = w := by revert v w; decide
private lemma card_ex810LineKer {u : Fin 3 → ZMod 2} (hu : u ≠ 0) :
    (Finset.univ.filter fun c : Fin 3 → ZMod 2 ↦ (∑ i : Fin 3, u i * (ex810ParamMap c) i 0 = 0) ∧
      (∑ i : Fin 3, u i * (ex810ParamMap c) i 1 = 0)).card =
      2 ^ (if u = ![0, 0, 1] ∨ u = ![0, 1, 1] then 2 else 1) := by revert u hu; decide
private lemma card_ex810PlaneKer {w : Fin 3 → ZMod 2} (hw : w ≠ 0) :
    (Finset.univ.filter fun c : Fin 3 → ZMod 2 ↦
      ((ex810ParamMap c).col 0 = 0 ∨ (ex810ParamMap c).col 0 = w) ∧
        ((ex810ParamMap c).col 1 = 0 ∨ (ex810ParamMap c).col 1 = w)).card =
      2 ^ (if w = ![1, 0, 0] ∨ w = ![1, 1, 0] then 1 else 0) := by revert w hw; decide
private lemma rk_ex810VertexCode_of_card (U : Submodule (ZMod 2) (Fin 3 → ZMod 2))
    (P : (Fin 3 → ZMod 2) → Prop) [DecidablePred P] (hP : ∀ c, c ∈ ex810Ker U ↔ P c)
    {k : ℕ} (hk : (Finset.univ.filter P).card = 2 ^ k) :
    (qPolymatroidOfCode (by norm_num : 0 < 2) ex810VertexCode).rk U = ((3 - k : ℕ) : ℝ) / 2 := by
  classical
  have : Fintype ↥(ex810Ker U) := Subtype.fintype _
  have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := ex810Ker U)
  rw [ZMod.card, Fintype.card_subtype, Finset.filter_congr (p := fun c ↦ c ∈ ex810Ker U)
    (q := P) fun c _ ↦ hP c, hk] at hpow
  have hfin : Module.finrank (ZMod 2) (codeSupportSubspace ex810VertexCode U) = k := by
    rw [show codeSupportSubspace ex810VertexCode U = (ex810Ker U).map ex810ParamMap by
        rw [ex810Ker, map_comap_eq, range_ex810ParamMap,
          inf_eq_right.mpr (codeSupportSubspace_le _ _)],
      ← (equivMapOfInjective ex810ParamMap ex810ParamMap_injective _).finrank_eq]
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow.symm
  rw [qPolymatroidOfCode_rk_apply, ex810VertexCode_params.1, hfin]; norm_num

/-- Rank values of `M[ex810VertexCode]` on `1`-dimensional subspaces of `Fin 3 → ZMod 2`. -/
theorem ex810VertexCode_rk_line {u : Fin 3 → ZMod 2} (hu : u ≠ 0) :
    (qPolymatroidOfCode (by norm_num : 0 < 2) ex810VertexCode).rk ((ZMod 2) ∙ u) =
      if u = ![0, 0, 1] ∨ u = ![0, 1, 1] then 1 / 2 else 1 := by
  rw [rk_ex810VertexCode_of_card ((ZMod 2) ∙ u) _ (fun c ↦ by
      simp only [ex810Ker, mem_comap, mem_codeSupportSubspace_iff, mem_orthCompl_iff,
        mem_span_singleton, forall_exists_index]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨by simpa using h 0 _ 1 rfl, by simpa using h 1 _ 1 rfl⟩,
        fun ⟨h0, h1⟩ ↦ ⟨range_ex810ParamMap ▸ LinearMap.mem_range_self _ _, fun j _ a ha ↦ by
          subst ha; simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
            ← Finset.mul_sum]; fin_cases j <;> simp [h0, h1]⟩⟩) (card_ex810LineKer hu)]
  split_ifs <;> norm_num

/-- Rank values of `M[ex810VertexCode]` on `2`-dimensional subspaces of `Fin 3 → ZMod 2`. -/
theorem ex810VertexCode_rk_plane {w : Fin 3 → ZMod 2} (hw : w ≠ 0) :
    (qPolymatroidOfCode (by norm_num : 0 < 2) ex810VertexCode).rk (orthCompl ((ZMod 2) ∙ w)) =
      if w = ![1, 0, 0] ∨ w = ![1, 1, 0] then 1 else 3 / 2 := by
  rw [rk_ex810VertexCode_of_card (orthCompl ((ZMod 2) ∙ w)) _ (fun c ↦ by
      simp only [ex810Ker, mem_comap, mem_codeSupportSubspace_iff, orthCompl_orthCompl,
        mem_span_singleton, ← exists_smul_zmod2]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ ↦
        ⟨range_ex810ParamMap ▸ LinearMap.mem_range_self _ _, fun j ↦ by
          fin_cases j <;> assumption⟩⟩) (card_ex810PlaneKer hw)]
  split_ifs <;> norm_num

/-- Full-space rank `3 / 2` of `M[ex810VertexCode]`. -/
theorem ex810VertexCode_rk_top :
    (qPolymatroidOfCode (by norm_num : 0 < 2) ex810VertexCode).rk ⊤ = 3 / 2 := by
  rw [qPolymatroidOfCode_rk_apply, codeSupportSubspace_top, finrank_bot, Nat.sub_zero,
    ex810VertexCode_params.1]; norm_num

private lemma span_le_orthCompl_span {u w : Fin 3 → ZMod 2} (h : ∑ i : Fin 3, w i * u i = 0) :
    (ZMod 2) ∙ u ≤ orthCompl ((ZMod 2) ∙ w) :=
  span_le.mpr (Set.singleton_subset_iff.mpr (mem_orthCompl_iff.mpr fun _ hv ↦ by
    rcases mem_span_singleton.mp hv with ⟨c, rfl⟩
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h, mul_zero]))
private lemma sup_span_eq_orthCompl (u₁ u₂ w : Fin 3 → ZMod 2) (h : u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₁ ≠ u₂ ∧
    w ≠ 0 ∧ ∑ i : Fin 3, w i * u₁ i = 0 ∧ ∑ i : Fin 3, w i * u₂ i = 0) :
    ((ZMod 2) ∙ u₁) ⊓ ((ZMod 2) ∙ u₂) = ⊥ ∧
      ((ZMod 2) ∙ u₁) ⊔ ((ZMod 2) ∙ u₂) = orthCompl ((ZMod 2) ∙ w) := by
  rcases h with ⟨hu₁, hu₂, hne, hw, h1, h2⟩
  have hinf : ((ZMod 2) ∙ u₁) ⊓ ((ZMod 2) ∙ u₂) = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
    rcases mem_span_singleton.mp hx.1 with ⟨a, rfl⟩; rcases mem_span_singleton.mp hx.2 with ⟨b, hb⟩
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl; · simp
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with rfl | rfl
    · exact absurd (by simpa using hb.symm) hu₁
    · exact absurd (by simpa using hb.symm) hne
  have := finrank_sup_add_finrank_inf_eq ((ZMod 2) ∙ u₁) ((ZMod 2) ∙ u₂)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hu₁, finrank_span_singleton hu₂] at this
  exact ⟨hinf, eq_of_le_of_finrank_eq (sup_le (span_le_orthCompl_span h1)
    (span_le_orthCompl_span h2)) (by rw [finrank_orthCompl, finrank_span_singleton hw]; omega)⟩
private lemma convComb_pin_le {a b x y t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : x ≤ t) (hy : y ≤ t) (h : a * x + b * y = t) : x = t ∧ y = t := by
  have h0 : a * (t - x) + b * (t - y) = 0 := by linear_combination t * hab - h
  have := mul_nonneg ha.le (sub_nonneg.mpr hx); have := mul_nonneg hb.le (sub_nonneg.mpr hy)
  exact ⟨(eq_of_sub_eq_zero ((mul_eq_zero.mp (by linarith)).resolve_left ha.ne')).symm,
    (eq_of_sub_eq_zero ((mul_eq_zero.mp (by linarith)).resolve_left hb.ne')).symm⟩
private lemma convComb_pin_ge {a b x y t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : t ≤ x) (hy : t ≤ y) (h : a * x + b * y = t) : x = t ∧ y = t :=
  let h' := convComb_pin_le ha hb hab (neg_le_neg hx) (neg_le_neg hy) (by linarith)
  ⟨by linarith [h'.1], by linarith [h'.2]⟩

/-- `M[ex810VertexCode]` cannot be written as a strict convex combination `a • v₁ + b • v₂` of two
distinct $q$-rank functions, so it is an extreme point of $\mathcal{P}_2^3$. -/
theorem ex810VertexCode_not_strict_convComb_isQRankFunction
    {v₁ v₂ : Submodule (ZMod 2) (Fin 3 → ZMod 2) → ℝ} (hv₁ : IsQRankFunction v₁)
    (hv₂ : IsQRankFunction v₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hcomb : ∀ X, a * v₁ X + b * v₂ X =
      (qPolymatroidOfCode (by norm_num : 0 < 2) ex810VertexCode).rk X) :
    v₁ = (qPolymatroidOfCode (by norm_num : 0 < 2) ex810VertexCode).rk ∧
      v₂ = (qPolymatroidOfCode (by norm_num : 0 < 2) ex810VertexCode).rk := by
  have hv₁' := isQRankFunction_iff.mp hv₁; have hv₂' := isQRankFunction_iff.mp hv₂
  let Mv := qPolymatroidOfCode (by norm_num : 0 < 2) ex810VertexCode
  let H₁ := orthCompl ((ZMod 2) ∙ ![1, 0, 0]); let H₂ := orthCompl ((ZMod 2) ∙ ![1, 1, 0])
  let H₀ := orthCompl ((ZMod 2) ∙ ![0, 1, 0]); let L₀ := (ZMod 2) ∙ (![0, 0, 1] : Fin 3 → ZMod 2)
  have hline {u : Fin 3 → ZMod 2} (hu : u ≠ 0) (h01 : u ≠ ![0, 0, 1]) (h11 : u ≠ ![0, 1, 1]) :
      v₁ ((ZMod 2) ∙ u) = 1 ∧ v₂ ((ZMod 2) ∙ u) = 1 := convComb_pin_le ha hb hab
    ((hv₁'.1 _).2.trans_eq <| by rw [finrank_span_singleton hu]; simp)
    ((hv₂'.1 _).2.trans_eq <| by rw [finrank_span_singleton hu]; simp)
    ((hcomb _).trans <| by rw [ex810VertexCode_rk_line hu, ite_eq_right (by tauto)])
  have htop_rk : Mv.rk ⊤ = 3 / 2 := ex810VertexCode_rk_top
  have h001_rk : Mv.rk L₀ = 1 / 2 :=
    (ex810VertexCode_rk_line (by decide)).trans (ite_eq_left (by decide))
  have hH₀_rk : Mv.rk H₀ = 3 / 2 :=
    (ex810VertexCode_rk_plane (by decide)).trans (ite_eq_right (by decide))
  have hH_pin (w u : Fin 3 → ZMod 2) (h : u ≠ 0 ∧ u ≠ ![0, 0, 1] ∧ u ≠ ![0, 1, 1] ∧
      ∑ i : Fin 3, w i * u i = 0) (hw : w ≠ 0 ∧ (w = ![1, 0, 0] ∨ w = ![1, 1, 0])) :=
    have hL := hline h.1 h.2.1 h.2.2.1
    convComb_pin_ge ha hb hab (hL.1 ▸ hv₁'.2.1 (span_le_orthCompl_span h.2.2.2))
      (hL.2 ▸ hv₂'.2.1 (span_le_orthCompl_span h.2.2.2))
      ((hcomb _).trans ((ex810VertexCode_rk_plane hw.1).trans (ite_eq_left hw.2)))
  have hH₁_pin := hH_pin ![1, 0, 0] ![0, 1, 0] (by decide) (by decide)
  have hH₂_pin := hH_pin ![1, 1, 0] ![1, 1, 0] (by decide) (by decide)
  obtain ⟨hi12, hs12⟩ := sup_span_eq_orthCompl ![1, 0, 0] ![1, 1, 0] ![0, 0, 1] (by decide)
  have hH₁₂_inf : H₁ ⊓ H₂ = L₀ := by rw [← orthCompl_sup, hs12, orthCompl_orthCompl]
  have hH₁₂_sup : H₁ ⊔ H₂ = ⊤ := by rw [← orthCompl_inf, hi12, orthCompl_bot]
  have hsum_top : v₁ ⊤ + v₁ L₀ = 2 ∧ v₂ ⊤ + v₂ L₀ = 2 := convComb_pin_le ha hb hab
    (by linarith [hH₁₂_sup ▸ hH₁₂_inf ▸ hv₁'.2.2 H₁ H₂, hH₁_pin.1, hH₂_pin.1])
    (by linarith [hH₁₂_sup ▸ hH₁₂_inf ▸ hv₂'.2.2 H₁ H₂, hH₁_pin.2, hH₂_pin.2])
    (by linear_combination (hcomb ⊤) + (hcomb L₀) + htop_rk + h001_rk)
  obtain ⟨hi0, hs0⟩ := sup_span_eq_orthCompl ![1, 0, 0] ![0, 0, 1] ![0, 1, 0] (by decide)
  have hH₀_diff : v₁ H₀ - v₁ L₀ = 1 ∧ v₂ H₀ - v₂ L₀ = 1 :=
    have hL := hline (by decide) (by decide) (by decide) (u := ![1, 0, 0])
    convComb_pin_le ha hb hab (by linarith [hs0 ▸ hi0 ▸ hv₁'.2.2 _ L₀, hv₁.rk_bot, hL.1])
      (by linarith [hs0 ▸ hi0 ▸ hv₂'.2.2 _ L₀, hv₂.rk_bot, hL.2])
      (by linear_combination (hcomb H₀) - (hcomb L₀) + hH₀_rk - h001_rk)
  have h001_pin : v₁ L₀ = 1 / 2 ∧ v₂ L₀ = 1 / 2 := convComb_pin_le ha hb hab
    (by linarith [hv₁'.2.1 (le_top : H₀ ≤ ⊤), hH₀_diff.1, hsum_top.1])
    (by linarith [hv₂'.2.1 (le_top : H₀ ≤ ⊤), hH₀_diff.2, hsum_top.2]) ((hcomb _).trans h001_rk)
  have htop_pin : v₁ ⊤ = 3 / 2 ∧ v₂ ⊤ = 3 / 2 :=
    ⟨by linarith [hsum_top.1, h001_pin.1], by linarith [hsum_top.2, h001_pin.2]⟩
  obtain ⟨hi1, hs1⟩ := sup_span_eq_orthCompl ![0, 0, 1] ![0, 1, 1] ![1, 0, 0] (by decide)
  have h011_pin : v₁ ((ZMod 2) ∙ ![0, 1, 1]) = 1 / 2 ∧ v₂ ((ZMod 2) ∙ ![0, 1, 1]) = 1 / 2 :=
    convComb_pin_ge ha hb hab
      (by linarith [hs1 ▸ hi1 ▸ hv₁'.2.2 L₀ _, hv₁.rk_bot, hH₁_pin.1, h001_pin.1])
      (by linarith [hs1 ▸ hi1 ▸ hv₂'.2.2 L₀ _, hv₂.rk_bot, hH₁_pin.2, h001_pin.2])
      ((hcomb _).trans ((ex810VertexCode_rk_line (by decide)).trans (ite_eq_left (by decide))))
  have h1d {X : Submodule (ZMod 2) (Fin 3 → ZMod 2)} (hX : Module.finrank (ZMod 2) X = 1) :
      ∃ u : Fin 3 → ZMod 2, u ≠ 0 ∧ X = (ZMod 2) ∙ u :=
    let ⟨u, huX, hu0⟩ :=
      exists_mem_ne_zero_of_ne_bot (p := X) fun h ↦ by rw [h, finrank_bot] at hX; omega
    ⟨u, hu0, (eq_of_le_of_finrank_eq (span_le.mpr (Set.singleton_subset_iff.mpr huX))
      ((finrank_span_singleton hu0).trans hX.symm)).symm⟩
  have htr {X} {t : ℝ} (hp : v₁ X = t ∧ v₂ X = t) (he : Mv.rk X = t) :=
    hp.imp (·.trans he.symm) (·.trans he.symm)
  have hball (X : Submodule (ZMod 2) (Fin 3 → ZMod 2)) : v₁ X = Mv.rk X ∧ v₂ X = Mv.rk X := by
    have hX : Module.finrank (ZMod 2) X ≤ 3 := by simpa [Module.finrank_fin_fun] using finrank_le X
    interval_cases hd : Module.finrank (ZMod 2) X
    · rw [finrank_eq_zero.mp hd, hv₁.rk_bot, hv₂.rk_bot, Mv.rk_bot]; exact ⟨rfl, rfl⟩
    · obtain ⟨u, hu0, rfl⟩ := h1d hd; have hrk := ex810VertexCode_rk_line hu0
      split_ifs at hrk with h
      · rcases h with rfl | rfl <;> exact htr (by first | exact h001_pin | exact h011_pin) hrk
      · exact htr (hline hu0 (by tauto) (by tauto)) hrk
    · obtain ⟨w, hw0, hw_eq⟩ := h1d (by rw [finrank_orthCompl, hd] :
        Module.finrank (ZMod 2) (orthCompl X) = 1)
      rw [← orthCompl_orthCompl X, hw_eq]; have hrk := ex810VertexCode_rk_plane hw0
      split_ifs at hrk with h
      · rcases h with rfl | rfl <;> exact htr (by first | exact hH₁_pin | exact hH₂_pin) hrk
      · exact htr (convComb_pin_le ha hb hab ((hv₁'.2.1 le_top).trans_eq htop_pin.1)
          ((hv₂'.2.1 le_top).trans_eq htop_pin.2) ((hcomb _).trans hrk)) hrk
    · rw [eq_top_of_finrank_eq (S := X) (by rw [hd, Module.finrank_fin_fun])]
      exact htr htop_pin htop_rk
  exact ⟨funext fun X ↦ (hball X).1, funext fun X ↦ (hball X).2⟩

/-- `M[ex810VertexCode]` is an extreme point of $\mathcal{P}_2^3$ (Example 8.10). -/
theorem ex810VertexCode_mem_extremePoints :
    pointOfQPolymatroid (qPolymatroidOfCode (by norm_num : 0 < 2) ex810VertexCode) ∈
      (qRankPolytope (ZMod 2) (Fin 3 → ZMod 2)).extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨pointOfQPolymatroid_mem_qRankPolytope _,
    fun v₁ hv₁ v₂ hv₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩
  have ⟨h1, h2⟩ := ex810VertexCode_not_strict_convComb_isQRankFunction
    (mem_qRankPolytope_iff_isQRankFunction.mp hv₁)
    (mem_qRankPolytope_iff_isQRankFunction.mp hv₂) ha hb hab fun X ↦ by
      simpa [pointOfQPolymatroid_apply] using congrFun hc X
  exact ⟨by ext X; simp [h1], by ext X; simp [h2]⟩

/-- `M[ex810VertexCode]` is a representable $q$-polymatroid in $\mathcal{P}_2^3$. -/
theorem ex810VertexCode_isRepresentable :
    IsRepresentableQPolymatroid (qPolymatroidOfCode (by norm_num : 0 < 2) ex810VertexCode) :=
  isRepresentableQPolymatroid_qPolymatroidOfCode (by norm_num) ex810VertexCode
end Example810
end Papers.arxiv_2505_08018
