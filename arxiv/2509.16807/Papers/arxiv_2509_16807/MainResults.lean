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

public import PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance
public import PaperLib.Analysis.InftyProjection
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2509_16807.IntrinsicBasis

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.TFAE

/-!
# Main Characterization of Isometric Copies of $\ell_\infty^n$ inside $\ell_\infty^N$

This module formalizes the Banach–Mazur distance, projection-constant, and determinantal
characterization results of B. Deręgowska, S. Foucart, and B. Lewandowska,
*"When is a subspace of $\ell_\infty^N$ isometrically isomorphic to $\ell_\infty^n$?"*
(`arXiv:2509.16807`, `Codim_v3.tex`, sections on Banach–Mazur distances, projection constants,
and the main result):

- Operator-matrix correspondence on $\ell_\infty^N$ (`projMatrix`, `piLpCLM_projMatrix`,
  `norm_projMatrix_eq`).
- Hahn–Banach domination of the projection constant by the Banach–Mazur distance to $\ell_\infty^n$
  (`exists_projection_norm_le_of_cle`, `projectionConstant_le_banachMazurDist`,
  `projectionConstant_toReal_le_banachMazurDist`).
- First centerpiece upper bound (`banachMazurDist_le_max_intrinsicL1Norm`):
  for any $S$ with $|S| = m$ and $\det(F_S) \ne 0$,
  `d(V, \ell_\infty^n) \le \max\{1, \max_{k \in S} \|h(S)^k\|_1 - 1\}`.
- Cauchy–Binet selection of a doubly nonsingular minor (`proj_factorization_exists_det_ne_zero`):
  every projection $P$ onto $V$ admits $S$ with $\det(F_S) \ne 0$ and $\det(I - P_S^S) \ne 0$.
- Second centerpiece inequality (`maxIntrinsicL1Norm_sub_one_le_of_proj`,
  `maxIntrinsicL1Norm_sub_one_le_of_minimal_proj`):
  for any projection $P$ onto $V$ and any $S$ with $\det(F_S) \ne 0$ and $\det(I - P_S^S) \ne 0$,
  `\max_{k \in S} \|h(S)^k\|_1 - 1 \le 1 + (\|P\| - 1) \|(I - P_S^S)^{-1}\|`.
- Main equivalence (`isometricallyIsomorphic_linfty_iff_of_cols`,
  `isometricallyIsomorphic_linfty_iff`, `isometricallyIsomorphic_linfty_tfae_of_cols`,
  `isometricallyIsomorphic_linfty_tfae`, `projectionConstant_eq_one_iff_banachMazurDist_eq_one`):
  equivalence of intrinsic-basis $\ell_1$-norm bounds $\|h(S)^k\|_1 \le 2$, isometric isomorphism
  with $\ell_\infty^n$, unit Banach–Mazur distance, and unit projection constant.

## Main declarations

- `Papers.arxiv_2509_16807.projMatrix`
- `Papers.arxiv_2509_16807.projectionConstant_le_banachMazurDist`
- `Papers.arxiv_2509_16807.banachMazurDist_le_max_intrinsicL1Norm`
- `Papers.arxiv_2509_16807.proj_factorization_exists_det_ne_zero`
- `Papers.arxiv_2509_16807.maxIntrinsicL1Norm_sub_one_le_of_proj`
- `Papers.arxiv_2509_16807.maxIntrinsicL1Norm_sub_one_le_of_minimal_proj`
- `Papers.arxiv_2509_16807.isometricallyIsomorphic_linfty_iff_of_cols`
- `Papers.arxiv_2509_16807.isometricallyIsomorphic_linfty_iff`
- `Papers.arxiv_2509_16807.isometricallyIsomorphic_linfty_tfae_of_cols`
- `Papers.arxiv_2509_16807.isometricallyIsomorphic_linfty_tfae`
- `Papers.arxiv_2509_16807.projectionConstant_eq_one_iff_banachMazurDist_eq_one`

## Source correspondence

- `Codim_v3.tex`:
  - `Banach-Mazur distances and projection constants` (lines 387--429):
    `exists_projection_norm_le_of_cle`, `projectionConstant_le_banachMazurDist`,
    `projectionConstant_toReal_le_banachMazurDist`,
    `projectionConstant_eq_one_iff_banachMazurDist_eq_one`.
  - Lemma 1 (lines 494--500, 517--553): `banachMazurDist_le_max_intrinsicL1Norm`.
  - Lemma 2 (lines 502--514, 556--680): `proj_factorization_exists_det_ne_zero`,
    `maxIntrinsicL1Norm_sub_one_le_of_proj`, `maxIntrinsicL1Norm_sub_one_le_of_minimal_proj`.
  - Theorem 1 (lines 474--492): `isometricallyIsomorphic_linfty_iff_of_cols`,
    `isometricallyIsomorphic_linfty_iff`, `isometricallyIsomorphic_linfty_tfae_of_cols`,
    `isometricallyIsomorphic_linfty_tfae`.

## Formalization Notes

- `Codim_v3.tex`, line 455: the ambient-index sign mismatch in the Laplace-expansion background
  formula is formalized using `rowIndexPos` in `Papers.arxiv_2509_16807.IntrinsicBasis`.
- `Codim_v3.tex`, lines 474--486 (Theorem 1):
  - Item `(i)` explicitly requires `(rowSubmatrix F S hS).det ≠ 0` to guard Lean's `div_zero`
    totalization of `intrinsicBasisVec` (reflecting the paper's implicit assumption `det(F_S) ≠ 0`
    so that `h(S)^k` is defined and forms a basis of `V^\perp`).
  - The 4-way equivalences involving `d(V, ℓ_∞^n) = 1` and `λ(V) = 1` assume `1 ≤ n` (`V ≠ {0}`),
    since for `n = 0` (`V = {0}`), `(i)` and `V ≃ₗᵢ ℓ_∞^0` hold whereas `d({0}, ℓ_∞^0) = 0 ≠ 1` and
    `λ({0}) = 0 ≠ 1`. Meanwhile, `(i) ↔ (ii)` (`isometricallyIsomorphic_linfty_iff_of_cols`,
    `isometricallyIsomorphic_linfty_iff`) and `λ(V) = 1 ↔ d(V, ℓ_∞^n) = 1`
    (`projectionConstant_eq_one_iff_banachMazurDist_eq_one`) hold unconditionally for all `n ≥ 0`.
-/

public section

open Matrix NormedSpace TauCeti
open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_16807

/-!
### 1. Matrix operators on $\ell_\infty^N$ and $\lambda(V) \le d(V, \ell_\infty^n)$
-/

section ProjectionsAndBanachMazur

/-- The standard `N × N` matrix associated with a continuous linear endomorphism `P` of
`PiLp ∞ (fun _ : Fin N ↦ ℝ)`. -/
@[expose] noncomputable def projMatrix {N : ℕ}
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ P (PiLp.single ∞ j 1) i

/-- Definitional formula for `projMatrix`. -/
theorem projMatrix_def {N : ℕ}
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    projMatrix P = Matrix.of fun i j ↦ P (PiLp.single ∞ j 1) i := rfl

@[simp, grind =]
theorem projMatrix_apply {N : ℕ}
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)) (i j : Fin N) :
    projMatrix P i j = P (PiLp.single ∞ j 1) i := rfl

private lemma piLp_top_eq_sum_single {N : ℕ} (x : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    x = ∑ j : Fin N, x.ofLp j • (PiLp.single ∞ j (1 : ℝ) : PiLp ∞ (fun _ : Fin N ↦ ℝ)) := by
  ext i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Every continuous linear endomorphism of `PiLp ∞ (fun _ : Fin N ↦ ℝ)` equals `piLpCLM` of its
matrix `projMatrix P`. -/
@[simp]
theorem piLpCLM_projMatrix {N : ℕ}
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    Matrix.piLpCLM ℝ ∞ ∞ (projMatrix P) = P := by
  ext x i
  rw [Matrix.piLpCLM_apply]
  conv_rhs => rw [piLp_top_eq_sum_single x, map_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply,
    smul_eq_mul, projMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

private lemma opNorm_piLpCLM_top_top_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Matrix.piLpCLM ℝ ∞ ∞ A‖ = maxRowL1Norm A := by
  have hEq : Matrix.piLpCLM ℝ ∞ ∞ A = ContinuousLinearMap.ofPiLpTopMatrix A := by
    ext x i
    simp
  rw [hEq]
  have hmat : (ContinuousLinearMap.ofPiLpTopMatrix A).toPiLpTopMatrix = A :=
    ContinuousLinearMap.toPiLpTopMatrix_ofPiLpTopMatrix A
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.opNorm_piLp_top_le_iff _ (maxRowL1Norm_nonneg A)]
    intro i
    rw [hmat]
    simpa [rowL1Norm_def] using rowL1Norm_le_maxRowL1Norm A i
  · refine (Matrix.maxRowL1Norm_le_iff A).2 ⟨norm_nonneg _, fun i ↦ ?_⟩
    have hle :=
      (ContinuousLinearMap.opNorm_piLp_top_le_iff
        (ContinuousLinearMap.ofPiLpTopMatrix A) (norm_nonneg _)).1 le_rfl i
    rw [hmat] at hle
    simpa [rowL1Norm_def] using hle

/-- Exact operator norm formula `‖P‖ = maxRowL1Norm (projMatrix P)` on `ℓ_∞^N`. -/
theorem norm_projMatrix_eq {N : ℕ}
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    ‖P‖ = maxRowL1Norm (projMatrix P) := by
  rw [← opNorm_piLpCLM_top_top_eq (projMatrix P), piLpCLM_projMatrix]

/-- Extending an isomorphism `T : V ≃L[ℝ] ℓ_∞^n` componentwise via Hahn–Banach yields an ambient
projection `P` onto `V` with `‖P‖ ≤ ‖T‖ * ‖T⁻¹‖`. -/
theorem exists_projection_norm_le_of_cle {N n : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)))
    (T : V ≃L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ)) :
    ∃ P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] V,
      (∀ v : V, P v = v) ∧
      ‖P‖ ≤ ‖(T : V →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ))‖ *
        ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] V)‖ := by
  obtain ⟨Text, hText_ext, hText_norm⟩ :=
    V.exists_extension_piLp_top (T : V →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ))
  let P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] V :=
    (T.symm : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] V).comp Text
  refine ⟨P, fun v ↦ ?_, ?_⟩
  · change T.symm (Text v) = v
    rw [hText_ext v]
    exact T.symm_apply_apply v
  · calc ‖P‖ ≤ ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] V)‖ * ‖Text‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] V)‖ *
            ‖(T : V →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ))‖ := by rw [hText_norm]
      _ = ‖(T : V →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ))‖ *
            ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] V)‖ := mul_comm _ _

/-- Every subspace `V ⊆ ℓ_∞^N` of dimension `n` satisfies `λ(V) ≤ ENNReal.ofReal d(V, ℓ_∞^n)`. -/
theorem projectionConstant_le_banachMazurDist {N n : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hdim : Module.finrank ℝ V = n) :
    NormedSpace.projectionConstant ℝ V ≤
      ENNReal.ofReal (TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
    rw [NormedSpace.projectionConstant_subsingleton]
    exact bot_le
  · have hne_n : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hfin_V : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le (le_top : V ≤ ⊤)
    have hfin_n : FiniteDimensional ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) :=
      (PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin n ↦ ℝ)).symm.toLinearEquiv.finiteDimensional
    have hdim_n : Module.finrank ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) = n := by
      rw [(PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin n ↦ ℝ)).toLinearEquiv.finrank_eq,
        Module.finrank_fin_fun]
    have hiso : Nonempty (PiLp ∞ (fun _ : Fin n ↦ ℝ) ≃L[ℝ] V) :=
      FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr (hdim_n.trans hdim.symm)
    have hbm := NormedSpace.projectionConstant_le_banachMazurDist_mul (𝕜 := ℝ) hiso
    rw [NormedSpace.projectionConstant_piLp_top, mul_one, TauCeti.banachMazurDist_comm] at hbm
    exact hbm

/-- Real-valued version of `projectionConstant_le_banachMazurDist`:
`λ(V).toReal ≤ d(V, ℓ_∞^n)`. -/
theorem projectionConstant_toReal_le_banachMazurDist {N n : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hdim : Module.finrank ℝ V = n) :
    (NormedSpace.projectionConstant ℝ V).toReal ≤
      TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ)) := by
  exact ENNReal.toReal_le_of_le_ofReal TauCeti.banachMazurDist_nonneg
    (projectionConstant_le_banachMazurDist V hdim)

/-- For every subspace `V ⊆ ℓ_∞^N`, `NormedSpace.projectionConstant ℝ V < ⊤`. -/
theorem projectionConstant_lt_top_of_submodule {N : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) :
    NormedSpace.projectionConstant ℝ V < ⊤ := by
  have _ : FiniteDimensional ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) :=
    (PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin N ↦ ℝ)).symm.toLinearEquiv.finiteDimensional
  have _ : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le (le_top : V ≤ ⊤)
  rw [V.projectionConstant_eq_relativeProjectionConstant_piLp_top]
  exact V.relativeProjectionConstant_lt_top

end ProjectionsAndBanachMazur

/-! ### 2. Upper bound on $d(V, \ell_\infty^n)$ via the intrinsic basis -/

section Lemma1

/-- Upper bound on the Banach–Mazur distance (`Codim_v3.tex`):
for `m + n = N` and any `m`-element row subset `S` with `det(F_S) ≠ 0`,
`d(V, ℓ_∞^n) ≤ max {1, max_{k ∈ S} ‖h(S)^k‖₁ - 1}`. -/
theorem banachMazurDist_le_max_intrinsicL1Norm {N m n : ℕ} (hN : m + n = N)
    (F : Matrix (Fin N) (Fin m) ℝ) (S : Finset (Fin N)) (hS : S.card = m)
    (hdet : (rowSubmatrix F S hS).det ≠ 0) :
    TauCeti.banachMazurDist ℝ (subspaceOfCols F) (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ≤
      max 1 (maxIntrinsicL1Norm F S hS - 1) := by
  classical
  let V := subspaceOfCols F
  have hSc : Sᶜ.card = N - m := by simp [Finset.card_compl, hS]
  let eNm : Fin (N - m) ≃ Fin n := finCongr (by omega)
  let embC : Fin n → Fin N := fun b ↦ Sᶜ.orderEmbOfFin hSc (eNm.symm b)
  let B : Matrix (Fin m) (Fin (N - m)) ℝ :=
    -((rowSubmatrix F S hS)⁻¹ᵀ * (complRowSubmatrix F S hS)ᵀ)
  have hFS_T_det : IsUnit (rowSubmatrix F S hS)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have hFS_B : (rowSubmatrix F S hS)ᵀ * B = -(complRowSubmatrix F S hS)ᵀ := by
    calc (rowSubmatrix F S hS)ᵀ * B
        = -((rowSubmatrix F S hS)ᵀ *
              ((rowSubmatrix F S hS)⁻¹ᵀ * (complRowSubmatrix F S hS)ᵀ)) := by
          simp [B, Matrix.mul_neg]
      _ = -(((rowSubmatrix F S hS)ᵀ * (rowSubmatrix F S hS)⁻¹ᵀ) *
            (complRowSubmatrix F S hS)ᵀ) := by rw [Matrix.mul_assoc]
      _ = -(((rowSubmatrix F S hS)ᵀ * (rowSubmatrix F S hS)ᵀ⁻¹) *
            (complRowSubmatrix F S hS)ᵀ) := by rw [Matrix.transpose_nonsing_inv]
      _ = -((1 : Matrix (Fin m) (Fin m) ℝ) * (complRowSubmatrix F S hS)ᵀ) := by
          rw [Matrix.mul_nonsing_inv _ hFS_T_det]
      _ = -(complRowSubmatrix F S hS)ᵀ := by rw [Matrix.one_mul]
  let toLin : V →ₗ[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) :=
    { toFun := fun v ↦ WithLp.toLp ∞ fun b ↦ v.1.ofLp (embC b)
      map_add' := fun u v ↦ by ext b; simp
      map_smul' := fun r v ↦ by ext b; simp }
  let invVec (w : PiLp ∞ (fun _ : Fin n ↦ ℝ)) : Fin N → ℝ :=
    let w' : Fin (N - m) → ℝ := fun c ↦ w.ofLp (eNm c)
    let uS : Fin m → ℝ := B *ᵥ w'
    fun i ↦
      if hi : i ∈ S then uS (rowIndexPos S hS i hi)
      else w' (rowIndexPos Sᶜ hSc i (Finset.mem_compl.mpr hi))
  have hinv_S (w : PiLp ∞ (fun _ : Fin n ↦ ℝ)) (a : Fin m) :
      invVec w (S.orderEmbOfFin hS a) = (B *ᵥ fun c ↦ w.ofLp (eNm c)) a := by
    have ha : S.orderEmbOfFin hS a ∈ S := S.orderEmbOfFin_mem hS a
    dsimp [invVec]
    rw [dite_eq_left ha, rowIndexPos_orderEmbOfFin]
  have hinv_Sc (w : PiLp ∞ (fun _ : Fin n ↦ ℝ)) (c : Fin (N - m)) :
      invVec w (Sᶜ.orderEmbOfFin hSc c) = w.ofLp (eNm c) := by
    have hc : Sᶜ.orderEmbOfFin hSc c ∉ S := Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem hSc c)
    dsimp [invVec]
    rw [dite_eq_right hc, rowIndexPos_orderEmbOfFin]
  have hinv_mem (w : PiLp ∞ (fun _ : Fin n ↦ ℝ)) : WithLp.toLp ∞ (invVec w) ∈ V := by
    change WithLp.toLp ∞ (invVec w) ∈ subspaceOfCols F
    rw [mem_subspaceOfCols_iff_transpose_mulVec, transpose_mulVec_eq_rowSubmatrix_add_compl F S hS]
    have h1 : invVec w ∘ S.orderEmbOfFin hS = B *ᵥ fun c ↦ w.ofLp (eNm c) :=
      funext (hinv_S w)
    have h2 : invVec w ∘ Sᶜ.orderEmbOfFin hSc = fun c ↦ w.ofLp (eNm c) :=
      funext (hinv_Sc w)
    rw [WithLp.ofLp_toLp, h1, h2, Matrix.mulVec_mulVec, hFS_B, Matrix.neg_mulVec, neg_add_cancel]
  have hinv_add (w₁ w₂ : PiLp ∞ (fun _ : Fin n ↦ ℝ)) :
      invVec (w₁ + w₂) = invVec w₁ + invVec w₂ := by
    ext i
    dsimp [invVec]
    split_ifs with hi
    · rw [show (fun c ↦ w₁.ofLp (eNm c) + w₂.ofLp (eNm c)) =
          (fun c ↦ w₁.ofLp (eNm c)) + (fun c ↦ w₂.ofLp (eNm c)) from rfl,
        Matrix.mulVec_add, Pi.add_apply]
    · simp
  have hinv_smul (r : ℝ) (w : PiLp ∞ (fun _ : Fin n ↦ ℝ)) :
      invVec (r • w) = r • invVec w := by
    ext i
    dsimp [invVec]
    split_ifs with hi
    · rw [show (fun c ↦ r * w.ofLp (eNm c)) = r • (fun c ↦ w.ofLp (eNm c)) from rfl,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    · simp
  let invLin : PiLp ∞ (fun _ : Fin n ↦ ℝ) →ₗ[ℝ] V :=
    { toFun := fun w ↦ ⟨WithLp.toLp ∞ (invVec w), hinv_mem w⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (by ext i; exact congrFun (hinv_add w₁ w₂) i)
      map_smul' := fun r w ↦ Subtype.ext (by ext i; exact congrFun (hinv_smul r w) i) }
  have hright (w : PiLp ∞ (fun _ : Fin n ↦ ℝ)) : toLin (invLin w) = w := by
    ext b
    change invVec w (embC b) = w.ofLp b
    dsimp [embC]
    rw [hinv_Sc w, eNm.apply_symm_apply]
  have hleft (v : V) : invLin (toLin v) = v := by
    have hvmem : v.1 ∈ subspaceOfCols F := v.2
    rw [mem_subspaceOfCols_iff_transpose_mulVec, transpose_mulVec_eq_rowSubmatrix_add_compl F S hS]
      at hvmem
    have hvS : v.1.ofLp ∘ S.orderEmbOfFin hS =
        B *ᵥ (v.1.ofLp ∘ Sᶜ.orderEmbOfFin hSc) := by
      have hmul := congrArg ((rowSubmatrix F S hS)⁻¹ᵀ *ᵥ ·) hvmem
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_mul _ hFS_T_det, Matrix.one_mulVec,
        Matrix.mulVec_zero, add_eq_zero_iff_eq_neg, ← Matrix.neg_mulVec,
        ← Matrix.transpose_nonsing_inv] at hmul
      exact hmul
    apply Subtype.ext
    ext i
    change invVec (toLin v) i = v.1.ofLp i
    by_cases hi : i ∈ S
    · have hia : i = S.orderEmbOfFin hS (rowIndexPos S hS i hi) :=
        (orderEmbOfFin_rowIndexPos S hS i hi).symm
      rw [hia, hinv_S]
      have hcomp : (fun c ↦ (toLin v).ofLp (eNm c)) = v.1.ofLp ∘ Sᶜ.orderEmbOfFin hSc := by
        ext c
        change v.1.ofLp (Sᶜ.orderEmbOfFin hSc (eNm.symm (eNm c))) = _
        rw [eNm.symm_apply_apply]
        rfl
      rw [hcomp]
      exact (congrFun hvS _).symm
    · have hic : i = Sᶜ.orderEmbOfFin hSc
          (rowIndexPos Sᶜ hSc i (Finset.mem_compl.mpr hi)) :=
        (orderEmbOfFin_rowIndexPos Sᶜ hSc i (Finset.mem_compl.mpr hi)).symm
      rw [hic, hinv_Sc]
      change v.1.ofLp (Sᶜ.orderEmbOfFin hSc (eNm.symm (eNm _))) = _
      rw [eNm.symm_apply_apply]
  let eLin : V ≃ₗ[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) :=
    LinearEquiv.ofLinearMap toLin invLin (LinearMap.ext hright) (LinearMap.ext hleft)
  have hto_bound : ∀ v : V, ‖eLin v‖ ≤ 1 * ‖v‖ := fun v ↦ by
    rw [one_mul, PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun b ↦ ?_) (norm_nonneg v)
    change ‖v.1.ofLp (embC b)‖ ≤ ‖v.1‖
    exact PiLp.norm_apply_le v.1 _
  have hinv_bound : ∀ w : PiLp ∞ (fun _ : Fin n ↦ ℝ),
      ‖eLin.symm w‖ ≤ max 1 (maxRowL1Norm B) * ‖w‖ := fun w ↦ by
    have hMnn : 0 ≤ max 1 (maxRowL1Norm B) := le_trans zero_le_one (le_max_left _ _)
    change ‖WithLp.toLp ∞ (invVec w)‖ ≤ max 1 (maxRowL1Norm B) * ‖w‖
    rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun i ↦ ?_) (mul_nonneg hMnn (norm_nonneg w))
    by_cases hi : i ∈ S
    · have hia : i = S.orderEmbOfFin hS (rowIndexPos S hS i hi) :=
        (orderEmbOfFin_rowIndexPos S hS i hi).symm
      rw [hia, PiLp.toLp_apply, hinv_S]
      let w'Lp : PiLp ∞ (fun _ : Fin (N - m) ↦ ℝ) := WithLp.toLp ∞ fun c ↦ w.ofLp (eNm c)
      have hw'Lp : ‖w'Lp‖ ≤ ‖w‖ := by
        rw [PiLp.norm_eq_ciSup]
        refine Real.iSup_le (fun c ↦ ?_) (norm_nonneg w)
        change ‖w.ofLp (eNm c)‖ ≤ ‖w‖
        exact PiLp.norm_apply_le w _
      have hcoord : ‖(B *ᵥ fun c ↦ w.ofLp (eNm c)) (rowIndexPos S hS i hi)‖ =
          ‖Matrix.piLpCLM ℝ ∞ ∞ B w'Lp (rowIndexPos S hS i hi)‖ := rfl
      calc ‖(B *ᵥ fun c ↦ w.ofLp (eNm c)) (rowIndexPos S hS i hi)‖
          = ‖Matrix.piLpCLM ℝ ∞ ∞ B w'Lp (rowIndexPos S hS i hi)‖ := hcoord
        _ ≤ ‖Matrix.piLpCLM ℝ ∞ ∞ B w'Lp‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖Matrix.piLpCLM ℝ ∞ ∞ B‖ * ‖w'Lp‖ := (Matrix.piLpCLM ℝ ∞ ∞ B).le_opNorm _
        _ = maxRowL1Norm B * ‖w'Lp‖ := by
            rw [opNorm_piLpCLM_top_top_eq B]
        _ ≤ max 1 (maxRowL1Norm B) * ‖w‖ :=
            mul_le_mul (le_max_right _ _) hw'Lp (norm_nonneg _) hMnn
    · have hic : i = Sᶜ.orderEmbOfFin hSc
          (rowIndexPos Sᶜ hSc i (Finset.mem_compl.mpr hi)) :=
        (orderEmbOfFin_rowIndexPos Sᶜ hSc i (Finset.mem_compl.mpr hi)).symm
      rw [hic, PiLp.toLp_apply, hinv_Sc]
      calc ‖w.ofLp (eNm (rowIndexPos Sᶜ hSc i _))‖
          ≤ ‖w‖ := PiLp.norm_apply_le w _
        _ = 1 * ‖w‖ := (one_mul _).symm
        _ ≤ max 1 (maxRowL1Norm B) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w)
  let toCLM : V →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) := toLin.mkContinuous 1 hto_bound
  let invCLM : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] V := invLin.mkContinuous _ hinv_bound
  let T : V ≃L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) :=
    ContinuousLinearEquiv.equivOfInverse toCLM invCLM hleft hright
  have hT_le : ‖(T : V →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one hto_bound
  have hTinv_le : ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] V)‖ ≤ max 1 (maxRowL1Norm B) :=
    ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _)) hinv_bound
  calc TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ))
      ≤ ‖(T : V →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ))‖ *
          ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] V)‖ := TauCeti.banachMazurDist_le T
    _ ≤ 1 * max 1 (maxRowL1Norm B) :=
        mul_le_mul hT_le hTinv_le (norm_nonneg _) zero_le_one
    _ = max 1 (maxRowL1Norm B) := one_mul _
    _ = max 1 (maxIntrinsicL1Norm F S hS - 1) :=
        (max_one_maxIntrinsicL1Norm_sub_one_eq F S hS hdet).symm

end Lemma1

/-! ### 3. Projection factorization and lower bound on $\lambda(V)$ -/

section Lemma2

private lemma transpose_mul_projMatrix_eq_zero {N m : ℕ}
    {F : Matrix (Fin N) (Fin m) ℝ}
    {P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    (hPrange : ∀ x, P x ∈ subspaceOfCols F) :
    Fᵀ * projMatrix P = 0 := by
  ext r j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hmem := hPrange (PiLp.single ∞ j 1)
  rw [mem_subspaceOfCols_iff] at hmem
  simpa [projMatrix_apply, dotProduct] using hmem r

/-- Factorization of `1 - projMatrix P` through `Z` and `intrinsicBasisMatrix F S hS`:
whenever `det(F_S) ≠ 0` and `P` is a projection onto `subspaceOfCols F`,
`1 - projMatrix P = ((1 - projMatrix P).submatrix id (S.orderEmbOfFin hS)) * (H(S))ᵀ`. -/
private theorem one_sub_projMatrix_eq_mul_transpose_intrinsicBasisMatrix {N m : ℕ}
    (F : Matrix (Fin N) (Fin m) ℝ) (S : Finset (Fin N)) (hS : S.card = m)
    (hdet : (rowSubmatrix F S hS).det ≠ 0)
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (hPfix : ∀ v ∈ subspaceOfCols F, P v = v) :
    1 - projMatrix P =
      ((1 - projMatrix P).submatrix id (S.orderEmbOfFin hS)) *
        (intrinsicBasisMatrix F S hS)ᵀ := by
  classical
  let H := intrinsicBasisMatrix F S hS
  ext i j
  let v0 : Fin N → ℝ := Pi.single j 1 - ∑ a : Fin m, H j a • Pi.single (S.orderEmbOfFin hS a) 1
  let v : PiLp ∞ (fun _ : Fin N ↦ ℝ) := WithLp.toLp ∞ v0
  have hv_mem : v ∈ subspaceOfCols F := by
    rw [mem_subspaceOfCols_iff_transpose_mulVec]
    ext r
    have hfac := congrFun (congrFun (eq_intrinsicBasisMatrix_mul_rowSubmatrix F S hS hdet) j) r
    rw [Matrix.mul_apply] at hfac
    simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply, v, v0,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    have hsingle : ∀ idx : Fin N,
        (∑ l : Fin N, F l r * (Pi.single idx (1 : ℝ) : Fin N → ℝ) l) = F idx r := by
      intro idx
      rw [Finset.sum_eq_single idx]
      · simp
      · intro l _ hl
        simp [hl]
      · intro hl
        exact (hl (Finset.mem_univ idx)).elim
    have hsum1 :
        (∑ l : Fin N, F l r * (Pi.single j (1 : ℝ) : Fin N → ℝ) l) = F j r := hsingle j
    have hsum2 : (∑ l : Fin N, ∑ a : Fin m, F l r * (H j a *
        (Pi.single (S.orderEmbOfFin hS a) (1 : ℝ) : Fin N → ℝ) l)) =
        ∑ a : Fin m, H j a * F (S.orderEmbOfFin hS a) r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      calc ∑ l : Fin N, F l r *
            (H j a * (Pi.single (S.orderEmbOfFin hS a) (1 : ℝ) : Fin N → ℝ) l)
          = H j a * ∑ l : Fin N, F l r *
              (Pi.single (S.orderEmbOfFin hS a) (1 : ℝ) : Fin N → ℝ) l := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = H j a * F (S.orderEmbOfFin hS a) r := by rw [hsingle]
    rw [hsum1, hsum2]
    dsimp only [H]
    simp_rw [← rowSubmatrix_apply F S hS _ r]
    rw [← hfac, sub_self]
  have hPv := hPfix v hv_mem
  have hv_clm : Matrix.piLpCLM ℝ ∞ ∞ (1 - projMatrix P) v = 0 := by
    ext idx
    have hP_clm : P v = Matrix.piLpCLM ℝ ∞ ∞ (projMatrix P) v := by
      rw [piLpCLM_projMatrix]
    simp only [Matrix.piLpCLM_apply, Matrix.sub_apply, Matrix.one_apply]
    have hid : ∑ x : Fin N, ((if idx = x then (1 : ℝ) else 0) - projMatrix P idx x) * v.ofLp x =
        v.ofLp idx - (Matrix.piLpCLM ℝ ∞ ∞ (projMatrix P) v).ofLp idx := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single idx]
      · simp
      · intro x _ hx
        simp [hx.symm]
      · intro hx
        exact (hx (Finset.mem_univ idx)).elim
    rw [hid, ← hP_clm, hPv, sub_self]
    rfl
  have hi0 := congrArg (fun u : PiLp ∞ (fun _ : Fin N ↦ ℝ) ↦ u.ofLp i) hv_clm
  simp only [Matrix.piLpCLM_apply, v, v0, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    PiLp.zero_apply] at hi0
  have hsum_single (idx : Fin N) :
      (∑ x : Fin N, (1 - projMatrix P) i x * (Pi.single idx (1 : ℝ) : Fin N → ℝ) x) =
        (1 - projMatrix P) i idx := by
    rw [Finset.sum_eq_single idx]
    · simp
    · intro x _ hx
      simp [hx]
    · intro hx
      exact (hx (Finset.mem_univ idx)).elim
  have hterm1 := hsum_single j
  have hterm2 : (∑ x : Fin N, ∑ a : Fin m, (1 - projMatrix P) i x *
      (H j a * (Pi.single (S.orderEmbOfFin hS a) (1 : ℝ) : Fin N → ℝ) x)) =
      ∑ a : Fin m, (1 - projMatrix P) i (S.orderEmbOfFin hS a) * H j a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc ∑ x : Fin N, (1 - projMatrix P) i x *
          (H j a * (Pi.single (S.orderEmbOfFin hS a) (1 : ℝ) : Fin N → ℝ) x)
        = (∑ x : Fin N, (1 - projMatrix P) i x *
            (Pi.single (S.orderEmbOfFin hS a) (1 : ℝ) : Fin N → ℝ) x) * H j a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (1 - projMatrix P) i (S.orderEmbOfFin hS a) * H j a := by rw [hsum_single]
  rw [hterm1, hterm2, sub_eq_zero] at hi0
  rw [hi0, Matrix.mul_apply]
  rfl

/-- Cauchy–Binet selection of an `m`-element index set `S` (`Codim_v3.tex`, lines 583--585,
654--658): for any projection `P` onto `subspaceOfCols F` (with `F` having linearly independent
columns), there exists `S` of cardinality `m` with both `det(F_S) ≠ 0` and `det(I - P_S^S) ≠ 0`.
-/
theorem proj_factorization_exists_det_ne_zero {N m : ℕ}
    (F : Matrix (Fin N) (Fin m) ℝ) (hli : LinearIndependent ℝ (fun j i ↦ F i j))
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (hPrange : ∀ x, P x ∈ subspaceOfCols F) (hPfix : ∀ v ∈ subspaceOfCols F, P v = v) :
    ∃ (S : Finset (Fin N)) (hS : S.card = m),
      (rowSubmatrix F S hS).det ≠ 0 ∧
      (1 - principalSubmatrix (projMatrix P) S hS).det ≠ 0 := by
  classical
  obtain ⟨S₀, hS₀, hdet₀⟩ := exists_rowSubmatrix_det_ne_zero_of_linearIndependent hli
  let W : Matrix (Fin N) (Fin m) ℝ := Matrix.of fun i s ↦
    if hi : i ∈ S₀ then (rowSubmatrix F S₀ hS₀)⁻¹ᵀ (rowIndexPos S₀ hS₀ i hi) s else 0
  have hFW : Fᵀ * W = 1 := by
    ext r s
    rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl (s := S₀)]
    have hcompl0 : (∑ i ∈ S₀ᶜ, Fᵀ r i * W i s) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hni : i ∉ S₀ := Finset.mem_compl.mp hi
      simp [W, hni]
    rw [hcompl0, add_zero]
    have hS₀sum : (∑ i ∈ S₀, Fᵀ r i * W i s) =
        ∑ a : Fin m, (rowSubmatrix F S₀ hS₀)ᵀ r a * (rowSubmatrix F S₀ hS₀)⁻¹ᵀ a s := by
      conv_lhs => rw [← S₀.map_orderEmbOfFin_univ hS₀, Finset.sum_map]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha : S₀.orderEmbOfFin hS₀ a ∈ S₀ := S₀.orderEmbOfFin_mem hS₀ a
      simp [W, ha, rowSubmatrix_apply]
    rw [hS₀sum, ← Matrix.mul_apply, Matrix.transpose_nonsing_inv]
    have hdetT : IsUnit (rowSubmatrix F S₀ hS₀)ᵀ.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hdet₀
    rw [Matrix.mul_nonsing_inv _ hdetT]
  let Y : Matrix (Fin N) (Fin m) ℝ := (1 - projMatrix P) * W
  have hFY : Fᵀ * Y = 1 := by
    calc Fᵀ * Y = (Fᵀ * (1 - projMatrix P)) * W := by simp [Y, Matrix.mul_assoc]
      _ = (Fᵀ - Fᵀ * projMatrix P) * W := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Fᵀ * W := by rw [transpose_mul_projMatrix_eq_zero hPrange, sub_zero]
      _ = 1 := hFW
  have hcb := Matrix.det_mul_eq_sum_fin_orderEmb Fᵀ Y
  rw [hFY, Matrix.det_one] at hcb
  have hex : ∃ e : Fin m ↪o Fin N, (Fᵀ.submatrix id e).det * (Y.submatrix e id).det ≠ 0 := by
    by_contra hnone
    push Not at hnone
    rw [Finset.sum_eq_zero (fun e _ ↦ hnone e)] at hcb
    exact one_ne_zero hcb
  obtain ⟨e, he⟩ := hex
  have heF : (Fᵀ.submatrix id e).det ≠ 0 := left_ne_zero_of_mul he
  have heY : (Y.submatrix e id).det ≠ 0 := right_ne_zero_of_mul he
  let S : Finset (Fin N) := Finset.univ.image e
  have hS : S.card = m := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have he_eq : e = S.orderEmbOfFin hS :=
    RelEmbedding.coe_fn_injective
      (Finset.orderEmbOfFin_unique hS (fun a ↦ Finset.mem_image_of_mem e (Finset.mem_univ a))
        e.strictMono)
  have hFdet : (rowSubmatrix F S hS).det ≠ 0 := by
    rw [rowSubmatrix_def, ← he_eq, ← Matrix.det_transpose, Matrix.transpose_submatrix]
    exact heF
  have hfac := one_sub_projMatrix_eq_mul_transpose_intrinsicBasisMatrix F S hS hFdet P hPfix
  have hYS : rowSubmatrix Y S hS =
      (1 - principalSubmatrix (projMatrix P) S hS) * (rowSubmatrix F S hS)⁻¹ᵀ := by
    have hY_eq : Y = ((1 - projMatrix P).submatrix id (S.orderEmbOfFin hS)) *
        (rowSubmatrix F S hS)⁻¹ᵀ := by
      have hHT : (intrinsicBasisMatrix F S hS)ᵀ = (rowSubmatrix F S hS)⁻¹ᵀ * Fᵀ := by
        rw [intrinsicBasisMatrix_eq_mul_inv F S hS hFdet, Matrix.transpose_mul]
      calc Y = (1 - projMatrix P) * W := rfl
        _ = (((1 - projMatrix P).submatrix id (S.orderEmbOfFin hS)) *
              (intrinsicBasisMatrix F S hS)ᵀ) * W := by rw [← hfac]
        _ = ((1 - projMatrix P).submatrix id (S.orderEmbOfFin hS)) *
              ((rowSubmatrix F S hS)⁻¹ᵀ * (Fᵀ * W)) := by
            rw [hHT, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = ((1 - projMatrix P).submatrix id (S.orderEmbOfFin hS)) *
              (rowSubmatrix F S hS)⁻¹ᵀ := by rw [hFW, Matrix.mul_one]
    have hZ_sub : rowSubmatrix ((1 - projMatrix P).submatrix id (S.orderEmbOfFin hS)) S hS =
        1 - principalSubmatrix (projMatrix P) S hS := by
      ext a b
      simp [rowSubmatrix_apply, principalSubmatrix_apply, Matrix.one_apply]
    rw [hY_eq, rowSubmatrix_mul, hZ_sub]
  have hYS_det : (rowSubmatrix Y S hS).det ≠ 0 := by
    rw [rowSubmatrix_def, ← he_eq]
    exact heY
  rw [hYS, Matrix.det_mul] at hYS_det
  exact ⟨S, hS, hFdet, left_ne_zero_of_mul hYS_det⟩

/-- Centerpiece lower bound (`Codim_v3.tex`), proved for any projection `P` onto
`subspaceOfCols F` and any `S` with `det(F_S) ≠ 0` and `det(I - P_S^S) ≠ 0`:
`max_{k ∈ S} ‖h(S)^k‖₁ - 1 ≤ 1 + (‖P‖ - 1) ‖(I - P_S^S)⁻¹‖`. -/
theorem maxIntrinsicL1Norm_sub_one_le_of_proj {N m : ℕ}
    (F : Matrix (Fin N) (Fin m) ℝ)
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (hPrange : ∀ x, P x ∈ subspaceOfCols F) (hPfix : ∀ v ∈ subspaceOfCols F, P v = v)
    (S : Finset (Fin N)) (hS : S.card = m)
    (hFdet : (rowSubmatrix F S hS).det ≠ 0)
    (hPdet : (1 - principalSubmatrix (projMatrix P) S hS).det ≠ 0) :
    maxIntrinsicL1Norm F S hS - 1 ≤
      1 + (‖P‖ - 1) *
        ‖Matrix.piLpCLM ℝ ∞ ∞ (1 - principalSubmatrix (projMatrix P) S hS)⁻¹‖ := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
    have h0 : maxIntrinsicL1Norm F ∅ hS = 0 := by simp [maxIntrinsicL1Norm_def]
    have hnorm0 :
        ‖Matrix.piLpCLM ℝ ∞ ∞ (1 - principalSubmatrix (projMatrix P) ∅ hS)⁻¹‖ = 0 := by
      rw [opNorm_piLpCLM_top_top_eq]
      exact Matrix.maxRowL1Norm_of_isEmpty _
    rw [h0, hnorm0]
    norm_num
  · let Pmat := projMatrix P
    let Zs : Matrix (Fin m) (Fin m) ℝ := 1 - principalSubmatrix Pmat S hS
    let H := intrinsicBasisMatrix F S hS
    have hSc : Sᶜ.card = N - m := by simp [Finset.card_compl, hS]
    let Z : Matrix (Fin N) (Fin m) ℝ := (1 - Pmat).submatrix id (S.orderEmbOfFin hS)
    have hfac := one_sub_projMatrix_eq_mul_transpose_intrinsicBasisMatrix F S hS hFdet P hPfix
    have hZs_eq : Z.submatrix (S.orderEmbOfFin hS) id = Zs := by
      ext a b
      simp [Z, Zs, principalSubmatrix_apply, Matrix.one_apply]
    have hP_SS (a b : Fin m) :
        Pmat (S.orderEmbOfFin hS a) (S.orderEmbOfFin hS b) =
          (if a = b then 1 else 0) - Zs a b := by
      simp [Zs, principalSubmatrix_apply, Matrix.one_apply]
    have hP_SSc (a : Fin m) (d : Fin (N - m)) :
        Pmat (S.orderEmbOfFin hS a) (Sᶜ.orderEmbOfFin hSc d) =
          -(∑ b : Fin m, Zs a b * H (Sᶜ.orderEmbOfFin hSc d) b) := by
      have h1P := congrFun (congrFun hfac (S.orderEmbOfFin hS a)) (Sᶜ.orderEmbOfFin hSc d)
      have hne : S.orderEmbOfFin hS a ≠ Sᶜ.orderEmbOfFin hSc d := by
        intro heq
        have ha := S.orderEmbOfFin_mem hS a
        have hd : Sᶜ.orderEmbOfFin hSc d ∈ Sᶜ := Sᶜ.orderEmbOfFin_mem hSc d
        rw [← heq] at hd
        exact (Finset.mem_compl.mp hd) ha
      rw [Matrix.sub_apply, Matrix.one_apply_ne hne, zero_sub, Matrix.mul_apply] at h1P
      have hZ_eq : ∀ b : Fin m, Z (S.orderEmbOfFin hS a) b = Zs a b := fun b ↦
        congrFun (congrFun hZs_eq a) b
      simp only [Matrix.submatrix_apply, id_eq, Matrix.transpose_apply] at h1P ⊢
      have hsub_P : -Pmat (S.orderEmbOfFin hS a) (Sᶜ.orderEmbOfFin hSc d) =
          ∑ b : Fin m, Zs a b * H (Sᶜ.orderEmbOfFin hSc d) b := by
        calc -Pmat (S.orderEmbOfFin hS a) (Sᶜ.orderEmbOfFin hSc d)
            = ∑ b : Fin m, Z (S.orderEmbOfFin hS a) b * H (Sᶜ.orderEmbOfFin hSc d) b := h1P
          _ = ∑ b : Fin m, Zs a b * H (Sᶜ.orderEmbOfFin hSc d) b :=
              Finset.sum_congr rfl fun b _ ↦ by rw [hZ_eq b]
      linarith
    let α (a : Fin m) : ℝ := |Zs a a| - ∑ b ∈ Finset.univ.erase a, |Zs a b|
    let β (a : Fin m) : ℝ :=
      ∑ d : Fin (N - m), |∑ b : Fin m, Zs a b * H (Sᶜ.orderEmbOfFin hSc d) b|
    have hrow_ineq (a : Fin m) : ‖P‖ - 1 + α a ≥ β a := by
      have hnormP : rowL1Norm Pmat (S.orderEmbOfFin hS a) ≤ ‖P‖ := by
        rw [norm_projMatrix_eq]
        exact rowL1Norm_le_maxRowL1Norm Pmat _
      have hsplit : rowL1Norm Pmat (S.orderEmbOfFin hS a) =
          (∑ b : Fin m, |Pmat (S.orderEmbOfFin hS a) (S.orderEmbOfFin hS b)|) +
            ∑ d : Fin (N - m), |Pmat (S.orderEmbOfFin hS a) (Sᶜ.orderEmbOfFin hSc d)| := by
        rw [rowL1Norm_def, ← Finset.sum_add_sum_compl (s := S)]
        have h1 := Finset.sum_map (Finset.univ : Finset (Fin m))
          (S.orderEmbOfFin hS).toEmbedding fun i ↦ |Pmat (S.orderEmbOfFin hS a) i|
        rw [S.map_orderEmbOfFin_univ hS] at h1
        have h2 := Finset.sum_map (Finset.univ : Finset (Fin (N - m)))
          (Sᶜ.orderEmbOfFin hSc).toEmbedding fun i ↦ |Pmat (S.orderEmbOfFin hS a) i|
        rw [Sᶜ.map_orderEmbOfFin_univ hSc] at h2
        simp only [Real.norm_eq_abs]
        rw [h1, h2]
        rfl
      have hS_sum : (∑ b : Fin m, |Pmat (S.orderEmbOfFin hS a) (S.orderEmbOfFin hS b)|) =
          |1 - Zs a a| + ∑ b ∈ Finset.univ.erase a, |Zs a b| := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hP_SS a a]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hba : a ≠ b := (Finset.ne_of_mem_erase hb).symm
        rw [hP_SS a b]
        simp [hba]
      have hSc_sum :
          (∑ d : Fin (N - m), |Pmat (S.orderEmbOfFin hS a) (Sᶜ.orderEmbOfFin hSc d)|) = β a := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hP_SSc a d, abs_neg]
      have htri : 1 - |Zs a a| ≤ |1 - Zs a a| := by
        have h := abs_sub_abs_le_abs_sub (1 : ℝ) (Zs a a)
        simpa using h
      linarith
    have hkey (c : Fin m → ℝ) :
        (‖P‖ - 1) * (∑ a : Fin m, |c a|) + (∑ b : Fin m, |(Zsᵀ *ᵥ c) b|) ≥
          ∑ d : Fin (N - m), |∑ a : Fin m, (∑ b : Fin m, Zs a b * H (Sᶜ.orderEmbOfFin hSc d) b) *
            c a| := by
      have hsum_ineq : (‖P‖ - 1) * (∑ a : Fin m, |c a|) + ∑ a : Fin m, α a * |c a| ≥
          ∑ a : Fin m, β a * |c a| := by
        calc ∑ a : Fin m, β a * |c a|
            ≤ ∑ a : Fin m, (‖P‖ - 1 + α a) * |c a| :=
              Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hrow_ineq a) (abs_nonneg _)
          _ = (‖P‖ - 1) * (∑ a : Fin m, |c a|) + ∑ a : Fin m, α a * |c a| := by
              simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hβ_ge : ∑ d : Fin (N - m),
            |∑ a : Fin m, (∑ b : Fin m, Zs a b * H (Sᶜ.orderEmbOfFin hSc d) b) * c a| ≤
          ∑ a : Fin m, β a * |c a| := by
        calc ∑ d : Fin (N - m),
              |∑ a : Fin m, (∑ b : Fin m, Zs a b * H (Sᶜ.orderEmbOfFin hSc d) b) * c a|
            ≤ ∑ d : Fin (N - m),
                ∑ a : Fin m, |(∑ b : Fin m, Zs a b * H (Sᶜ.orderEmbOfFin hSc d) b) * c a| :=
              Finset.sum_le_sum fun d _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a : Fin m, β a * |c a| := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              dsimp only [β]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun d _ ↦ abs_mul _ _
      have hα_le : ∑ a : Fin m, α a * |c a| ≤ ∑ b : Fin m, |(Zsᵀ *ᵥ c) b| := by
        have hswap : (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, |Zs a b| * |c a|) =
            ∑ b : Fin m, ∑ a ∈ Finset.univ.erase b, |Zs a b| * |c a| := by
          have h1 : ∀ a : Fin m, (∑ b ∈ Finset.univ.erase a, |Zs a b| * |c a|) =
              ∑ b : Fin m, if a = b then 0 else |Zs a b| * |c a| := fun a ↦ by
            rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin m))
              (fun b ↦ if a = b then 0 else |Zs a b| * |c a|) (Finset.mem_univ a)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            have hne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
            simp [hne]
          have h2 : ∀ b : Fin m, (∑ a ∈ Finset.univ.erase b, |Zs a b| * |c a|) =
              ∑ a : Fin m, if a = b then 0 else |Zs a b| * |c a| := fun b ↦ by
            rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin m))
              (fun a ↦ if a = b then 0 else |Zs a b| * |c a|) (Finset.mem_univ b)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            have hne : a ≠ b := Finset.ne_of_mem_erase ha
            simp [hne]
          simp_rw [h1, h2]
          exact Finset.sum_comm
        calc ∑ a : Fin m, α a * |c a|
            = (∑ a : Fin m, |Zs a a| * |c a|) -
                ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, |Zs a b| * |c a| := by
              simp_rw [α, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = (∑ b : Fin m, |Zs b b| * |c b|) -
                ∑ b : Fin m, ∑ a ∈ Finset.univ.erase b, |Zs a b| * |c a| := by rw [hswap]
          _ = ∑ b : Fin m, (|Zs b b * c b| - ∑ a ∈ Finset.univ.erase b, |Zs a b * c a|) := by
              rw [← Finset.sum_sub_distrib]
              simp_rw [abs_mul]
          _ ≤ ∑ b : Fin m, |(Zsᵀ *ᵥ c) b| := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              have hsplit_c : (Zsᵀ *ᵥ c) b =
                  Zs b b * c b + ∑ a ∈ Finset.univ.erase b, Zs a b * c a := by
                simp only [mulVec, dotProduct, transpose_apply]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
              have htri_b : |Zs b b * c b| - |∑ a ∈ Finset.univ.erase b, Zs a b * c a| ≤
                  |Zs b b * c b + ∑ a ∈ Finset.univ.erase b, Zs a b * c a| := by
                have h := abs_sub_abs_le_abs_sub (Zs b b * c b)
                  (-(∑ a ∈ Finset.univ.erase b, Zs a b * c a))
                rwa [abs_neg, sub_neg_eq_add] at h
              have habs_erase : |∑ a ∈ Finset.univ.erase b, Zs a b * c a| ≤
                  ∑ a ∈ Finset.univ.erase b, |Zs a b * c a| := Finset.abs_sum_le_sum_abs _ _
              rw [hsplit_c]
              linarith
      linarith
    have hSne : S.Nonempty := Finset.card_pos.mp (hS ▸ hm)
    rw [maxIntrinsicL1Norm_sub_one_eq_maxRowL1Norm F S hS hm hFdet]
    rw [opNorm_piLpCLM_top_top_eq Zs⁻¹]
    have hl_bound (l : Fin m) :
        l1Norm (intrinsicBasisVec F S hS (S.orderEmbOfFin hS l)) - 1 ≤
          1 + (‖P‖ - 1) * rowL1Norm Zs⁻¹ l := by
      let c : Fin m → ℝ := fun a ↦ Zs⁻¹ l a
      have hc_l1 : ∑ a : Fin m, |c a| = rowL1Norm Zs⁻¹ l := by
        rw [rowL1Norm_def]
        refine Finset.sum_congr rfl fun a _ ↦ (Real.norm_eq_abs _).symm
      have hZsc : Zsᵀ *ᵥ c = Pi.single l 1 := by
        have hc_eq : c = Zs⁻¹ᵀ *ᵥ (Pi.single l (1 : ℝ) : Fin m → ℝ) := by
          ext a
          simp only [mulVec, dotProduct, transpose_apply]
          symm
          rw [Finset.sum_eq_single l]
          · simp [c]
          · intro i _ hi
            simp [hi]
          · intro hl
            exact (hl (Finset.mem_univ l)).elim
        have hZsT_inv : Zsᵀ * Zs⁻¹ᵀ = 1 := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPdet),
            Matrix.transpose_one]
        rw [hc_eq, Matrix.mulVec_mulVec, hZsT_inv, Matrix.one_mulVec]
      have hZsc_l1 : ∑ b : Fin m, |(Zsᵀ *ᵥ c) b| = 1 := by
        rw [hZsc, Finset.sum_eq_single l]
        · simp
        · intro b _ hb
          simp [hb]
        · intro hl
          exact (hl (Finset.mem_univ l)).elim
      have hRHS_l1 :
          (∑ d : Fin (N - m),
            |∑ a : Fin m, (∑ b : Fin m, Zs a b * H (Sᶜ.orderEmbOfFin hSc d) b) * c a|) =
            l1Norm (intrinsicBasisVec F S hS (S.orderEmbOfFin hS l)) - 1 := by
        rw [← sum_compl_abs_intrinsicBasisVec_eq F S hS hFdet (S.orderEmbOfFin_mem hS l)]
        conv_rhs => rw [← Sᶜ.map_orderEmbOfFin_univ hSc, Finset.sum_map]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hd_mul :
            (∑ a : Fin m, (∑ b : Fin m, Zs a b * H (Sᶜ.orderEmbOfFin hSc d) b) * c a) =
              H (Sᶜ.orderEmbOfFin hSc d) l := by
          calc ∑ a : Fin m, (∑ b : Fin m, Zs a b * H (Sᶜ.orderEmbOfFin hSc d) b) * c a
              = ∑ b : Fin m, H (Sᶜ.orderEmbOfFin hSc d) b * (∑ a : Fin m, Zs a b * c a) := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ ↦ by ring
            _ = ∑ b : Fin m, H (Sᶜ.orderEmbOfFin hSc d) b * (Zsᵀ *ᵥ c) b := rfl
            _ = H (Sᶜ.orderEmbOfFin hSc d) l := by
                rw [hZsc, Finset.sum_eq_single l]
                · simp
                · intro b _ hb
                  simp [hb]
                · intro hl
                  exact (hl (Finset.mem_univ l)).elim
        dsimp only [Function.comp_apply, RelEmbedding.coe_toEmbedding]
        rw [hd_mul]
        dsimp only [H]
        rw [intrinsicBasisMatrix_apply]
      have hkc := hkey c
      rw [hc_l1, hZsc_l1, hRHS_l1] at hkc
      linarith
    have hcoeff_bound (l : Fin m) :
        (‖P‖ - 1) * rowL1Norm Zs⁻¹ l ≤ (‖P‖ - 1) * maxRowL1Norm Zs⁻¹ := by
      rcases subsingleton_or_nontrivial (subspaceOfCols F) with hsub | hnt
      · have hP0 : P = 0 := by
          ext x i
          have hmem : P x ∈ subspaceOfCols F := hPrange x
          have hzero : (⟨P x, hmem⟩ : subspaceOfCols F) = 0 := Subsingleton.elim _ _
          have hval : P x = 0 := congrArg Subtype.val hzero
          rw [hval]
          simp
        have hPmat0 : Pmat = 0 := by
          ext a b
          simp [Pmat, projMatrix_apply, hP0]
        have hZs1 : Zs = 1 := by
          ext a b
          simp [Zs, hPmat0, principalSubmatrix_apply, Matrix.one_apply]
        have hZs_inv1 : Zs⁻¹ = 1 := by
          rw [hZs1]
          exact Matrix.inv_eq_right_inv (Matrix.mul_one _)
        have hrow1 (r : Fin m) : rowL1Norm (1 : Matrix (Fin m) (Fin m) ℝ) r = 1 := by
          rw [rowL1Norm_def, Finset.sum_eq_single r]
          · simp
          · intro b _ hb
            simp [hb.symm]
          · intro hr
            exact (hr (Finset.mem_univ r)).elim
        have hmax1 : maxRowL1Norm (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
          refine le_antisymm ?_
            (hrow1 (⟨0, hm⟩ : Fin m) ▸ rowL1Norm_le_maxRowL1Norm _ (⟨0, hm⟩ : Fin m))
          exact (maxRowL1Norm_le_iff _).mpr ⟨zero_le_one, fun r ↦ (hrow1 r).le⟩
        rw [hZs_inv1, hrow1 l, hmax1]
      · obtain ⟨v, hv_ne⟩ := exists_ne (0 : subspaceOfCols F)
        have hv_pos : 0 < ‖v.1‖ := norm_pos_iff.mpr (fun h0 ↦ hv_ne (Subtype.ext h0))
        have hv_le : ‖v.1‖ ≤ ‖P‖ * ‖v.1‖ := by
          have hvfix := hPfix v.1 v.2
          calc ‖v.1‖ = ‖P v.1‖ := by rw [hvfix]
            _ ≤ ‖P‖ * ‖v.1‖ := P.le_opNorm v.1
        have h1P : 1 ≤ ‖P‖ := (le_mul_iff_one_le_left hv_pos).mp hv_le
        exact mul_le_mul_of_nonneg_left (rowL1Norm_le_maxRowL1Norm Zs⁻¹ l) (sub_nonneg.mpr h1P)
    rw [← maxIntrinsicL1Norm_sub_one_eq_maxRowL1Norm F S hS hm hFdet,
      sub_le_iff_le_add, maxIntrinsicL1Norm_le_iff F S hS hSne]
    intro k hk
    let l := rowIndexPos S hS k hk
    have hl : S.orderEmbOfFin hS l = k := orderEmbOfFin_rowIndexPos S hS k hk
    have hlb := hl_bound l
    have hcb := hcoeff_bound l
    rw [hl] at hlb
    linarith

/-- Minimal-projection form of `Codim_v3.tex`, Lemma 2: when `P` attains the projection
constant `‖P‖ = (NormedSpace.projectionConstant ℝ (subspaceOfCols F)).toReal`,
`max_{k ∈ S} ‖h(S)^k‖₁ - 1 ≤ 1 + (λ(V) - 1) ‖(I - P_S^S)⁻¹‖`. -/
theorem maxIntrinsicL1Norm_sub_one_le_of_minimal_proj {N m : ℕ}
    (F : Matrix (Fin N) (Fin m) ℝ)
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (hPrange : ∀ x, P x ∈ subspaceOfCols F) (hPfix : ∀ v ∈ subspaceOfCols F, P v = v)
    (hPmin : ‖P‖ = (NormedSpace.projectionConstant ℝ (subspaceOfCols F)).toReal)
    (S : Finset (Fin N)) (hS : S.card = m)
    (hFdet : (rowSubmatrix F S hS).det ≠ 0)
    (hPdet : (1 - principalSubmatrix (projMatrix P) S hS).det ≠ 0) :
    maxIntrinsicL1Norm F S hS - 1 ≤
      1 + ((NormedSpace.projectionConstant ℝ (subspaceOfCols F)).toReal - 1) *
        ‖Matrix.piLpCLM ℝ ∞ ∞ (1 - principalSubmatrix (projMatrix P) S hS)⁻¹‖ := by
  rw [← hPmin]
  exact maxIntrinsicL1Norm_sub_one_le_of_proj F P hPrange hPfix S hS hFdet hPdet

/-- Every subspace `V ⊆ ℓ_∞^N` admits a minimal continuous linear projection `P : ℓ_∞^N →L[ℝ] ℓ_∞^N`
onto `V` attaining `‖P‖ = (NormedSpace.projectionConstant ℝ V).toReal`. -/
theorem exists_minimal_proj_onto {N : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) :
    ∃ P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ),
      (∀ x, P x ∈ V) ∧ (∀ v ∈ V, P v = v) ∧
      ‖P‖ = (NormedSpace.projectionConstant ℝ V).toReal := by
  obtain ⟨P, hPidem, hPrange, hPnorm⟩ := V.exists_proj_piLp_top_norm_eq_projectionConstant
  refine ⟨P, fun x ↦ ?_, fun v hv ↦ ?_, hPnorm⟩
  · rw [← hPrange]
    exact ⟨x, rfl⟩
  · rw [← hPrange] at hv
    obtain ⟨x, rfl⟩ := hv
    exact DFunLike.congr_fun hPidem x

end Lemma2

/-! ### 4. Main characterization theorem -/

section MainTheorem

/-- All-dimension `(i) ↔ (ii)` characterization (`Codim_v3.tex`, including
`n = 0`): when `F : Matrix (Fin N) (Fin m) ℝ` has linearly independent columns and `m + n = N`,
`subspaceOfCols F` is isometrically isomorphic to `ℓ_∞^n` if and only if some `m × m` minor `F_S`
is nonsingular and satisfies `‖h(S)^k‖₁ ≤ 2` for all `k ∈ S`. -/
theorem isometricallyIsomorphic_linfty_iff_of_cols {N m n : ℕ} (hN : m + n = N)
    (F : Matrix (Fin N) (Fin m) ℝ) (hli : LinearIndependent ℝ (fun j i ↦ F i j)) :
    Nonempty (subspaceOfCols F ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ)) ↔
      ∃ (S : Finset (Fin N)) (hS : S.card = m),
        (rowSubmatrix F S hS).det ≠ 0 ∧
        ∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ 2 := by
  let V := subspaceOfCols F
  have hcodim : m + Module.finrank ℝ V = N := finrank_subspaceOfCols_add_eq hli
  have hdimV : Module.finrank ℝ V = n := by omega
  constructor
  · rintro ⟨e⟩
    have hlam_le : NormedSpace.projectionConstant ℝ V ≤ 1 := by
      calc NormedSpace.projectionConstant ℝ V
          ≤ ENNReal.ofReal (TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ))) :=
            projectionConstant_le_banachMazurDist V hdimV
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal e.banachMazurDist_le_one
        _ = 1 := ENNReal.ofReal_one
    have hlam_toReal : (NormedSpace.projectionConstant ℝ V).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlam_le)
    obtain ⟨P, hPrange, hPfix, hPnorm⟩ := exists_minimal_proj_onto V
    obtain ⟨S, hS, hFdet, hPdet⟩ :=
      proj_factorization_exists_det_ne_zero F hli P hPrange hPfix
    have hlem2 :=
      maxIntrinsicL1Norm_sub_one_le_of_minimal_proj F P hPrange hPfix hPnorm S hS hFdet hPdet
    have hPsub : (NormedSpace.projectionConstant ℝ V).toReal - 1 ≤ 0 := sub_nonpos.mpr hlam_toReal
    have hprod_le : ((NormedSpace.projectionConstant ℝ V).toReal - 1) *
        ‖Matrix.piLpCLM ℝ ∞ ∞ (1 - principalSubmatrix (projMatrix P) S hS)⁻¹‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hPsub (norm_nonneg _)
    have hmax_le : maxIntrinsicL1Norm F S hS ≤ 2 := by linarith
    refine ⟨S, hS, hFdet, fun k hk ↦ ?_⟩
    exact (maxIntrinsicL1Norm_le_iff_of_nonneg F S hS (by norm_num)).mp hmax_le k hk
  · rintro ⟨S, hS, hFdet, hnorm⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hsubV : Subsingleton V := Module.finrank_zero_iff.mp hdimV
      have hsubN : Subsingleton (PiLp ∞ (fun _ : Fin 0 ↦ ℝ)) := inferInstance
      exact ⟨{
        toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ (add_zero 0).symm
        map_smul' := fun _ _ ↦ (smul_zero _).symm
        left_inv := fun x ↦ Subsingleton.elim _ _
        right_inv := fun y ↦ Subsingleton.elim _ _
        norm_map' := fun x ↦ by
          rw [Subsingleton.elim x 0]
          simp }⟩
    · have hdimV_pos : 0 < Module.finrank ℝ V := by omega
      have hntV : Nontrivial V := Module.finrank_pos_iff.mp hdimV_pos
      have hbm_le : TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ≤ 1 := by
        have hmax_le : maxIntrinsicL1Norm F S hS ≤ 2 :=
          (maxIntrinsicL1Norm_le_iff_of_nonneg F S hS (by norm_num)).mpr hnorm
        have hlem1 := banachMazurDist_le_max_intrinsicL1Norm hN F S hS hFdet
        calc TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ))
            ≤ max 1 (maxIntrinsicL1Norm F S hS - 1) := hlem1
          _ ≤ 1 := max_le le_rfl (by linarith)
      have hdim_n : Module.finrank ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) = n := by
        rw [(PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin n ↦ ℝ)).toLinearEquiv.finrank_eq,
          Module.finrank_fin_fun]
      have hiso : Nonempty (V ≃L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ)) :=
        FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr
          (hdimV.trans hdim_n.symm)
      have hbm_ge : 1 ≤ TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ)) :=
        TauCeti.one_le_banachMazurDist hiso
      exact TauCeti.banachMazurDist_eq_one_iff.mp (le_antisymm hbm_le hbm_ge)

/-- Full 4-way equivalence (`Codim_v3.tex`) for `V = subspaceOfCols F` with
`1 ≤ n` (`[Nontrivial V]`), connecting `(i)` intrinsic basis `ℓ₁` bounds `≤ 2`, `(ii)` isometric
isomorphism with `ℓ_∞^n` and `d(V, ℓ_∞^n) = 1`, and `(iii)` `λ(V) = 1`. -/
theorem isometricallyIsomorphic_linfty_tfae_of_cols {N m n : ℕ} (hN : m + n = N) (hn : 1 ≤ n)
    (F : Matrix (Fin N) (Fin m) ℝ) (hli : LinearIndependent ℝ (fun j i ↦ F i j)) :
    List.TFAE [
      ∃ (S : Finset (Fin N)) (hS : S.card = m),
        (rowSubmatrix F S hS).det ≠ 0 ∧ ∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ 2,
      Nonempty (subspaceOfCols F ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ)),
      TauCeti.banachMazurDist ℝ (subspaceOfCols F) (PiLp ∞ (fun _ : Fin n ↦ ℝ)) = 1,
      NormedSpace.projectionConstant ℝ (subspaceOfCols F) = 1
    ] := by
  let V := subspaceOfCols F
  have hcodim : m + Module.finrank ℝ V = N := finrank_subspaceOfCols_add_eq hli
  have hdimV : Module.finrank ℝ V = n := by omega
  have hdimV_pos : 0 < Module.finrank ℝ V := by omega
  have hntV : Nontrivial V := Module.finrank_pos_iff.mp hdimV_pos
  tfae_have 1 ↔ 2 := (isometricallyIsomorphic_linfty_iff_of_cols hN F hli).symm
  tfae_have 2 ↔ 3 := TauCeti.banachMazurDist_eq_one_iff.symm
  tfae_have 3 → 4 := by
    intro hd
    refine le_antisymm ?_ NormedSpace.one_le_projectionConstant
    calc NormedSpace.projectionConstant ℝ V
        ≤ ENNReal.ofReal (TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ))) :=
          projectionConstant_le_banachMazurDist V hdimV
      _ = 1 := by rw [hd, ENNReal.ofReal_one]
  tfae_have 4 → 1 := by
    intro hlam
    obtain ⟨P, hPrange, hPfix, hPnorm⟩ := exists_minimal_proj_onto V
    obtain ⟨S, hS, hFdet, hPdet⟩ :=
      proj_factorization_exists_det_ne_zero F hli P hPrange hPfix
    have hlem2 :=
      maxIntrinsicL1Norm_sub_one_le_of_minimal_proj F P hPrange hPfix hPnorm S hS hFdet hPdet
    have hlam_real : (NormedSpace.projectionConstant ℝ V).toReal = 1 := by
      rw [hlam, ENNReal.toReal_one]
    rw [hlam_real, sub_self, zero_mul, add_zero] at hlem2
    have hmax_le : maxIntrinsicL1Norm F S hS ≤ 2 := by linarith
    refine ⟨S, hS, hFdet, fun k hk ↦ ?_⟩
    exact (maxIntrinsicL1Norm_le_iff_of_nonneg F S hS (by norm_num)).mp hmax_le k hk
  tfae_finish

/-- Basis-independence equivalence for condition `(i)` of `Codim_v3.tex`, Theorem 1: for an
`m`-codimensional subspace `V ⊆ ℓ_∞^N`, the existence of `S` with `det(F_S) ≠ 0` and
`‖h(S)^k‖₁ ≤ 2` holds for *some* basis matrix `F` of `V^\perp` iff it holds for *every* basis
matrix `F` of `V^\perp`. -/
theorem exists_intrinsic_bound_basis_independent {N m : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hcodim : m + Module.finrank ℝ V = N) :
    (∃ (F : Matrix (Fin N) (Fin m) ℝ),
      LinearIndependent ℝ (fun j i ↦ F i j) ∧
      Submodule.span ℝ (Set.range fun j i ↦ F i j) = orthoComplement V ∧
      ∃ (S : Finset (Fin N)) (hS : S.card = m),
        (rowSubmatrix F S hS).det ≠ 0 ∧ ∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ 2) ↔
    (∀ (F : Matrix (Fin N) (Fin m) ℝ),
      LinearIndependent ℝ (fun j i ↦ F i j) →
      Submodule.span ℝ (Set.range fun j i ↦ F i j) = orthoComplement V →
      ∃ (S : Finset (Fin N)) (hS : S.card = m),
        (rowSubmatrix F S hS).det ≠ 0 ∧ ∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ 2) := by
  constructor
  · rintro ⟨F, hFli, hFspan, S, hS, hFdet, hnorm⟩ G hGli hGspan
    have hspan_eq :
        Submodule.span ℝ (Set.range fun j i ↦ G i j) =
        Submodule.span ℝ (Set.range fun j i ↦ F i j) := hGspan.trans hFspan.symm
    have hG_basis_col : ∀ j : Fin m,
        (fun i ↦ F i j) ∈ Submodule.span ℝ (Set.range fun c i ↦ G i c) := by
      intro j
      rw [hspan_eq]
      exact Submodule.subset_span ⟨j, rfl⟩
    simp_rw [Submodule.mem_span_range_iff_exists_fun] at hG_basis_col
    have hFG_mul : ∃ M : Matrix (Fin m) (Fin m) ℝ, F = G * M := by
      choose c hc using hG_basis_col
      refine ⟨Matrix.of fun r j ↦ c j r, ?_⟩
      ext i j
      rw [Matrix.mul_apply]
      have hij := congrFun (hc j) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hij
      rw [← hij]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    obtain ⟨M, hFM⟩ := hFG_mul
    have hFS_eq : rowSubmatrix F S hS = rowSubmatrix G S hS * M := by
      rw [hFM, rowSubmatrix_mul]
    have hGdet : (rowSubmatrix G S hS).det ≠ 0 := by
      intro h0
      rw [hFS_eq, Matrix.det_mul, h0, zero_mul] at hFdet
      exact hFdet rfl
    refine ⟨S, hS, hGdet, fun k hk ↦ ?_⟩
    rw [intrinsicBasisVec_basis_independent G F S hS hGdet hFdet hspan_eq k]
    exact hnorm k hk
  · intro hall
    obtain ⟨F, hFli, hFspan, -⟩ := exists_basisMatrix_of_finrank_add_eq V hcodim
    exact ⟨F, hFli, hFspan, hall F hFli hFspan⟩

/-- All-dimension `(i) ↔ (ii)` characterization (`Codim_v3.tex`, Theorem 1, including `n = 0`)
for any `m`-codimensional subspace `V ⊆ ℓ_∞^N` (`m + dim V = N`). -/
theorem isometricallyIsomorphic_linfty_iff {N m n : ℕ} (hN : m + n = N)
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hcodim : m + Module.finrank ℝ V = N) :
    Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ)) ↔
      ∃ (F : Matrix (Fin N) (Fin m) ℝ),
        LinearIndependent ℝ (fun j i ↦ F i j) ∧
        Submodule.span ℝ (Set.range fun j i ↦ F i j) = orthoComplement V ∧
        ∃ (S : Finset (Fin N)) (hS : S.card = m),
          (rowSubmatrix F S hS).det ≠ 0 ∧ ∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ 2 := by
  obtain ⟨F, hFli, hFspan, hFV⟩ := exists_basisMatrix_of_finrank_add_eq V hcodim
  have hiff := isometricallyIsomorphic_linfty_iff_of_cols hN F hFli
  rw [hFV] at hiff
  refine hiff.trans ⟨fun h ↦ ⟨F, hFli, hFspan, h⟩, fun h ↦ ?_⟩
  exact (exists_intrinsic_bound_basis_independent V hcodim).mp h F hFli hFspan

/-- Main theorem (`Codim_v3.tex`, Theorem 1): given an `m`-codimensional subspace
`V ⊆ ℓ_∞^N` (`m + dim V = N`, `n = N - m ≥ 1`), the following are equivalent:
(i) for a basis matrix `F` of `V^\perp`, there exists `S` of size `m` with `det(F_S) ≠ 0` and
`‖h(S)^k‖₁ ≤ 2` for all `k ∈ S`;
(ii) `V` is isometrically isomorphic to `ℓ_∞^n` (equivalently `d(V, ℓ_∞^n) = 1`);
(iii) the projection constant of `V` equals `1`. -/
theorem isometricallyIsomorphic_linfty_tfae {N m n : ℕ} (hN : m + n = N) (hn : 1 ≤ n)
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hcodim : m + Module.finrank ℝ V = N) :
    List.TFAE [
      ∃ (F : Matrix (Fin N) (Fin m) ℝ),
        LinearIndependent ℝ (fun j i ↦ F i j) ∧
        Submodule.span ℝ (Set.range fun j i ↦ F i j) = orthoComplement V ∧
        ∃ (S : Finset (Fin N)) (hS : S.card = m),
          (rowSubmatrix F S hS).det ≠ 0 ∧ ∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ 2,
      Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ)),
      TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ)) = 1,
      NormedSpace.projectionConstant ℝ V = 1
    ] := by
  obtain ⟨F, hFli, hFspan, hFV⟩ := exists_basisMatrix_of_finrank_add_eq V hcodim
  have hbase := isometricallyIsomorphic_linfty_tfae_of_cols hN hn F hFli
  rw [hFV] at hbase
  have h1_iff :
      (∃ (G : Matrix (Fin N) (Fin m) ℝ),
        LinearIndependent ℝ (fun j i ↦ G i j) ∧
        Submodule.span ℝ (Set.range fun j i ↦ G i j) = orthoComplement V ∧
        ∃ (S : Finset (Fin N)) (hS : S.card = m),
          (rowSubmatrix G S hS).det ≠ 0 ∧ ∀ k ∈ S, l1Norm (intrinsicBasisVec G S hS k) ≤ 2) ↔
      ∃ (S : Finset (Fin N)) (hS : S.card = m),
        (rowSubmatrix F S hS).det ≠ 0 ∧ ∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ 2 := by
    constructor
    · intro h
      exact (exists_intrinsic_bound_basis_independent V hcodim).mp h F hFli hFspan
    · intro h
      exact ⟨F, hFli, hFspan, h⟩
  tfae_have 1 ↔ 2 := h1_iff.trans (hbase.out 1 2)
  tfae_have 2 ↔ 3 := hbase.out 2 3
  tfae_have 3 ↔ 4 := hbase.out 3 4
  tfae_finish

/-- Unconditional equivalence of `λ(V) = 1` and `d(V, ℓ_∞^n) = 1` for every subspace
`V ⊆ ℓ_∞^N` (`Codim_v3.tex`, line 418), including `V = {0}` (where both constants vanish). -/
theorem projectionConstant_eq_one_iff_banachMazurDist_eq_one {N : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) :
    NormedSpace.projectionConstant ℝ V = 1 ↔
      TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)) = 1 := by
  by_cases hnt : Nontrivial V
  · have hdim_le : Module.finrank ℝ V ≤ N := by
      have := finrank_orthoComplement_add_finrank V
      omega
    have hn : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
    have hbase := isometricallyIsomorphic_linfty_tfae
      (N := N) (m := N - Module.finrank ℝ V) (n := Module.finrank ℝ V)
      (by omega) hn V (by omega)
    exact (hbase.out 3 4).symm
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hlam0 : NormedSpace.projectionConstant ℝ V = 0 :=
      NormedSpace.projectionConstant_subsingleton (𝕜 := ℝ) (E := V)
    have hdim0 : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
    have hsub0 : Subsingleton (PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)) := by
      rw [hdim0]
      infer_instance
    let T : V ≃L[ℝ] PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ) :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ (add_zero 0).symm
        map_smul' := fun _ _ ↦ (smul_zero _).symm
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    have hT0 : (T : V →L[ℝ] PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)) = 0 := by
      ext v
      simp [Subsingleton.elim v 0]
    have hbm_le0 :
        TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)) ≤ 0 := by
      calc TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ))
          ≤ ‖(T : V →L[ℝ] PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ))‖ *
              ‖(T.symm : PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ) →L[ℝ] V)‖ :=
            TauCeti.banachMazurDist_le T
        _ = 0 := by rw [hT0, norm_zero, zero_mul]
    have hbm0 :
        TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)) = 0 :=
      le_antisymm hbm_le0 TauCeti.banachMazurDist_nonneg
    rw [hlam0, hbm0]
    simp

end MainTheorem

end Papers.arxiv_2509_16807
