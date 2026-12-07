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

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchExpectation
public import Papers.arxiv_2508_21022.CompactSVD
public import Papers.arxiv_2508_21022.SVSExpectation

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# SVS Sketch-Rate Bounds, Loewner Dominance, and Tail-Sum Lower Bounds

This module formalizes the characterization of the sketch rate `sketchRate` under squared volume
sampling (Lemma F.3), the Loewner comparison between `Jᵀ * J` and `(sngPrecond ...).pinv`, and
the zero-regularization full-column-rank block-ratio and tail-sum
sketch-rate lower bounds (Appendix B) for `arXiv:2508.21022v3` under standard Lean axioms.

## Main declarations

1. **Expected projector kernel, sketch rate, and Loewner dominance**:
   `expectedProj_svsPMF_mulVec_eq_zero_iff`, `ker_expectedProj_svsPMF_eq`,
   `sketchRate_svsPMF_le_diag`, `posSemidef_diagonal_sub_sketchRate_svsPMF`,
   `sketchRate_svsPMF_pos_of_ne_zero`, `le_sketchRate_svsPMF_of_le_diag`,
   `pinv_sngPrecond_svsPMF_eq_posSemidefRpow_mul_pinv_expectedProj`,
   `posSemidef_transpose_mul_self_sub_sketchRate_smul_pinv_sngPrecond`,
   `sketchRate_mul_matSeminormSq_pinv_sngPrecond_le`.
2. **Zero-regularization full-column-rank lower bounds**:
   `svsPartition_zero_pos_of_rank_eq`, `sketchRate_svsPMF_zero_ge_block_ratio`,
   `sketchRate_svsPMF_zero_ge_tail_sum`.

## Source correspondence

- `arXiv:2508.21022v3`, Section 5 and Appendix E:
  `pinv_sngPrecond_svsPMF_eq_posSemidefRpow_mul_pinv_expectedProj`,
  `posSemidef_transpose_mul_self_sub_sketchRate_smul_pinv_sngPrecond`,
  `sketchRate_mul_matSeminormSq_pinv_sngPrecond_le`.
- `arXiv:2508.21022v3`, Appendix B:
  `svsPartition_zero_pos_of_rank_eq`, `sketchRate_svsPMF_zero_ge_block_ratio`,
  `sketchRate_svsPMF_zero_ge_tail_sum`.
- `arXiv:2508.21022v3`, Appendix F, Lemma F.3:
  `expectedProj_svsPMF_mulVec_eq_zero_iff`, `ker_expectedProj_svsPMF_eq`,
  `sketchRate_svsPMF_le_diag`, `le_sketchRate_svsPMF_of_le_diag`.
-/

public section

namespace Papers.arxiv_2508_21022

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Expected Projector Sketch Rate and Loewner Dominance -/

/-- Under squared volume sampling with `1 ≤ k` and `0 ≤ lam`, `expectedProj` has the same null
vectors as `J`: `(expectedProj (svsPMF J k lam hlam hpart) J lam) *ᵥ v = 0 ↔ J *ᵥ v = 0`. -/
theorem expectedProj_svsPMF_mulVec_eq_zero_iff {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam)
    (v : Fin n → ℝ) :
    expectedProj (svsPMF J k lam hlam hpart) J lam *ᵥ v = 0 ↔ J *ᵥ v = 0 := by
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  let Λ : Fin J.rank → ℝ := fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i
  have hP : expectedProj (svsPMF J k lam hlam hpart) J lam = D.V * Matrix.diagonal Λ * D.Vᵀ :=
    expectedProj_svsPMF_eq_compactSVD hD hk1 hlam hpart
  have hU : D.Uᵀ * D.U = 1 := hD.U_transpose_mul_U
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  have hΛ_ne : ∀ i : Fin J.rank, Λ i ≠ 0 := fun i ↦
    mul_ne_zero (pow_ne_zero 2 (hD.s_pos i).ne') (svsCompactDiagEntry_pos hk1 hlam hpart i).ne'
  have hs_ne : ∀ i : Fin J.rank, D.s i ≠ 0 := fun i ↦ (hD.s_pos i).ne'
  have hP_iff : expectedProj (svsPMF J k lam hlam hpart) J lam *ᵥ v = 0 ↔ D.Vᵀ *ᵥ v = 0 := by
    rw [hP]
    constructor
    · intro hv
      have hleft : (Matrix.diagonal (fun i ↦ (Λ i)⁻¹) * D.Vᵀ) *ᵥ
          ((D.V * Matrix.diagonal Λ * D.Vᵀ) *ᵥ v) = 0 := by
        rw [hv, Matrix.mulVec_zero]
      have hsimp : Matrix.diagonal (fun i ↦ (Λ i)⁻¹) * D.Vᵀ *
          (D.V * Matrix.diagonal Λ * D.Vᵀ) = D.Vᵀ := by
        calc Matrix.diagonal (fun i ↦ (Λ i)⁻¹) * D.Vᵀ * (D.V * Matrix.diagonal Λ * D.Vᵀ)
            = Matrix.diagonal (fun i ↦ (Λ i)⁻¹) * (D.Vᵀ * D.V) *
                Matrix.diagonal Λ * D.Vᵀ := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun i ↦ (Λ i)⁻¹) * Matrix.diagonal Λ) * D.Vᵀ := by
                rw [hV, Matrix.mul_one]
          _ = D.Vᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                have h1 : (fun i ↦ (Λ i)⁻¹ * Λ i) = fun _ ↦ (1 : ℝ) :=
                  funext fun i ↦ inv_mul_cancel₀ (hΛ_ne i)
                rw [h1, Matrix.diagonal_one, Matrix.one_mul]
      rwa [Matrix.mulVec_mulVec, hsimp] at hleft
    · intro hv
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hJ_iff : J *ᵥ v = 0 ↔ D.Vᵀ *ᵥ v = 0 := by
    conv_lhs => rw [hD.eq_eval, Matrix.CompactSVD.eval_def]
    constructor
    · intro hv
      have hleft : (Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ) *ᵥ
          ((D.U * Matrix.diagonal D.s * D.Vᵀ) *ᵥ v) = 0 := by
        rw [hv, Matrix.mulVec_zero]
      have hsimp : Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ *
          (D.U * Matrix.diagonal D.s * D.Vᵀ) = D.Vᵀ := by
        calc Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ)
            = Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * (D.Uᵀ * D.U) *
                Matrix.diagonal D.s * D.Vᵀ := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * Matrix.diagonal D.s) * D.Vᵀ := by
                rw [hU, Matrix.mul_one]
          _ = D.Vᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                have h1 : (fun i ↦ (D.s i)⁻¹ * D.s i) = fun _ ↦ (1 : ℝ) :=
                  funext fun i ↦ inv_mul_cancel₀ (hs_ne i)
                rw [h1, Matrix.diagonal_one, Matrix.one_mul]
      rwa [Matrix.mulVec_mulVec, hsimp] at hleft
    · intro hv
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  exact hP_iff.trans hJ_iff.symm

/-- Kernel identity `ker(P̄) = ker(J)` for the expected projector under squared volume sampling
for any `1 ≤ k`, `0 ≤ lam`, and `0 < svsPartition J k lam`. -/
theorem ker_expectedProj_svsPMF_eq {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    LinearMap.ker (expectedProj (svsPMF J k lam hlam hpart) J lam).toEuclideanLin =
      LinearMap.ker J.toEuclideanLin := by
  ext v
  simp only [LinearMap.mem_ker]
  have hiff := expectedProj_svsPMF_mulVec_eq_zero_iff hk1 hlam hpart v.ofLp
  constructor
  · intro hv
    apply WithLp.ofLp_injective 2
    exact hiff.mp (congrArg (WithLp.ofLp (p := 2)) hv)
  · intro hv
    apply WithLp.ofLp_injective 2
    exact hiff.mpr (congrArg (WithLp.ofLp (p := 2)) hv)

private lemma mem_orthogonal_ker_expectedProj_iff {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n J.rank} (hD : IsRankCompactSVD D J) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ (LinearMap.ker (expectedProj (svsPMF J k lam hlam hpart) J lam).toEuclideanLin)ᗮ ↔
      v ∈ LinearMap.range D.V.toEuclideanLin := by
  let P := expectedProj (svsPMF J k lam hlam hpart) J lam
  let Λ : Fin J.rank → ℝ := fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i
  have hP : P = D.V * Matrix.diagonal Λ * D.Vᵀ :=
    expectedProj_svsPMF_eq_compactSVD hD hk1 hlam hpart
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  have hΛ_ne : ∀ i : Fin J.rank, Λ i ≠ 0 := fun i ↦
    mul_ne_zero (pow_ne_zero 2 (hD.s_pos i).ne') (svsCompactDiagEntry_pos hk1 hlam hpart i).ne'
  have hker : ∀ u : EuclideanSpace ℝ (Fin n),
      u ∈ LinearMap.ker P.toEuclideanLin ↔ D.Vᵀ.toEuclideanLin u = 0 := by
    intro u
    rw [LinearMap.mem_ker, hP]
    constructor
    · intro hu
      have hleft : (Matrix.diagonal (fun i ↦ (Λ i)⁻¹) * D.Vᵀ *
          (D.V * Matrix.diagonal Λ * D.Vᵀ)).toEuclideanLin u = 0 := by
        rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hu, map_zero]
      have hsimp : Matrix.diagonal (fun i ↦ (Λ i)⁻¹) * D.Vᵀ *
          (D.V * Matrix.diagonal Λ * D.Vᵀ) = D.Vᵀ := by
        calc Matrix.diagonal (fun i ↦ (Λ i)⁻¹) * D.Vᵀ * (D.V * Matrix.diagonal Λ * D.Vᵀ)
            = Matrix.diagonal (fun i ↦ (Λ i)⁻¹) * (D.Vᵀ * D.V) *
                Matrix.diagonal Λ * D.Vᵀ := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun i ↦ (Λ i)⁻¹) * Matrix.diagonal Λ) * D.Vᵀ := by
                rw [hV, Matrix.mul_one]
          _ = D.Vᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                have h1 : (fun i ↦ (Λ i)⁻¹ * Λ i) = fun _ ↦ (1 : ℝ) :=
                  funext fun i ↦ inv_mul_cancel₀ (hΛ_ne i)
                rw [h1, Matrix.diagonal_one, Matrix.one_mul]
      rwa [hsimp] at hleft
    · intro hu
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hu, map_zero]
  constructor
  · intro hv
    let w : EuclideanSpace ℝ (Fin n) := v - (D.V * D.Vᵀ).toEuclideanLin v
    have hw_ker : w ∈ LinearMap.ker P.toEuclideanLin := by
      rw [hker]
      simp only [w, map_sub, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc,
        hV, Matrix.one_mul, sub_self]
    have h1 : ⟪w, v⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hv w hw_ker
    have h2 : ⟪w, (D.V * D.Vᵀ).toEuclideanLin v⟫_ℝ = 0 := by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← inner_toEuclideanLin_transpose_left D.V,
        (hker w).mp hw_ker, inner_zero_left]
    have hw0 : w = 0 := by
      have hww : ⟪w, w⟫_ℝ = 0 := by
        calc ⟪w, w⟫_ℝ = ⟪w, v⟫_ℝ - ⟪w, (D.V * D.Vᵀ).toEuclideanLin v⟫_ℝ := by
                conv_lhs => rhs; dsimp only [w]
                exact inner_sub_right _ _ _
          _ = 0 := by rw [h1, h2, sub_zero]
      exact inner_self_eq_zero.mp hww
    have hv_eq : v = D.V.toEuclideanLin (D.Vᵀ.toEuclideanLin v) := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      exact sub_eq_zero.mp hw0
    exact ⟨D.Vᵀ.toEuclideanLin v, hv_eq.symm⟩
  · rintro ⟨z, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← inner_toEuclideanLin_transpose_left D.V, (hker u).mp hu, inner_zero_left]

/-- Each diagonal entry `D.s i ^ 2 * svsCompactDiagEntry J lam k i` of `expectedProj` is bounded
below by `sketchRate`. -/
theorem sketchRate_svsPMF_le_diag {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n J.rank} (hD : IsRankCompactSVD D J) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) (i : Fin J.rank) :
    sketchRate (svsPMF J k lam hlam hpart) J lam ≤
      D.s i ^ 2 * svsCompactDiagEntry J lam k i := by
  let P := expectedProj (svsPMF J k lam hlam hpart) J lam
  let Λ : Fin J.rank → ℝ := fun r ↦ D.s r ^ 2 * svsCompactDiagEntry J lam k r
  have hP : P = D.V * Matrix.diagonal Λ * D.Vᵀ :=
    expectedProj_svsPMF_eq_compactSVD hD hk1 hlam hpart
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  let e_i : EuclideanSpace ℝ (Fin J.rank) := EuclideanSpace.single i (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin n) := D.V.toEuclideanLin e_i
  have hv_orth : v ∈ (LinearMap.ker P.toEuclideanLin)ᗮ :=
    (mem_orthogonal_ker_expectedProj_iff hD hk1 hlam hpart v).mpr ⟨e_i, rfl⟩
  have hnorm_V : ∀ z : EuclideanSpace ℝ (Fin J.rank), ‖D.V.toEuclideanLin z‖ = ‖z‖ := by
    intro z
    have hsq : ‖D.V.toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← inner_toEuclideanLin_transpose_left, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        hV, Matrix.toLpLin_one, LinearMap.id_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hv_norm : ‖v‖ = 1 := by
    rw [hnorm_V e_i, PiLp.norm_single, norm_one]
  have hPv : P.toEuclideanLin v = Λ i • v := by
    dsimp only [v]
    rw [hP, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    have hsimp : (D.V * Matrix.diagonal Λ * D.Vᵀ) * D.V = D.V * Matrix.diagonal Λ := by
      calc D.V * Matrix.diagonal Λ * D.Vᵀ * D.V
          = D.V * Matrix.diagonal Λ * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
        _ = D.V * Matrix.diagonal Λ := by rw [hV, Matrix.mul_one]
    rw [hsimp, Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← map_smul]
    congr 1
    apply WithLp.ofLp_injective 2
    ext r
    change (Matrix.diagonal Λ *ᵥ e_i.ofLp) r = (Λ i • e_i).ofLp r
    rw [Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp only [e_i, PiLp.single_apply]
    by_cases hri : r = i
    · subst hri; simp
    · simp [hri]
  have hΛ_pos : 0 < Λ i :=
    mul_pos (pow_pos (hD.s_pos i) 2) (svsCompactDiagEntry_pos hk1 hlam hpart i)
  have hbound := Matrix.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker P hv_orth
  rw [hv_norm, mul_one, hPv, norm_smul, Real.norm_eq_abs, abs_of_pos hΛ_pos, hv_norm, mul_one,
    ← sketchRate_def] at hbound
  exact hbound

/-- Loewner inequality `diagonal (D.s ^ 2 * d) - sketchRate • 1 ≽ 0` for the compact eigenvalue
factor of `expectedProj`. -/
theorem posSemidef_diagonal_sub_sketchRate_svsPMF {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n J.rank} (hD : IsRankCompactSVD D J) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    Matrix.PosSemidef (Matrix.diagonal (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) -
      sketchRate (svsPMF J k lam hlam hpart) J lam •
        (1 : Matrix (Fin J.rank) (Fin J.rank) ℝ)) := by
  have hrew : Matrix.diagonal (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) -
      sketchRate (svsPMF J k lam hlam hpart) J lam • (1 : Matrix (Fin J.rank) (Fin J.rank) ℝ) =
      (1 : Matrix (Fin J.rank) (Fin J.rank) ℝ) *
        Matrix.diagonal (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i -
          sketchRate (svsPMF J k lam hlam hpart) J lam) *
        (1 : Matrix (Fin J.rank) (Fin J.rank) ℝ)ᵀ := by
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [hrew]
  exact posSemidef_orthCols_diagonal 1 fun i ↦
    sub_nonneg.mpr (sketchRate_svsPMF_le_diag hD hk1 hlam hpart i)

private lemma expectedProj_svsPMF_ne_zero_of_ne_zero {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : J ≠ 0) (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    expectedProj (svsPMF J k lam hlam hpart) J lam ≠ 0 := by
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hrank_pos : 0 < J.rank := by
    by_contra hr0
    have hz : J.rank = 0 := Nat.eq_zero_of_not_pos hr0
    apply hJ
    conv_lhs => rw [hD.eq_eval]
    ext a b
    rw [Matrix.CompactSVD.eval_apply]
    exact Finset.sum_eq_zero fun r _ ↦ Fin.elim0 (hz ▸ r)
  let i₀ : Fin J.rank := ⟨0, hrank_pos⟩
  let v : EuclideanSpace ℝ (Fin n) := D.V.toEuclideanLin (EuclideanSpace.single i₀ (1 : ℝ))
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  intro hP0
  have hv0 : ((expectedProj (svsPMF J k lam hlam hpart) J lam).toEuclideanLin v) = 0 := by
    rw [hP0, map_zero, LinearMap.zero_apply]
  have hVTVv : D.Vᵀ.toEuclideanLin ((expectedProj (svsPMF J k lam hlam hpart) J lam).toEuclideanLin
      v) = (D.s i₀ ^ 2 * svsCompactDiagEntry J lam k i₀) • EuclideanSpace.single i₀ (1 : ℝ) := by
    dsimp only [v]
    rw [expectedProj_svsPMF_eq_compactSVD hD hk1 hlam hpart, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same]
    have hsimp : D.Vᵀ * ((D.V * Matrix.diagonal
        (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) * D.Vᵀ) * D.V) =
        Matrix.diagonal (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) := by
      calc D.Vᵀ * ((D.V * Matrix.diagonal
            (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) * D.Vᵀ) * D.V)
          = (D.Vᵀ * D.V) * Matrix.diagonal
              (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) * (D.Vᵀ * D.V) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) := by
              rw [hV, Matrix.one_mul, Matrix.mul_one]
    dsimp only [D] at hsimp ⊢
    simp only [Matrix.mul_assoc] at hsimp ⊢
    rw [hsimp]
    apply WithLp.ofLp_injective 2
    ext r
    change (Matrix.diagonal (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) *ᵥ
      (EuclideanSpace.single i₀ (1 : ℝ)).ofLp) r = _
    rw [Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    by_cases hri : r = i₀
    · subst hri; dsimp only [D]
    · simp [hri]
  rw [hv0, map_zero] at hVTVv
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin J.rank) ↦ u.ofLp i₀) hVTVv
  simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    PiLp.single_apply] at hcoord
  simp only [↓reduceIte, mul_one] at hcoord
  have hpos := mul_pos (pow_pos (hD.s_pos i₀) 2) (svsCompactDiagEntry_pos hk1 hlam hpart i₀)
  linarith

/-- Strict positivity of `sketchRate` under `svsPMF` whenever `J ≠ 0`. -/
theorem sketchRate_svsPMF_pos_of_ne_zero {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : J ≠ 0) (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    0 < sketchRate (svsPMF J k lam hlam hpart) J lam := by
  rw [sketchRate_def, Matrix.minPosSingularValue_pos_iff]
  exact expectedProj_svsPMF_ne_zero_of_ne_zero hJ hk1 hlam hpart

/-- Any nonnegative lower bound `c` on all compact eigenvalues
`D.s i ^ 2 * svsCompactDiagEntry J lam k i` bounds `sketchRate` below when `J ≠ 0`. -/
theorem le_sketchRate_svsPMF_of_le_diag {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n J.rank} (hD : IsRankCompactSVD D J) (hJ : J ≠ 0)
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ i : Fin J.rank, c ≤ D.s i ^ 2 * svsCompactDiagEntry J lam k i) :
    c ≤ sketchRate (svsPMF J k lam hlam hpart) J lam := by
  let P := expectedProj (svsPMF J k lam hlam hpart) J lam
  let Λ : Fin J.rank → ℝ := fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i
  have hP_ne : P ≠ 0 := expectedProj_svsPMF_ne_zero_of_ne_zero hJ hk1 hlam hpart
  obtain ⟨v, hv_unit, hv_orth, hv_eq⟩ :=
    Matrix.exists_unit_mem_orthogonal_ker_norm_eq_minPosSingularValue hP_ne
  obtain ⟨z, rfl⟩ := (mem_orthogonal_ker_expectedProj_iff hD hk1 hlam hpart v).mp hv_orth
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  have hnorm_V : ∀ w : EuclideanSpace ℝ (Fin J.rank), ‖D.V.toEuclideanLin w‖ = ‖w‖ := by
    intro w
    have hsq : ‖D.V.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← inner_toEuclideanLin_transpose_left, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        hV, Matrix.toLpLin_one, LinearMap.id_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hz_unit : ‖z‖ = 1 := by rwa [hnorm_V z] at hv_unit
  have hPz : P.toEuclideanLin (D.V.toEuclideanLin z) =
      D.V.toEuclideanLin ((Matrix.diagonal Λ).toEuclideanLin z) := by
    dsimp only [P]
    rw [expectedProj_svsPMF_eq_compactSVD hD hk1 hlam hpart, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same]
    have hsimp : (D.V * Matrix.diagonal Λ * D.Vᵀ) * D.V = D.V * Matrix.diagonal Λ := by
      calc D.V * Matrix.diagonal Λ * D.Vᵀ * D.V
          = D.V * Matrix.diagonal Λ * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
        _ = D.V * Matrix.diagonal Λ := by rw [hV, Matrix.mul_one]
    rw [hsimp, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hsq_ge : c ^ 2 ≤ ‖P.toEuclideanLin (D.V.toEuclideanLin z)‖ ^ 2 := by
    rw [hPz, hnorm_V, EuclideanSpace.norm_sq_eq]
    calc c ^ 2 = c ^ 2 * ‖z‖ ^ 2 := by rw [hz_unit, one_pow, mul_one]
      _ = ∑ i : Fin J.rank, c ^ 2 * ‖z.ofLp i‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      _ ≤ ∑ i : Fin J.rank, (Λ i) ^ 2 * ‖z.ofLp i‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 (hc i) 2) (sq_nonneg _)
      _ = ∑ i : Fin J.rank, ‖((Matrix.diagonal Λ).toEuclideanLin z).ofLp i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change (Λ i) ^ 2 * ‖z.ofLp i‖ ^ 2 = ‖(Matrix.diagonal Λ *ᵥ z.ofLp) i‖ ^ 2
            rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
              mul_pow]
            dsimp only [Λ]
            ring
  rw [sketchRate_def, ← hv_eq]
  exact (sq_le_sq₀ hc0 (norm_nonneg _)).mp hsq_ge

/-- Pseudoinverse factorization
`(sngPrecond ...).pinv = (Jᵀ * J)^{1/2} * (expectedProj ...).pinv * (Jᵀ * J)^{1/2}` under
`svsPMF` for any `0 ≤ lam`. -/
theorem pinv_sngPrecond_svsPMF_eq_posSemidefRpow_mul_pinv_expectedProj {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) :
    (sngPrecond (svsPMF J k lam hlam hpart) J lam).pinv =
      Matrix.posSemidefRpow (1 / 2) (Jᵀ * J) *
        (expectedProj (svsPMF J k lam hlam hpart) J lam).pinv *
        Matrix.posSemidefRpow (1 / 2) (Jᵀ * J) := by
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  have hpinvP : (expectedProj (svsPMF J k lam hlam hpart) J lam).pinv =
      D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2 * svsCompactDiagEntry J lam k i)⁻¹) * D.Vᵀ := by
    rw [expectedProj_svsPMF_eq_compactSVD hD hk1 hlam hpart]
    exact pinv_orthCols_diagonal hV fun i ↦
      mul_ne_zero (pow_ne_zero 2 (hD.s_pos i).ne') (svsCompactDiagEntry_pos hk1 hlam hpart i).ne'
  rw [pinv_sngPrecond_svsPMF_eq_compactSVD hD hk1 hlam hpart,
    hD.posSemidefRpow_half_transpose_mul_self, hpinvP]
  symm
  calc (D.V * Matrix.diagonal D.s * D.Vᵀ) *
        (D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2 * svsCompactDiagEntry J lam k i)⁻¹) * D.Vᵀ) *
        (D.V * Matrix.diagonal D.s * D.Vᵀ)
      = D.V * Matrix.diagonal D.s * (D.Vᵀ * D.V) *
          Matrix.diagonal (fun i ↦ (D.s i ^ 2 * svsCompactDiagEntry J lam k i)⁻¹) *
          (D.Vᵀ * D.V) * Matrix.diagonal D.s * D.Vᵀ := by simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s *
          Matrix.diagonal (fun i ↦ (D.s i ^ 2 * svsCompactDiagEntry J lam k i)⁻¹) *
          Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hV, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ (svsCompactDiagEntry J lam k i)⁻¹) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          have hfn : (fun i ↦ D.s i * (D.s i ^ 2 * svsCompactDiagEntry J lam k i)⁻¹ * D.s i) =
              fun i ↦ (svsCompactDiagEntry J lam k i)⁻¹ := funext fun i ↦ by
            have hs_ne : D.s i ≠ 0 := (hD.s_pos i).ne'
            have hd_ne : svsCompactDiagEntry J lam k i ≠ 0 :=
              (svsCompactDiagEntry_pos hk1 hlam hpart i).ne'
            field_simp [hs_ne, hd_ne]
          rw [hfn]

/-- Loewner dominance `Jᵀ * J - sketchRate • (sngPrecond ...).pinv ≽ 0` under `svsPMF`. -/
theorem posSemidef_transpose_mul_self_sub_sketchRate_smul_pinv_sngPrecond {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) :
    (Jᵀ * J - sketchRate (svsPMF J k lam hlam hpart) J lam •
      (sngPrecond (svsPMF J k lam hlam hpart) J lam).pinv).PosSemidef := by
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  let α := sketchRate (svsPMF J k lam hlam hpart) J lam
  have hrew : Jᵀ * J - α • (sngPrecond (svsPMF J k lam hlam hpart) J lam).pinv =
      D.V * Matrix.diagonal
        (fun i ↦ D.s i ^ 2 - α * (svsCompactDiagEntry J lam k i)⁻¹) * D.Vᵀ := by
    rw [hD.transpose_mul_self, pinv_sngPrecond_svsPMF_eq_compactSVD hD hk1 hlam hpart]
    ext a b
    dsimp only [D]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> ring
  rw [hrew]
  refine posSemidef_orthCols_diagonal D.V fun i ↦ sub_nonneg.mpr ?_
  have hd_pos := svsCompactDiagEntry_pos hk1 hlam hpart i
  have hle := sketchRate_svsPMF_le_diag hD hk1 hlam hpart i
  calc α * (svsCompactDiagEntry J lam k i)⁻¹
      ≤ (D.s i ^ 2 * svsCompactDiagEntry J lam k i) * (svsCompactDiagEntry J lam k i)⁻¹ :=
        mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hd_pos.le)
    _ = D.s i ^ 2 := mul_inv_cancel_right₀ hd_pos.ne' _

/-- Quadratic-form comparison `sketchRate * matSeminormSq (sngPrecond ...).pinv x ≤
matSeminormSq (Jᵀ * J) x` for all `x` under `svsPMF`. -/
theorem sketchRate_mul_matSeminormSq_pinv_sngPrecond_le {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) (x : EuclideanSpace ℝ (Fin n)) :
    sketchRate (svsPMF J k lam hlam hpart) J lam *
        matSeminormSq (sngPrecond (svsPMF J k lam hlam hpart) J lam).pinv x ≤
      matSeminormSq (Jᵀ * J) x := by
  have hpsd := posSemidef_transpose_mul_self_sub_sketchRate_smul_pinv_sngPrecond hk1 hlam hpart
  have hq := matSeminormSq_nonneg hpsd x
  rw [matSeminormSq_def, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    inner_sub_right, real_inner_smul_right, ← matSeminormSq_def, ← matSeminormSq_def] at hq
  linarith

/-! ### 2. Zero-Regularization Full-Column-Rank Sketch-Rate Lower Bounds -/

private lemma esymm_add_zeros {s z : Multiset ℝ} (hz : ∀ t ∈ z, t = 0) (r : ℕ) :
    (s + z).esymm r = s.esymm r := by
  induction z using Multiset.induction_on generalizing r with
  | empty => simp
  | cons a z ih =>
    have ha0 : a = 0 := hz a (Multiset.mem_cons_self a z)
    subst ha0
    rw [Multiset.add_cons]
    rcases r with _ | r'
    · simp
    · rw [Multiset.esymm_cons_zero]
      exact ih (fun t ht ↦ hz t (Multiset.mem_cons_of_mem ht)) (r' + 1)

private lemma esymm_svsOrderedEigenvalues_zero_eq_of_rank_eq {m n : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hrank : J.rank = n) (r : ℕ) :
    (Finset.univ.val.map (svsOrderedEigenvalues J 0)).esymm r =
      ((Finset.univ : Finset (Fin n)).val.map
        (fun i : Fin n ↦ J.toEuclideanLin.singularValues i.1 ^ 2)).esymm r := by
  have hnm : n ≤ m := hrank ▸ J.rank_le_height
  let emb : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let A : Finset (Fin m) := Finset.univ.map emb
  let B : Finset (Fin m) := Finset.univ \ A
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hval : (Finset.univ : Finset (Fin m)).val = A.val + B.val := by
    rw [← hunion, ← Finset.disjUnion_eq_union A B hdisj]
    rfl
  have hAmap : A.val.map (svsOrderedEigenvalues J 0) =
      (Finset.univ : Finset (Fin n)).val.map
        (fun i : Fin n ↦ J.toEuclideanLin.singularValues i.1 ^ 2) := by
    simp only [A, Finset.map_val, Multiset.map_map]
    congr 1
    funext i
    dsimp only [Function.comp_def, emb]
    rw [svsOrderedEigenvalues_eq_singularValues_sq_add, add_zero]
    rfl
  have hBzero : ∀ t ∈ B.val.map (svsOrderedEigenvalues J 0), t = 0 := by
    intro t ht
    rcases Multiset.mem_map.mp ht with ⟨j, hj, rfl⟩
    have hjB : j ∈ B := Finset.mem_def.mpr hj
    have hj_not : j ∉ A := (Finset.mem_sdiff.mp hjB).2
    have hge : n ≤ j.1 := by
      by_contra hlt
      push Not at hlt
      exact hj_not (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [svsOrderedEigenvalues_eq_singularValues_sq_add, add_zero]
    have hfr : Module.finrank ℝ (LinearMap.range J.toEuclideanLin) ≤ j.1 := by
      rwa [← J.rank_eq_finrank_range_toEuclideanLin, hrank]
    rw [(LinearMap.singularValues_eq_zero_iff_le_finrank_range J.toEuclideanLin).mpr hfr,
      sq, zero_mul]
  rw [hval, Multiset.map_add, hAmap]
  exact esymm_add_zeros hBzero r

private lemma esymm_erase_svsOrderedEigenvalues_zero_eq_of_rank_eq {m n : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hrank : J.rank = n) (i : Fin n) (r : ℕ) :
    ((Finset.univ.erase (Fin.castLE (hrank ▸ J.rank_le_height) i)).val.map
      (svsOrderedEigenvalues J 0)).esymm r =
      ((Finset.univ.erase i).val.map
        (fun j : Fin n ↦ J.toEuclideanLin.singularValues j.1 ^ 2)).esymm r := by
  have hnm : n ≤ m := hrank ▸ J.rank_le_height
  let emb : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let i' : Fin m := emb i
  let A : Finset (Fin m) := (Finset.univ.erase i).map emb
  let B : Finset (Fin m) := (Finset.univ : Finset (Fin m)) \ (Finset.univ.map emb)
  have hdisj : Disjoint A B := by
    refine Disjoint.mono_left ?_ disjoint_sdiff_self_right
    exact Finset.map_subset_map.mpr (Finset.erase_subset i Finset.univ)
  have hunion : A ∪ B = Finset.univ.erase i' := by
    ext j
    simp only [A, B, i', Finset.mem_union, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_sdiff, true_and]
    constructor
    · rintro (⟨a, ha, rfl⟩ | hj)
      · exact fun h ↦ ha (emb.injective h)
      · exact fun h ↦ hj ⟨i, h.symm⟩
    · intro hj
      by_cases hlt : j.1 < n
      · left
        refine ⟨⟨j.1, hlt⟩, fun h ↦ hj (by rw [← h]; rfl), Fin.ext rfl⟩
      · right
        rintro ⟨a, rfl⟩
        exact hlt a.2
  have hval : (Finset.univ.erase i').val = A.val + B.val := by
    rw [← hunion, ← Finset.disjUnion_eq_union A B hdisj]
    rfl
  have hAmap : A.val.map (svsOrderedEigenvalues J 0) =
      (Finset.univ.erase i).val.map
        (fun j : Fin n ↦ J.toEuclideanLin.singularValues j.1 ^ 2) := by
    simp only [A, Finset.map_val, Multiset.map_map]
    congr 1
    funext j
    dsimp only [Function.comp_def, emb]
    rw [svsOrderedEigenvalues_eq_singularValues_sq_add, add_zero]
    rfl
  have hBzero : ∀ t ∈ B.val.map (svsOrderedEigenvalues J 0), t = 0 := by
    intro t ht
    rcases Multiset.mem_map.mp ht with ⟨j, hj, rfl⟩
    have hjB : j ∈ B := Finset.mem_def.mpr hj
    have hj_not : ¬ ∃ a : Fin n, emb a = j := by simpa [B] using (Finset.mem_sdiff.mp hjB).2
    have hge : n ≤ j.1 := by
      by_contra hlt
      push Not at hlt
      exact hj_not ⟨⟨j.1, hlt⟩, Fin.ext rfl⟩
    rw [svsOrderedEigenvalues_eq_singularValues_sq_add, add_zero]
    have hfr : Module.finrank ℝ (LinearMap.range J.toEuclideanLin) ≤ j.1 := by
      rwa [← J.rank_eq_finrank_range_toEuclideanLin, hrank]
    rw [(LinearMap.singularValues_eq_zero_iff_le_finrank_range J.toEuclideanLin).mpr hfr,
      sq, zero_mul]
  change ((Finset.univ.erase i').val.map (svsOrderedEigenvalues J 0)).esymm r = _
  rw [hval, Multiset.map_add, hAmap]
  exact esymm_add_zeros hBzero r

private lemma singularValues_pos_of_rank_eq {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = n) (i : Fin n) :
    0 < J.toEuclideanLin.singularValues i.1 := by
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range J.toEuclideanLin,
    ← J.rank_eq_finrank_range_toEuclideanLin, hrank]
  exact i.2

/-- If `J` has full column rank `J.rank = n` and `k ≤ n`, then `0 < svsPartition J k 0`. -/
theorem svsPartition_zero_pos_of_rank_eq {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = n) (hkn : k ≤ n) :
    0 < svsPartition J k 0 := by
  rw [svsPartition_eq_esymm, esymm_svsOrderedEigenvalues_zero_eq_of_rank_eq hrank,
    Finset.esymm_map_val]
  have hcard : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hkn
  obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq hcard
  exact Finset.sum_pos' (fun S _ ↦ Finset.prod_nonneg fun i _ ↦ sq_nonneg _)
    ⟨S₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀⟩,
      Finset.prod_pos fun i _ ↦ pow_pos (singularValues_pos_of_rank_eq hrank i) 2⟩

private lemma mul_esymm_erase_le_of_le {n k : ℕ} {x : Fin n → ℝ} (hx_nn : ∀ i, 0 ≤ x i)
    (hk1 : 1 ≤ k) {a b : Fin n} (hab : x b ≤ x a) :
    x b * ((Finset.univ.erase b).val.map x).esymm (k - 1) ≤
      x a * ((Finset.univ.erase a).val.map x).esymm (k - 1) := by
  by_cases heq : a = b
  · subst heq; exact le_rfl
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
    rw [Nat.succ_sub_one]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp only [Multiset.esymm_zero, mul_one]
      exact hab
    · let U₂ : Finset (Fin n) := (Finset.univ.erase a).erase b
      have hsplit : ∀ {u v : Fin n}, u ≠ v →
          ((Finset.univ.erase u).val.map x).esymm r =
            x v * (((Finset.univ.erase u).erase v).val.map x).esymm (r - 1) +
              (((Finset.univ.erase u).erase v).val.map x).esymm r := by
        intro u v huv
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
        rw [Nat.succ_sub_one]
        have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        have hval : ((Finset.univ : Finset (Fin n)).erase u).val =
            v ::ₘ (((Finset.univ : Finset (Fin n)).erase u).erase v).val := by
          conv_lhs => rw [← Finset.insert_erase hv_mem]
          rw [Finset.insert_val_of_notMem (Finset.notMem_erase v _)]
        rw [hval, Multiset.map_cons, Multiset.esymm_cons, add_comm]
      have hcomm_erase : (Finset.univ.erase b).erase a = U₂ := Finset.erase_right_comm
      rw [hsplit heq, hsplit (Ne.symm heq), hcomm_erase]
      have hU2_nn : 0 ≤ (U₂.val.map x).esymm r := by
        rw [Finset.esymm_map_val]
        exact Finset.sum_nonneg fun S _ ↦ Finset.prod_nonneg fun i _ ↦ hx_nn i
      nlinarith

private lemma sketchRate_svsPMF_zero_eq_last_of_rank_eq {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hrank : J.rank = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hpart : 0 < svsPartition J k 0) :
    let x : Fin n → ℝ := fun i ↦ J.toEuclideanLin.singularValues i.1 ^ 2
    let last : Fin n := ⟨n - 1, by omega⟩
    sketchRate (svsPMF J k 0 le_rfl hpart) J 0 =
      x last * ((Finset.univ.erase last).val.map x).esymm (k - 1) /
        (Finset.univ.val.map x).esymm k := by
  intro x last
  have hn1 : 1 ≤ n := le_trans hk1 hkn
  have hJ : J ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hrank
    omega
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦ pow_pos (singularValues_pos_of_rank_eq hrank i) 2
  have hx_anti : Antitone x := fun a b hab ↦
    pow_le_pow_left₀ (J.toEuclideanLin.singularValues_nonneg b.1)
      (J.toEuclideanLin.singularValues_antitone (Fin.le_def.mp hab)) 2
  have hdiag_eq : ∀ i : Fin J.rank,
      D.s i ^ 2 * svsCompactDiagEntry J 0 k i =
        x (Fin.cast hrank i) *
          ((Finset.univ.erase (Fin.cast hrank i)).val.map x).esymm (k - 1) /
          (Finset.univ.val.map x).esymm k := by
    intro i
    have hs : D.s i ^ 2 = x (Fin.cast hrank i) := by
      rw [hD.singularValues_eq i]
      rfl
    have hi_emb : (⟨i.1, lt_of_lt_of_le i.2 J.rank_le_height⟩ : Fin m) =
        Fin.castLE (hrank ▸ J.rank_le_height) (Fin.cast hrank i) := Fin.ext rfl
    rw [hs, svsCompactDiagEntry_apply, svsDiagEntry_apply, hi_emb,
      esymm_erase_svsOrderedEigenvalues_zero_eq_of_rank_eq hrank (Fin.cast hrank i),
      esymm_svsOrderedEigenvalues_zero_eq_of_rank_eq hrank, mul_div_assoc]
  have hes_pos : 0 < (Finset.univ.val.map x).esymm k := by
    rw [← esymm_svsOrderedEigenvalues_zero_eq_of_rank_eq hrank, ← svsPartition_eq_esymm]
    exact hpart
  have hnn : 0 ≤ x last * ((Finset.univ.erase last).val.map x).esymm (k - 1) /
      (Finset.univ.val.map x).esymm k := by
    refine div_nonneg (mul_nonneg (hx_pos last).le ?_) hes_pos.le
    rw [Finset.esymm_map_val]
    exact Finset.sum_nonneg fun S _ ↦ Finset.prod_nonneg fun j _ ↦ (hx_pos j).le
  refine le_antisymm ?_ (le_sketchRate_svsPMF_of_le_diag hD hJ hk1 le_rfl hpart hnn fun i ↦ ?_)
  · let ilast : Fin J.rank := Fin.cast hrank.symm last
    have hcast : Fin.cast hrank ilast = last := Fin.ext rfl
    have hle := sketchRate_svsPMF_le_diag hD hk1 le_rfl hpart ilast
    rwa [hdiag_eq ilast, hcast] at hle
  · rw [hdiag_eq i]
    have hle_last : Fin.cast hrank i ≤ last := by
      rw [Fin.le_def]
      change i.1 ≤ n - 1
      have hi : i.1 < n := lt_of_lt_of_eq i.2 hrank
      omega
    exact div_le_div_of_nonneg_right
      (mul_esymm_erase_le_of_le (fun j ↦ (hx_pos j).le) hk1 (hx_anti hle_last)) hes_pos.le

/-- Dereziński–Yang block-ratio lower bound on `sketchRate` at `λ = 0` for a full-column-rank
Jacobian `J` (`J.rank = n`) and `1 ≤ ℓ < k ≤ n`. -/
theorem sketchRate_svsPMF_zero_ge_block_ratio {m n ℓ k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = n) (hℓ : 1 ≤ ℓ) (hℓk : ℓ < k) (hkn : k ≤ n)
    (hpart : 0 < svsPartition J k 0) :
    ((k - ℓ : ℕ) : ℝ) /
        (((k - ℓ - 1 : ℕ) : ℝ) +
          ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ ℓ ≤ i.1),
            (J.toEuclideanLin.singularValues i.1 /
              J.toEuclideanLin.singularValues (n - 1)) ^ 2) ≤
      sketchRate (svsPMF J k 0 le_rfl hpart) J 0 := by
  have hk1 : 1 ≤ k := by omega
  rw [sketchRate_svsPMF_zero_eq_last_of_rank_eq hrank hk1 hkn hpart]
  let x : Fin n → ℝ := fun i ↦ J.toEuclideanLin.singularValues i.1 ^ 2
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦ pow_pos (singularValues_pos_of_rank_eq hrank i) 2
  have hbound := Matrix.esymm_min_div_esymm_ge_block_ratio hℓ hℓk hkn hx_pos
  have hsum_eq :
      (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ ℓ ≤ i.1),
        (J.toEuclideanLin.singularValues i.1 / J.toEuclideanLin.singularValues (n - 1)) ^ 2) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ ℓ ≤ i.1),
        x i / x ⟨n - 1, by omega⟩ :=
    Finset.sum_congr rfl fun i _ ↦ div_pow _ _ 2
  rwa [hsum_eq]

/-- Tail-sum spectral lower bound `σ_n(J)² / ∑_{k-1 ≤ i < n} σ_i(J)² ≤ sketchRate` at `λ = 0` for
any full-column-rank Jacobian `J` (`J.rank = n`) and `1 ≤ k ≤ n`. -/
theorem sketchRate_svsPMF_zero_ge_tail_sum {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hpart : 0 < svsPartition J k 0) :
    J.toEuclideanLin.singularValues (n - 1) ^ 2 /
        (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ k - 1 ≤ i.1),
          J.toEuclideanLin.singularValues i.1 ^ 2) ≤
      sketchRate (svsPMF J k 0 le_rfl hpart) J 0 := by
  by_cases hk2 : 2 ≤ k
  · have hℓ : 1 ≤ k - 1 := by omega
    have hℓk : k - 1 < k := by omega
    have hbr := sketchRate_svsPMF_zero_ge_block_ratio hrank hℓ hℓk hkn hpart
    have hsub1 : k - (k - 1) = 1 := by omega
    have hs_pos : 0 < J.toEuclideanLin.singularValues (n - 1) ^ 2 :=
      pow_pos (singularValues_pos_of_rank_eq hrank ⟨n - 1, by omega⟩) 2
    have hrew : ((k - (k - 1) : ℕ) : ℝ) /
        (((k - (k - 1) - 1 : ℕ) : ℝ) +
          ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ k - 1 ≤ i.1),
            (J.toEuclideanLin.singularValues i.1 /
              J.toEuclideanLin.singularValues (n - 1)) ^ 2) =
        J.toEuclideanLin.singularValues (n - 1) ^ 2 /
          (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ k - 1 ≤ i.1),
            J.toEuclideanLin.singularValues i.1 ^ 2) := by
      rw [hsub1]
      simp only [Nat.sub_self, Nat.cast_one, Nat.cast_zero, zero_add]
      have hdiv : (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ k - 1 ≤ i.1),
          (J.toEuclideanLin.singularValues i.1 /
            J.toEuclideanLin.singularValues (n - 1)) ^ 2) =
          (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ k - 1 ≤ i.1),
            J.toEuclideanLin.singularValues i.1 ^ 2) /
            J.toEuclideanLin.singularValues (n - 1) ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ div_pow _ _ 2
      rw [hdiv, one_div_div]
    rwa [← hrew]
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    rw [sketchRate_svsPMF_zero_eq_last_of_rank_eq hrank le_rfl hkn hpart]
    simp only [Nat.sub_self, Multiset.esymm_zero, mul_one, Multiset.esymm_one,
      ← Finset.sum_eq_multiset_sum]
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ 0 ≤ i.1) =
        Finset.univ := by
      ext i
      simp
    rw [hfilt]

end Papers.arxiv_2508_21022
end
