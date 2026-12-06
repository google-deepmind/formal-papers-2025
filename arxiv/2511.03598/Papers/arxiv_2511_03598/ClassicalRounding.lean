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

public import Papers.arxiv_2511_03598.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Classical TT-Rounding and Randomized Range Finder

Right-to-left TT orthogonalization, deterministic fixed-rank and fixed-precision TT-rounding
(Algorithm 1), and the randomized and adaptive range finders with unbiased Gaussian residual
norm estimation (Algorithm 2 and Equation (2.5)) from Sections 2.3–2.4 of Al Daas, Ballard,
Grigori, Martinez Aguilar, Saibaba, and Verma (`arXiv:2511.03598`), proved under standard Lean
axioms.

## Main declarations

- `orthRLStep`, `orthRLRank`, `orthogonalizeRL`, `isRightOrthogonalTT_orthogonalizeRL`,
  `eval_orthogonalizeRL`: right-to-left TT orthogonalization sweep preserving tensor evaluation.
- `ttRoundingThreshold`, `frobTruncRank`, `frobTruncSVD`, `ttRoundingFixedRankProfile`,
  `ttRoundingFixedRank`, `isLeftOrthogonalTT_ttRoundingFixedRank`,
  `ttRoundingFixedRank_rank_le`, `ttRoundingProfile`, `ttRounding`,
  `isLeftOrthogonalTT_ttRounding`, `ttRoundingFrobProfile`, `ttRoundingFrob`,
  `isLeftOrthogonalTT_ttRoundingFrob`: classical TT-rounding.
- `appendCols`, `gaussianSketchMatrix`, `randRangeFinder`, `residualSketch`,
  `adapRangeFinderStep`, `colRange_le_adapRangeFinderStep`,
  `isOrthonormalCols_adapRangeFinderStep`, `gaussian_sketch_frobenius_sq_unbiased`,
  `gaussian_residual_norm_sq_unbiased`: randomized and adaptive range finder.

## Source correspondence

- `main.tex` lines 132–176.
- `algo/TT-Rounding.tex`,
  `algo/AdapRangeFinder.tex`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2511_03598
open Matrix ProbabilityTheory MeasureTheory TensorTrain
open scoped Kronecker Matrix.Norms.Frobenius ENNReal NNReal InnerProductSpace

/-! ### 1. Right-to-left TT orthogonalization and classical TT-rounding (Algorithm 1) -/

section OrthogonalizeAndRounding
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}

/-- Column basis matrix of `colRange B` padded with zero columns to width `k`. -/
@[nolint defsWithUnderscore]
noncomputable def colBasisMat {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (k : ℕ) : Matrix m (Fin k) ℝ :=
  let b := Module.finBasis ℝ (colRange B)
  of fun i j ↦ if hj : j.1 < Module.finrank ℝ (colRange B) then (b ⟨j.1, hj⟩ : m → ℝ) i else 0

theorem colBasisMat_def {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (k : ℕ) :
    colBasisMat B k = let b := Module.finBasis ℝ (colRange B)
      of fun i j ↦ if hj : j.1 < Module.finrank ℝ (colRange B) then
        (b ⟨j.1, hj⟩ : m → ℝ) i else 0 := by rfl

/-- Orthonormal column-basis factor `Q` of width `k` (`k ≤ |m|`) built via thin QR of
`colBasisMat B k` (spanning `colRange B` when `B.rank ≤ k`). -/
@[nolint defsWithUnderscore]
noncomputable def lowRankFactorQ {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {k : ℕ} (hk : k ≤ Fintype.card m) :
    Matrix m (Fin k) ℝ :=
  thinQRQ (colBasisMat B k) hk

theorem lowRankFactorQ_def {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {k : ℕ} (hk : k ≤ Fintype.card m) :
    lowRankFactorQ B hk = thinQRQ (colBasisMat B k) hk := by rfl

/-- `lowRankFactorQ B hk` has orthonormal columns. -/
theorem isOrthonormalCols_lowRankFactorQ {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {k : ℕ} (hk : k ≤ Fintype.card m) :
    (lowRankFactorQ B hk).IsOrthonormalCols := isOrthonormalCols_thinQRQ _ hk

private lemma finrank_colRange {p q : Type*} [Finite p] [Fintype q] (M : Matrix p q ℝ) :
    Module.finrank ℝ (colRange M) = M.rank := by
  classical
  let := Fintype.ofFinite p
  rw [colRange_def, Matrix.rank_eq_finrank_range_toEuclideanLin M]
  have h1 : LinearMap.range M.mulVecLin =
      Submodule.map (WithLp.linearEquiv 2 ℝ (p → ℝ)).toLinearMap
        (LinearMap.range (Matrix.toEuclideanLin M)) := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map]; constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Matrix.toEuclideanLin M (WithLp.toLp 2 x), ⟨WithLp.toLp 2 x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x.ofLp, rfl⟩
  rw [h1, LinearEquiv.finrank_map_eq]

theorem colRange_le_colBasisMat {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {k : ℕ} (hk : B.rank ≤ k) :
    colRange B ≤ colRange (colBasisMat B k) := by
  intro v hv
  let b := Module.finBasis ℝ (colRange B)
  have hrank : Module.finrank ℝ (colRange B) = B.rank := finrank_colRange B
  let c : Fin k → ℝ := fun j ↦
    if hj : j.1 < Module.finrank ℝ (colRange B) then b.repr ⟨v, hv⟩ ⟨j.1, hj⟩ else 0
  refine mem_colRange_iff.mpr ⟨c, funext fun x ↦ ?_⟩
  have hrep := congr_arg (fun w : colRange B ↦ (w : m → ℝ) x) (b.sum_repr ⟨v, hv⟩)
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hrep
  have hsum : ∑ j : Fin k, colBasisMat B k x j * c j =
      ∑ i : Fin (Module.finrank ℝ (colRange B)), b.repr ⟨v, hv⟩ i * (b i : m → ℝ) x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin k ↦ j.1 < Module.finrank ℝ (colRange B))]
    have hzero : ∑ j ∈ Finset.univ.filter
        (fun j : Fin k ↦ ¬ j.1 < Module.finrank ℝ (colRange B)),
        colBasisMat B k x j * c j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hnot := (Finset.mem_filter.mp hj).2
      simp [colBasisMat, c, hnot]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, i.2.trans_le (hrank ▸ hk)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      fun j hj ↦ ?_
    have hjlt := (Finset.mem_filter.mp hj).2
    simp [colBasisMat, b, c, hjlt, mul_comm]
  exact hsum.trans hrep

theorem colRange_le_lowRankFactorQ {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {k : ℕ} (hB : B.rank ≤ k) (hk : k ≤ Fintype.card m) :
    colRange B ≤ colRange (lowRankFactorQ B hk) :=
  (colRange_le_colBasisMat B hB).trans (colRange_le_colRange_thinQRQ _ hk)

theorem lowRankFactorQ_mul_transpose_mul_eq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {k : ℕ} (hB : B.rank ≤ k) (hk : k ≤ Fintype.card m) :
    lowRankFactorQ B hk * ((lowRankFactorQ B hk)ᵀ * B) = B := by
  rw [← Matrix.mul_assoc]
  exact mul_transpose_mul_eq_self_of_colRange_le (isOrthonormalCols_lowRankFactorQ B hk)
    (colRange_le_lowRankFactorQ B hB hk)

theorem colRange_lowRankFactorQ_eq_of_rank_eq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {k : ℕ} (hB : B.rank ≤ k) (hk : k ≤ Fintype.card m)
    (heq : B.rank = k) :
    colRange (lowRankFactorQ B hk) = colRange B := by
  refine (Submodule.eq_of_le_of_finrank_eq (colRange_le_lowRankFactorQ B hB hk) ?_).symm
  rw [finrank_colRange, finrank_colRange, heq,
    (isOrthonormalCols_lowRankFactorQ B hk).rank_eq_card, Fintype.card_fin]

theorem transpose_truncSvdTol_mul_sub {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (τ : ℝ) :
    (A.truncSvdTol τ)ᵀ * (A - A.truncSvdTol τ) = 0 := by
  let P := A.truncSvdProj τ
  have hP_herm : P.IsHermitian := isHermitian_truncSvdProj A τ
  have hPT : Pᵀ = P := by simpa [conjTranspose_eq_transpose_of_trivial] using hP_herm.eq
  have hPP : P * P = P := truncSvdProj_mul_self A τ
  have : IsSelfAdjoint (Aᴴ * A) := (isHermitian_conjTranspose_mul_self A).isSelfAdjoint
  have hcomm : P * (Aᴴ * A) = (Aᴴ * A) * P := by
    have hId : Aᴴ * A = cfc (id : ℝ → ℝ) (Aᴴ * A) := (cfc_id' ℝ (Aᴴ * A)).symm
    rw [show P = cfc (fun s ↦ if 0 < s ∧ (max τ 0) ^ 2 ≤ s then (1 : ℝ) else 0) (Aᴴ * A)
      from truncSvdProj_def A τ]
    conv_lhs => rhs; rw [hId]
    conv_rhs => lhs; rw [hId]
    rw [← cfc_mul _ _ (Aᴴ * A) ((Aᴴ * A).finite_real_spectrum.continuousOn _) continuousOn_id,
      ← cfc_mul _ _ (Aᴴ * A) continuousOn_id ((Aᴴ * A).finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun s _ ↦ mul_comm _ _
  have hcomm' : P * (Aᵀ * A) = (Aᵀ * A) * P := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hcomm
  calc (A.truncSvdTol τ)ᵀ * (A - A.truncSvdTol τ)
      = (Pᵀ * Aᵀ) * (A - A * P) := by rw [truncSvdTol_def, transpose_mul]
    _ = P * (Aᵀ * A) - P * (Aᵀ * A) * P := by
        simp only [hPT, Matrix.mul_sub, Matrix.mul_assoc]
    _ = (Aᵀ * A) * P - (Aᵀ * A) * (P * P) := by rw [hcomm', Matrix.mul_assoc (Aᵀ * A) P P]
    _ = 0 := by rw [hPP, sub_self]

theorem transpose_truncatedSVD_mul_sub {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) :
    (A.truncatedSVD k)ᵀ * (A - A.truncatedSVD k) = 0 := by
  classical
  let L := Matrix.toEuclideanLin A
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k}
  let P : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := V.starProjection.toLinearMap
  have hP_sa : LinearMap.adjoint P = P :=
    ((LinearMap.eq_adjoint_iff P P).mpr fun x y ↦ V.starProjection_isSymmetric x y).symm
  have hL : Matrix.toEuclideanLin (A.truncatedSVD k) = L ∘ₗ P := by
    rw [truncatedSVD_def, Matrix.toEuclideanLin.apply_symm_apply]
  have hmap : Matrix.toEuclideanLin ((A.truncatedSVD k)ᵀ * (A - A.truncatedSVD k)) = 0 := by
    rw [toLpLin_mul_same 2, ← conjTranspose_eq_transpose_of_trivial (A.truncatedSVD k),
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, map_sub, hL,
      LinearMap.adjoint_comp, hP_sa]
    refine v.toBasis.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.zero_apply]
    by_cases hi : (i : ℕ) < k
    · have hmem : v i ∈ V := v.mem_spanIndices_of_mem (s := {j | (j : ℕ) < k}) hi
      have hPi : P (v i) = v i := Submodule.starProjection_eq_self_iff.mpr hmem
      rw [hPi, sub_self, map_zero, map_zero]
    · have horth : v i ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi
      have hPi : P (v i) = 0 := (Submodule.starProjection_apply_eq_zero_iff V).mpr horth
      rw [hPi, map_zero, sub_zero, show LinearMap.adjoint L (L (v i)) =
        (LinearMap.adjoint L ∘ₗ L) (v i) from rfl, L.adjoint_comp_self_rightSingularBasis i,
        map_smul, hPi, smul_zero]
  exact Matrix.toEuclideanLin.injective (hmap.trans (map_zero _).symm)

theorem truncatedSVD_eq_self_of_rank_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {k : ℕ} (hk : A.rank ≤ k) :
    A.truncatedSVD k = A := by
  have hsq : ‖A - A.truncatedSVD k‖ ^ 2 = 0 := by
    rw [frobenius_norm_sub_truncatedSVD_sq]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : A.rank ≤ (j : ℕ) := hk.trans (Finset.mem_filter.mp hj).2
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin A] at hj_le
    rw [(LinearMap.singularValues_eq_zero_iff_le_finrank_range
      (T := Matrix.toEuclideanLin A)).mpr hj_le, zero_pow two_ne_zero]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm

theorem rank_truncatedSVD_eq_of_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {k : ℕ} (hk : k ≤ A.rank) :
    (A.truncatedSVD k).rank = k := by
  refine le_antisymm (rank_truncatedSVD_le A k) ?_
  by_contra hlt
  have hlt' : (A.truncatedSVD k).rank < k := Nat.lt_of_not_le hlt
  have hkpos : 1 ≤ k := Nat.one_le_of_lt hlt'
  have hle : (A.truncatedSVD k).rank ≤ k - 1 := Nat.le_pred_of_lt hlt'
  have h1 := sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A hle
  rw [frobenius_norm_sub_truncatedSVD_sq] at h1
  have hk1_lt : k - 1 < min (Fintype.card n) (Fintype.card m) :=
    lt_of_lt_of_le (by omega) (le_min (rank_le_card_width A) (rank_le_card_height A))
  let j₀ : Fin (min (Fintype.card n) (Fintype.card m)) := ⟨k - 1, hk1_lt⟩
  have hsplit : ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k - 1 ≤ (j : ℕ)),
      ((toEuclideanLin A).singularValues j) ^ 2 =
      ((toEuclideanLin A).singularValues j₀) ^ 2 +
      ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
        ((toEuclideanLin A).singularValues j) ^ 2 := by
    have hflt : Finset.univ.filter
        (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k - 1 ≤ (j : ℕ)) =
        insert j₀ (Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ))) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j₀]; omega
    rw [hflt, Finset.sum_insert (fun h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀] at h; omega)]
  have hzero : ((toEuclideanLin A).singularValues j₀) ^ 2 = 0 := by
    have := hsplit ▸ h1
    nlinarith [sq_nonneg ((toEuclideanLin A).singularValues j₀)]
  have hsv0 : (toEuclideanLin A).singularValues j₀ = 0 := sq_eq_zero_iff.mp hzero
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin A] at hsv0
  dsimp [j₀] at hsv0
  omega

theorem frobenius_norm_sub_truncSvdTol_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (τ : ℝ) :
    ‖A - A.truncSvdTol τ‖ ^ 2 ≤ (A.rank : ℝ) * (max τ 0) ^ 2 := by
  by_cases hτ : τ ≤ 0
  · rw [truncSvdTol_eq_self_of_nonpos A hτ, sub_self, norm_zero, zero_pow two_ne_zero]
    positivity
  · have hτpos : 0 < τ := lt_of_not_ge hτ
    rw [max_eq_left hτpos.le]
    let L := Matrix.toEuclideanLin A
    have hex : ∃ k : ℕ, L.singularValues k < τ := by
      refine ⟨min (Fintype.card n) (Fintype.card m), ?_⟩
      have hle : Module.finrank ℝ (EuclideanSpace ℝ n) ≤ min (Fintype.card n) (Fintype.card m) ∨
          Module.finrank ℝ (EuclideanSpace ℝ m) ≤ min (Fintype.card n) (Fintype.card m) := by
        simp only [finrank_euclideanSpace]; exact min_le_iff.mp le_rfl
      rcases hle with hn | hm
      · rwa [L.singularValues_of_finrank_le hn]
      · rwa [L.singularValues_of_finrank_le_right hm]
    classical
    let k := Nat.find hex
    have hlo : ∀ i : ℕ, i < k → τ ≤ L.singularValues i := fun i hi ↦
      le_of_not_gt (Nat.find_min hex hi)
    have hhi : L.singularValues k < τ := Nat.find_spec hex
    rw [truncSvdTol_eq_truncatedSVD A hlo hhi, frobenius_norm_sub_truncatedSVD_sq]
    let S := Finset.univ.filter (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
      k ≤ (j : ℕ) ∧ (j : ℕ) < A.rank)
    have hsum_eq : ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
        (L.singularValues j) ^ 2 = ∑ j ∈ S, (L.singularValues j) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter
        (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)))
        (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < A.rank)]
      have hzero : ∑ j ∈ (Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ))).filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ ¬ (j : ℕ) < A.rank),
          (L.singularValues j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hge : A.rank ≤ (j : ℕ) := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
          rw [Matrix.rank_eq_finrank_range_toEuclideanLin A] at hge
          rw [(LinearMap.singularValues_eq_zero_iff_le_finrank_range (T := L)).mpr hge,
            zero_pow two_ne_zero]
      rw [hzero, add_zero]
      congr 1; ext j; simp [S, Finset.mem_filter]
    rw [hsum_eq]
    have hle_τ : ∀ j ∈ S, (L.singularValues j) ^ 2 ≤ τ ^ 2 := fun j hj ↦ by
      have hkj : k ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2.1
      have hle : L.singularValues j ≤ τ := (L.singularValues_antitone hkj).trans hhi.le
      exact pow_le_pow_left₀ (L.singularValues_nonneg _) hle 2
    have hcard : S.card ≤ A.rank := by
      have hinj : S.card ≤ (Finset.range A.rank).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ by
          simp only [Finset.mem_coe, Finset.mem_range]
          exact (Finset.mem_filter.mp hj).2.2) (fun a _ b _ h ↦ Fin.ext h)
      simpa using hinj
    calc ∑ j ∈ S, (L.singularValues j) ^ 2
        ≤ ∑ _j ∈ S, τ ^ 2 := Finset.sum_le_sum hle_τ
      _ = (S.card : ℝ) * τ ^ 2 := by simp
      _ ≤ (A.rank : ℝ) * τ ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)

theorem lowRankFactorQ_transpose_mul_sub_eq_zero_of_orth {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) {k : ℕ} (hB : B.rank ≤ k) (hk : k ≤ Fintype.card m)
    (horth : Bᵀ * (A - B) = 0) (heq_or : B = A ∨ B.rank = k) :
    (lowRankFactorQ B hk)ᵀ * (A - B) = 0 := by
  rcases heq_or with rfl | heq
  · simp
  · have hQ_le : colRange (lowRankFactorQ B hk) ≤ colRange B :=
      (colRange_lowRankFactorQ_eq_of_rank_eq B hB hk heq).le
    ext j c
    obtain ⟨u, hu⟩ := mem_colRange_iff.mp (hQ_le (mem_colRange_iff.mpr
      ⟨Pi.single j 1, by classical rw [mulVec_single_one]⟩))
    have hcol : ∀ i, lowRankFactorQ B hk i j = (B *ᵥ u) i := fun i ↦ by
      have := congr_fun hu i; simpa [col] using this.symm
    change ∑ i, lowRankFactorQ B hk i j * (A - B) i c = 0
    simp_rw [hcol, mulVec, dotProduct]
    calc ∑ i, (∑ l, B i l * u l) * (A - B) i c
        = ∑ l, u l * ∑ i, Bᵀ l i * (A - B) i c := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, transpose_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ l, u l * (Bᵀ * (A - B)) l c := rfl
      _ = 0 := by simp [horth]

private lemma exists_truncatedSVD_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (τ : ℝ) : ∃ k : ℕ, ‖M - M.truncatedSVD k‖ ^ 2 ≤ (max τ 0) ^ 2 := by
  refine ⟨min (Fintype.card n) (Fintype.card m), ?_⟩
  rw [frobenius_norm_sub_truncatedSVD_sq]
  have h0 : Finset.univ.filter (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
      min (Fintype.card n) (Fintype.card m) ≤ (j : ℕ)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
    exact j.2
  rw [h0, Finset.sum_empty]
  exact sq_nonneg _

/-- Minimum `truncatedSVD` rank achieving tail Frobenius squared error at most `(max τ 0)^2`. -/
@[nolint defsWithUnderscore]
noncomputable def frobTruncRank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (τ : ℝ) : ℕ := by
  classical
  exact Nat.find (exists_truncatedSVD_sq_le M τ)

/-- Frobenius-tail truncated SVD `M.truncatedSVD (frobTruncRank M τ)`. -/
@[nolint defsWithUnderscore]
noncomputable def frobTruncSVD {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (τ : ℝ) : Matrix m n ℝ :=
  M.truncatedSVD (frobTruncRank M τ)

theorem frobTruncSVD_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (τ : ℝ) : frobTruncSVD M τ = M.truncatedSVD (frobTruncRank M τ) := by rfl

theorem frobTruncRank_le_rank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (τ : ℝ) :
    frobTruncRank M τ ≤ M.rank := by
  classical
  refine Nat.find_min' _ ?_
  rw [truncatedSVD_eq_self_of_rank_le M le_rfl, sub_self, norm_zero, zero_pow two_ne_zero]
  exact sq_nonneg _

theorem rank_frobTruncSVD_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (τ : ℝ) :
    (frobTruncSVD M τ).rank = frobTruncRank M τ :=
  rank_truncatedSVD_eq_of_le M (frobTruncRank_le_rank M τ)

theorem frobenius_norm_sub_frobTruncSVD_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (τ : ℝ) :
    ‖M - frobTruncSVD M τ‖ ≤ max τ 0 := by
  classical
  have hsq : ‖M - frobTruncSVD M τ‖ ^ 2 ≤ (max τ 0) ^ 2 :=
    @Nat.find_spec (fun k ↦ ‖M - M.truncatedSVD k‖ ^ 2 ≤ (max τ 0) ^ 2) _
      (exists_truncatedSVD_sq_le M τ)
  exact le_of_sq_le_sq hsq (le_max_right τ 0)

/-- Single right-to-left orthogonalization step at adjacent cores `(m, m + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def orthRLStep (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) :
    TTDecomposition d n (updateBondRank r m hm (min
      (Fintype.card (Fin (r ⟨m + 2, by omega⟩) × Fin (n ⟨m + 1, hm⟩)))
      (r ⟨m + 1, by omega⟩))) ℝ :=
  let H := coreHorizUnfold T (m + 1) hm
  updateCorePair T m hm _ (coreVertUnfold T m (by omega) * (econQRR Hᵀ)ᵀ) (econQRQ Hᵀ)ᵀ
theorem orthRLStep_def (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) :
    orthRLStep T m hm = let H := coreHorizUnfold T (m + 1) hm
      updateCorePair T m hm _ (coreVertUnfold T m (by omega) * (econQRR Hᵀ)ᵀ) (econQRQ Hᵀ)ᵀ := by
  rfl
private noncomputable def orthRLAux {d : ℕ} (n : Fin d → ℕ) : (s : ℕ) → (hs : s ≤ d) →
    (r : Fin (d + 1) → ℕ) → TTDecomposition d n r ℝ →
      Σ r' : Fin (d + 1) → ℕ, TTDecomposition d n r' ℝ
  | 0, _, r, T => ⟨r, T⟩
  | 1, _, r, T => ⟨r, T⟩
  | m + 2, _, _, T => orthRLAux n (m + 1) (by omega) _ (orthRLStep T m (by omega))
private lemma orthRLAux_spec {d : ℕ} (n : Fin d → ℕ) :
    ∀ (s : ℕ) (hs : s ≤ d) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ),
      (∀ k : Fin d, s ≤ k.1 → IsRightOrthonormalHoriz (T.cores k)) →
      IsRightOrthogonalTT (orthRLAux n s hs r T).2 ∧ (orthRLAux n s hs r T).1 0 = r 0 ∧
        (orthRLAux n s hs r T).1 (Fin.last d) = r (Fin.last d) ∧
        (∀ j : Fin (d + 1), (orthRLAux n s hs r T).1 j ≤ r j) ∧
        (∀ [NeZero (r 0)] [NeZero (r (Fin.last d))] [NeZero ((orthRLAux n s hs r T).1 0)]
           [NeZero ((orthRLAux n s hs r T).1 (Fin.last d))],
           (orthRLAux n s hs r T).2.eval = T.eval)
  | 0, _, _, _, horth => by
    dsimp [orthRLAux]
    exact ⟨isRightOrthogonalTT_iff.mpr fun k _ ↦ horth k (Nat.zero_le _), rfl, rfl,
      fun _ ↦ le_rfl, fun {_ _ _ _} ↦ rfl⟩
  | 1, _, _, _, horth => by
    dsimp [orthRLAux]
    exact ⟨isRightOrthogonalTT_iff.mpr fun k hk ↦ horth k hk, rfl, rfl,
      fun _ ↦ le_rfl, fun {_ _ _ _} ↦ rfl⟩
  | m + 2, _, r, T, horth => by
    have hm : m + 1 < d := by omega
    let ρ := min (Fintype.card (Fin (r ⟨m + 2, by omega⟩) × Fin (n ⟨m + 1, hm⟩)))
      (r ⟨m + 1, by omega⟩)
    have hr0 := updateBondRank_of_ne r m hm ρ (i := 0) (j := 0)
    have hrd := updateBondRank_of_ne r m hm ρ (i := Fin.last d) (j := Fin.last d)
    have hrec := orthRLAux_spec n (m + 1) (by omega) _ (orthRLStep T m hm) fun k hk ↦ by
      by_cases hkm : k.1 = m + 1
      · rw [show k = ⟨m + 1, hm⟩ from Fin.ext hkm]; exact updateCorePair_horiz_succ T m hm _ _
          (by rw [transpose_transpose]; exact isOrthonormalCols_econQRQ _)
      · exact (updateCorePair_other_cores T m hm _ _ _ k (by omega) hkm).2 (horth k (by omega))
    refine ⟨hrec.1, hrec.2.1.trans hr0, hrec.2.2.1.trans hrd, fun j ↦ (hrec.2.2.2.1 j).trans ?_,
      fun {i0 id i0' id'} ↦ ?_⟩
    · by_cases hjm : j.1 = m + 1
      · rw [updateBondRank_self r m hm ρ hjm]
        exact (congr_arg r (Fin.ext hjm.symm) : r ⟨m + 1, _⟩ = r j) ▸ Nat.min_le_right _ _
      · rw [updateBondRank_of_ne r m hm ρ ⟨hjm, rfl⟩]
    · dsimp only [orthRLAux] at i0' id' ⊢
      have i1 : NeZero (updateBondRank r m hm ρ 0) := ⟨hr0 ▸ NeZero.ne (r 0)⟩
      have i2 : NeZero (updateBondRank r m hm ρ (Fin.last d)) := ⟨hrd ▸ NeZero.ne (r (Fin.last d))⟩
      refine (@hrec.2.2.2.2 i1 i2 i0' id').trans
        (@updateCorePair_eval _ _ _ T m hm _ _ _ ?_ i0 id i1 i2)
      have hQR := congr_arg transpose (econQRQ_mul_econQRR (coreHorizUnfold T (m + 1) hm)ᵀ)
      rw [transpose_mul, transpose_transpose] at hQR; rw [Matrix.mul_assoc, hQR]
section OrthRL
/-- Output bond-rank profile produced by right-to-left TT orthogonalization. -/
@[nolint defsWithUnderscore]
noncomputable def orthRLRank (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ)
    (T : TTDecomposition d n r ℝ) : Fin (d + 1) → ℕ := (orthRLAux n d le_rfl r T).1
variable (T : TTDecomposition d n r ℝ)
/-- Right-to-left TT orthogonalization sweeping economy QR factorizations from right to left. -/
@[nolint defsWithUnderscore]
noncomputable def orthogonalizeRL : TTDecomposition d n (orthRLRank n r T) ℝ :=
  (orthRLAux n d le_rfl r T).2
@[simp, grind =] theorem orthRLRank_zero : orthRLRank n r T 0 = r 0 :=
  (orthRLAux_spec n d le_rfl r T fun _ _ ↦ by omega).2.1
@[simp, grind =] theorem orthRLRank_last : orthRLRank n r T (Fin.last d) = r (Fin.last d) :=
  (orthRLAux_spec n d le_rfl r T fun _ _ ↦ by omega).2.2.1
theorem orthRLRank_le (j : Fin (d + 1)) : orthRLRank n r T j ≤ r j :=
  (orthRLAux_spec n d le_rfl r T fun _ _ ↦ by omega).2.2.2.1 j
theorem isRightOrthogonalTT_orthogonalizeRL : IsRightOrthogonalTT (orthogonalizeRL T) :=
  (orthRLAux_spec n d le_rfl r T fun _ _ ↦ by omega).1
instance instNeZeroOrthRLRankZero [NeZero (r 0)] : NeZero (orthRLRank n r T 0) :=
  ⟨orthRLRank_zero T ▸ NeZero.ne (r 0)⟩
instance instNeZeroOrthRLRankLast [NeZero (r (Fin.last d))] :
    NeZero (orthRLRank n r T (Fin.last d)) := ⟨orthRLRank_last T ▸ NeZero.ne (r (Fin.last d))⟩
@[simp, grind =] theorem eval_orthogonalizeRL [i0 : NeZero (r 0)] [id : NeZero (r (Fin.last d))] :
    (orthogonalizeRL T).eval = T.eval :=
  @(orthRLAux_spec n d le_rfl r T fun _ _ ↦ by omega).2.2.2.2 i0 id
    (instNeZeroOrthRLRankZero T) (instNeZeroOrthRLRankLast T)
end OrthRL
/-- Modewise singular-value truncation threshold `ε * normX / √(d - 1)` in TT-rounding. -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingThreshold (normX ε : ℝ) (d : ℕ) : ℝ :=
  ε * normX / Real.sqrt ((d : ℝ) - 1)
theorem ttRoundingThreshold_def (normX ε : ℝ) (d : ℕ) :
    ttRoundingThreshold normX ε d = ε * normX / Real.sqrt ((d : ℝ) - 1) := by rfl
theorem ttRoundingThreshold_first_core (hd : 0 < d) [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (T : TTDecomposition d n r ℝ) (ε : ℝ) :
    ttRoundingThreshold ‖vertUnfold ((orthogonalizeRL T).cores ⟨0, hd⟩)‖ ε d =
      ttRoundingThreshold (frobeniusNorm T.eval) ε d := by
  rw [frobenius_norm_first_core_eq_of_isRightOrthogonalTT hd (orthRLRank_zero T ▸ hr0)
    (orthRLRank_last T ▸ hrd) (isRightOrthogonalTT_orthogonalizeRL T), eval_orthogonalizeRL]
/-- Modewise local SVD rank-and-factor selector for left-to-right TT-rounding sweeps. -/
@[nolint defsWithUnderscore]
abbrev LocalRankSelector (d : ℕ) : Type := Fin d → ∀ {a b : ℕ},
  Matrix (Fin a) (Fin b) ℝ → Σ ρ : ℕ, { Rhat : Matrix (Fin a) (Fin b) ℝ // ρ ≤ a ∧ Rhat.rank ≤ ρ }
/-- Left-to-right compression recursion for Algorithm 1 parameterized by a `LocalRankSelector`. -/
@[nolint defsWithUnderscore]
noncomputable def compressLRAux {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d)
    (m : ℕ) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ) :
    Σ r' : Fin (d + 1) → ℕ, TTDecomposition d n r' ℝ :=
  if hm : m + 1 < d then
    let Vm := coreVertUnfold T m (by omega); let step := sel ⟨m, by omega⟩ (econQRR Vm)
    let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
    compressLRAux n sel (m + 1) _ (updateCorePair T m hm step.1 (econQRQ Vm * Uk)
      (Ukᵀ * step.2.1 * coreHorizUnfold T (m + 1) hm))
  else ⟨r, T⟩
termination_by d - m
decreasing_by omega
theorem compressLRAux_of_not_lt {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d) (m : ℕ)
    (hm : ¬ m + 1 < d) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ) :
    compressLRAux n sel m r T = ⟨r, T⟩ := by
  rw [compressLRAux]; simp only [hm, ↓reduceDIte]
theorem compressLRAux_of_lt {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d) (m : ℕ)
    (hm : m + 1 < d) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ) :
    compressLRAux n sel m r T =
      let Vm := coreVertUnfold T m (by omega)
      let step := sel ⟨m, by omega⟩ (econQRR Vm)
      let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
      compressLRAux n sel (m + 1) _ (updateCorePair T m hm step.1 (econQRQ Vm * Uk)
        (Ukᵀ * step.2.1 * coreHorizUnfold T (m + 1) hm)) := by
  rw [compressLRAux]; simp only [hm, ↓reduceDIte]
/-- Structural invariants (left-orthogonality, boundary ranks, and rank bounds) for `compressLRAux`.
-/
lemma compressLRAux_spec {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d) (m : ℕ)
    (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ)
    (horth : ∀ k : Fin d, k.1 < m → (vertUnfold (T.cores k)).IsOrthonormalCols) :
    IsLeftOrthogonalTT (compressLRAux n sel m r T).2 ∧
    (compressLRAux n sel m r T).1 0 = r 0 ∧
    (compressLRAux n sel m r T).1 (Fin.last d) = r (Fin.last d) ∧
    ∀ (ℓ : Fin (d + 1) → ℕ),
      (∀ (i : ℕ) (_ : i + 1 < d) {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ),
        (sel ⟨i, by omega⟩ M).1 ≤ ℓ ⟨i + 1, by omega⟩) →
      (∀ j : Fin (d + 1), 0 < j.1 → j.1 ≤ m → r j ≤ ℓ j) →
      ∀ j : Fin (d + 1), 0 < j.1 → j.1 < d → (compressLRAux n sel m r T).1 j ≤ ℓ j := by
  obtain ⟨s, hs⟩ : ∃ s, d - m = s := ⟨_, rfl⟩
  induction s using Nat.strong_induction_on generalizing m r T with | ind s ih => ?_
  let P (q : Σ r', TTDecomposition d n r' ℝ) : Prop :=
    IsLeftOrthogonalTT q.2 ∧ q.1 0 = r 0 ∧ q.1 (Fin.last d) = r (Fin.last d) ∧
    ∀ (ℓ : Fin (d + 1) → ℕ), (∀ (i : ℕ) (_ : i + 1 < d) {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ),
        (sel ⟨i, by omega⟩ M).1 ≤ ℓ ⟨i + 1, by omega⟩) →
      (∀ j : Fin (d + 1), 0 < j.1 → j.1 ≤ m → r j ≤ ℓ j) →
      ∀ j : Fin (d + 1), 0 < j.1 → j.1 < d → q.1 j ≤ ℓ j
  change P (compressLRAux n sel m r T); rw [compressLRAux]; split_ifs with hm
  · let Vm := coreVertUnfold T m (by omega); let step := sel ⟨m, by omega⟩ (econQRR Vm)
    let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
    have hrec := ih (d - (m + 1)) (by omega) (m + 1) _ (updateCorePair T m hm step.1
      (econQRQ Vm * Uk) (Ukᵀ * step.2.1 * coreHorizUnfold T (m + 1) hm)) (fun k hk ↦ by
        by_cases hkm : k.1 = m
        · rw [show k = ⟨m, by omega⟩ from Fin.ext hkm]; exact updateCorePair_vert_curr T m hm _
            ((isOrthonormalCols_econQRQ _).mul (isOrthonormalCols_lowRankFactorQ _ _)) _
        · exact (updateCorePair_other_cores T m hm _ _ _ k hkm (by omega)).1
            (horth k (by omega))) rfl
    have hr0 := updateBondRank_of_ne r m hm step.1 (i := 0) (j := 0)
    have hrd := updateBondRank_of_ne r m hm step.1 (i := Fin.last d) (j := Fin.last d)
    refine ⟨hrec.1, hrec.2.1.trans hr0, hrec.2.2.1.trans hrd,
      fun ℓ hsel hle j hj0 hjd ↦ hrec.2.2.2 ℓ hsel (fun i hi0 him ↦ ?_) j hj0 hjd⟩
    by_cases him' : i.1 = m + 1
    · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext him', updateBondRank_apply, Function.update_self]
      exact hsel m hm _
    · rw [updateBondRank_apply, Function.update_of_ne (Fin.ne_of_val_ne him')]
      exact hle i hi0 (by omega)
  · exact ⟨isLeftOrthogonalTT_iff.mpr fun k hk ↦ horth k (by omega), rfl, rfl,
      fun _ _ hle j hj0 _ ↦ hle j hj0 (by omega)⟩
/-- Every output bond rank of `compressLRAux` is at most the corresponding input bond rank. -/
theorem compressLRAux_rank_le {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d) (m : ℕ)
    (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ) (j : Fin (d + 1)) :
    (compressLRAux n sel m r T).1 j ≤ r j := by
  obtain ⟨s, hs⟩ : ∃ s, d - m = s := ⟨_, rfl⟩
  induction s using Nat.strong_induction_on generalizing m r T with | ind s ih => ?_
  rw [compressLRAux]
  split_ifs with hm
  · let Vm := coreVertUnfold T m (by omega)
    let step := sel ⟨m, by omega⟩ (econQRR Vm)
    let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
    have hrec := ih (d - (m + 1)) (by omega) (m + 1) _ (updateCorePair T m hm step.1
      (econQRQ Vm * Uk) (Ukᵀ * step.2.1 * coreHorizUnfold T (m + 1) hm)) rfl
    refine hrec.trans ?_
    by_cases hjm : j.1 = m + 1
    · rw [updateBondRank_self r m hm step.1 hjm]
      have ha : step.1 ≤ r ⟨m + 1, by omega⟩ := step.2.2.1.trans (Nat.min_le_right _ _)
      exact (congr_arg r (Fin.ext hjm.symm) : r ⟨m + 1, _⟩ = r j) ▸ ha
    · rw [updateBondRank_of_ne r m hm step.1 ⟨hjm, rfl⟩]
  · exact le_rfl
/-- Fixed-rank SVD selector keeping `min a (ℓ (m + 1))` singular components. -/
@[nolint defsWithUnderscore]
noncomputable def fixedRankSelector {d : ℕ} (ℓ : Fin (d + 1) → ℕ) : LocalRankSelector d :=
  fun m {_ _} M ↦
    ⟨min _ (ℓ m.succ), ⟨M.truncatedSVD _, Nat.min_le_left _ _, rank_truncatedSVD_le _ _⟩⟩
theorem fixedRankSelector_fst {d : ℕ} (ℓ : Fin (d + 1) → ℕ) (m : Fin d) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) :
    (fixedRankSelector ℓ m M).1 = min a (ℓ m.succ) := by rfl
theorem fixedRankSelector_snd {d : ℕ} (ℓ : Fin (d + 1) → ℕ) (m : Fin d) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) :
    ((fixedRankSelector ℓ m M).2 : Matrix (Fin a) (Fin b) ℝ) =
      M.truncatedSVD (min a (ℓ m.succ)) := by rfl
section FixedRank
variable (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
/-- Output bond-rank profile of fixed-rank classical TT-rounding. -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingFixedRankProfile : Fin (d + 1) → ℕ :=
  (compressLRAux n (fixedRankSelector ℓ) 0 (orthRLRank n r T) (orthogonalizeRL T)).1
theorem ttRoundingFixedRankProfile_def : ttRoundingFixedRankProfile T ℓ =
    (compressLRAux n (fixedRankSelector ℓ) 0 (orthRLRank n r T) (orthogonalizeRL T)).1 := by rfl
/-- Deterministic fixed-rank TT-rounding using `orthogonalizeRL` and `Matrix.truncatedSVD`. -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingFixedRank : TTDecomposition d n (ttRoundingFixedRankProfile T ℓ) ℝ :=
  (compressLRAux n (fixedRankSelector ℓ) 0 (orthRLRank n r T) (orthogonalizeRL T)).2
theorem ttRoundingFixedRank_sigma_eq :
    (⟨ttRoundingFixedRankProfile T ℓ, ttRoundingFixedRank T ℓ⟩ :
      Σ r', TTDecomposition d n r' ℝ) =
      compressLRAux n (fixedRankSelector ℓ) 0 (orthRLRank n r T) (orthogonalizeRL T) := by rfl
@[simp, grind =] theorem ttRoundingFixedRankProfile_zero :
    ttRoundingFixedRankProfile T ℓ 0 = r 0 :=
  ((compressLRAux_spec n _ 0 _ (orthogonalizeRL T) fun _ _ ↦ by omega).2.1).trans
    (orthRLRank_zero T)
@[simp, grind =] theorem ttRoundingFixedRankProfile_last :
    ttRoundingFixedRankProfile T ℓ (Fin.last d) = r (Fin.last d) :=
  ((compressLRAux_spec n _ 0 _ (orthogonalizeRL T) fun _ _ ↦ by omega).2.2.1).trans
    (orthRLRank_last T)
instance instNeZeroTTFixedRankZero [NeZero (r 0)] :
    NeZero (ttRoundingFixedRankProfile T ℓ 0) :=
  ⟨ttRoundingFixedRankProfile_zero T ℓ ▸ NeZero.ne (r 0)⟩
instance instNeZeroTTFixedRankLast [NeZero (r (Fin.last d))] :
    NeZero (ttRoundingFixedRankProfile T ℓ (Fin.last d)) :=
  ⟨ttRoundingFixedRankProfile_last T ℓ ▸ NeZero.ne (r (Fin.last d))⟩
/-- Classical fixed-rank TT-rounding produces a left-orthogonal TT decomposition. -/
theorem isLeftOrthogonalTT_ttRoundingFixedRank : IsLeftOrthogonalTT (ttRoundingFixedRank T ℓ) :=
  (compressLRAux_spec n _ 0 _ (orthogonalizeRL T) fun _ _ ↦ by omega).1
/-- Every interior bond rank of `ttRoundingFixedRank T ℓ` is bounded by the target rank `ℓ j`. -/
theorem ttRoundingFixedRank_rank_le (j : Fin (d + 1)) (hj0 : 0 < j.1) (hjd : j.1 < d) :
    ttRoundingFixedRankProfile T ℓ j ≤ ℓ j :=
  (compressLRAux_spec n _ 0 _ (orthogonalizeRL T) fun _ _ ↦ by omega).2.2.2 ℓ
    (fun _ _ {_ _} _ ↦ Nat.min_le_right _ _) (fun _ _ _ ↦ by omega) j hj0 hjd
/-- Every bond rank of `ttRoundingFixedRank T ℓ` is bounded by `orthRLRank n r T j ≤ r j`. -/
theorem ttRoundingFixedRank_rank_le_input (j : Fin (d + 1)) :
    ttRoundingFixedRankProfile T ℓ j ≤ r j :=
  (compressLRAux_rank_le n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
    (orthogonalizeRL T) j).trans (orthRLRank_le T j)
end FixedRank
/-- Spectral-cutoff SVD selector keeping singular values at least `τ`. -/
@[nolint defsWithUnderscore]
noncomputable def tolSelector {d : ℕ} (τ : ℝ) : LocalRankSelector d := fun _ {_ _} M ↦
  let Rhat := M.truncSvdTol τ
  ⟨Rhat.rank, ⟨Rhat, by simpa using rank_le_card_height Rhat, le_rfl⟩⟩
theorem tolSelector_fst {d : ℕ} (τ : ℝ) (m : Fin d) {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (tolSelector τ m M).1 = (M.truncSvdTol τ).rank := by rfl
theorem tolSelector_snd {d : ℕ} (τ : ℝ) (m : Fin d) {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    ((tolSelector τ m M).2 : Matrix (Fin a) (Fin b) ℝ) = M.truncSvdTol τ := by rfl
/-- Frobenius-tail SVD selector choosing minimum rank with squared tail error `≤ (max τ 0)^2`. -/
@[nolint defsWithUnderscore]
noncomputable def frobTolSelector {d : ℕ} (τ : ℝ) : LocalRankSelector d := fun _ {_ _} M ↦
  let Rhat := frobTruncSVD M τ
  ⟨frobTruncRank M τ, ⟨Rhat,
    by simpa using (frobTruncRank_le_rank M τ).trans (rank_le_card_height M),
    (rank_frobTruncSVD_eq M τ).le⟩⟩
theorem frobTolSelector_fst {d : ℕ} (τ : ℝ) (m : Fin d) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) :
    (frobTolSelector τ m M).1 = frobTruncRank M τ := by rfl
theorem frobTolSelector_snd {d : ℕ} (τ : ℝ) (m : Fin d) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) :
    ((frobTolSelector τ m M).2 : Matrix (Fin a) (Fin b) ℝ) = frobTruncSVD M τ := by rfl
section FixedTol
variable [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r ℝ) (ε : ℝ)
/-- Output bond-rank profile of fixed-precision classical TT-rounding. -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingProfile : Fin (d + 1) → ℕ :=
  (compressLRAux n (tolSelector (ttRoundingThreshold (frobeniusNorm T.eval) ε d)) 0
    (orthRLRank n r T) (orthogonalizeRL T)).1
theorem ttRoundingProfile_def : ttRoundingProfile T ε =
    (compressLRAux n (tolSelector (ttRoundingThreshold (frobeniusNorm T.eval) ε d)) 0
      (orthRLRank n r T) (orthogonalizeRL T)).1 := by rfl
/-- Deterministic fixed-precision TT-rounding at threshold `τ = ε * ‖X‖ / √(d - 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def ttRounding : TTDecomposition d n (ttRoundingProfile T ε) ℝ :=
  (compressLRAux n (tolSelector (ttRoundingThreshold (frobeniusNorm T.eval) ε d)) 0
    (orthRLRank n r T) (orthogonalizeRL T)).2
theorem ttRounding_sigma_eq :
    (⟨ttRoundingProfile T ε, ttRounding T ε⟩ : Σ r', TTDecomposition d n r' ℝ) =
      compressLRAux n (tolSelector (ttRoundingThreshold (frobeniusNorm T.eval) ε d)) 0
        (orthRLRank n r T) (orthogonalizeRL T) := by rfl
@[simp, grind =] theorem ttRoundingProfile_zero : ttRoundingProfile T ε 0 = r 0 :=
  ((compressLRAux_spec n _ 0 _ (orthogonalizeRL T) fun _ _ ↦ by omega).2.1).trans
    (orthRLRank_zero T)
@[simp, grind =] theorem ttRoundingProfile_last :
    ttRoundingProfile T ε (Fin.last d) = r (Fin.last d) :=
  ((compressLRAux_spec n _ 0 _ (orthogonalizeRL T) fun _ _ ↦ by omega).2.2.1).trans
    (orthRLRank_last T)
instance instNeZeroTTProfileZero : NeZero (ttRoundingProfile T ε 0) :=
  ⟨ttRoundingProfile_zero T ε ▸ NeZero.ne (r 0)⟩
instance instNeZeroTTProfileLast : NeZero (ttRoundingProfile T ε (Fin.last d)) :=
  ⟨ttRoundingProfile_last T ε ▸ NeZero.ne (r (Fin.last d))⟩
/-- Classical fixed-precision TT-rounding produces a left-orthogonal TT decomposition. -/
theorem isLeftOrthogonalTT_ttRounding : IsLeftOrthogonalTT (ttRounding T ε) :=
  (compressLRAux_spec n _ 0 _ (orthogonalizeRL T) fun _ _ ↦ by omega).1
/-- Every bond rank of `ttRounding T ε` is bounded by `r j`. -/
theorem ttRounding_rank_le (j : Fin (d + 1)) : ttRoundingProfile T ε j ≤ r j :=
  (compressLRAux_rank_le n _ 0 (orthRLRank n r T) (orthogonalizeRL T) j).trans (orthRLRank_le T j)
/-- Output bond-rank profile of Frobenius-tail classical TT-rounding (Algorithm 1). -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingFrobProfile : Fin (d + 1) → ℕ :=
  (compressLRAux n (frobTolSelector (ttRoundingThreshold (frobeniusNorm T.eval) ε d)) 0
    (orthRLRank n r T) (orthogonalizeRL T)).1
theorem ttRoundingFrobProfile_def : ttRoundingFrobProfile T ε =
    (compressLRAux n (frobTolSelector (ttRoundingThreshold (frobeniusNorm T.eval) ε d)) 0
      (orthRLRank n r T) (orthogonalizeRL T)).1 := by rfl
/-- Frobenius-tail fixed-precision TT-rounding (Algorithm 1) achieving `‖X - Y‖_F ≤ ε ‖X‖`. -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingFrob : TTDecomposition d n (ttRoundingFrobProfile T ε) ℝ :=
  (compressLRAux n (frobTolSelector (ttRoundingThreshold (frobeniusNorm T.eval) ε d)) 0
    (orthRLRank n r T) (orthogonalizeRL T)).2
theorem ttRoundingFrob_sigma_eq :
    (⟨ttRoundingFrobProfile T ε, ttRoundingFrob T ε⟩ : Σ r', TTDecomposition d n r' ℝ) =
      compressLRAux n (frobTolSelector (ttRoundingThreshold (frobeniusNorm T.eval) ε d)) 0
        (orthRLRank n r T) (orthogonalizeRL T) := by rfl
@[simp, grind =] theorem ttRoundingFrobProfile_zero : ttRoundingFrobProfile T ε 0 = r 0 :=
  ((compressLRAux_spec n _ 0 _ (orthogonalizeRL T) fun _ _ ↦ by omega).2.1).trans
    (orthRLRank_zero T)
@[simp, grind =] theorem ttRoundingFrobProfile_last :
    ttRoundingFrobProfile T ε (Fin.last d) = r (Fin.last d) :=
  ((compressLRAux_spec n _ 0 _ (orthogonalizeRL T) fun _ _ ↦ by omega).2.2.1).trans
    (orthRLRank_last T)
instance instNeZeroTTFrobZero : NeZero (ttRoundingFrobProfile T ε 0) :=
  ⟨ttRoundingFrobProfile_zero T ε ▸ NeZero.ne (r 0)⟩
instance instNeZeroTTFrobLast : NeZero (ttRoundingFrobProfile T ε (Fin.last d)) :=
  ⟨ttRoundingFrobProfile_last T ε ▸ NeZero.ne (r (Fin.last d))⟩
/-- Frobenius-tail classical TT-rounding produces a left-orthogonal TT decomposition. -/
theorem isLeftOrthogonalTT_ttRoundingFrob : IsLeftOrthogonalTT (ttRoundingFrob T ε) :=
  (compressLRAux_spec n _ 0 _ (orthogonalizeRL T) fun _ _ ↦ by omega).1
/-- Every bond rank of `ttRoundingFrob T ε` is bounded by `r j`. -/
theorem ttRoundingFrob_rank_le (j : Fin (d + 1)) : ttRoundingFrobProfile T ε j ≤ r j :=
  (compressLRAux_rank_le n _ 0 (orthRLRank n r T) (orthogonalizeRL T) j).trans (orthRLRank_le T j)
end FixedTol
end OrthogonalizeAndRounding

/-! ### 2. Randomized and adaptive range finder (Algorithm 2 and Equation (2.5)) -/

section RangeFinder
section AppendCols
variable {m R : Type*} {r s : ℕ} (A : Matrix m (Fin r) R) (B : Matrix m (Fin s) R)
/-- Horizontal block concatenation `[A | B] : Matrix m (Fin (r + s)) R` of two matrices. -/
@[nolint defsWithUnderscore]
def appendCols : Matrix m (Fin (r + s)) R :=
  of fun i j ↦ Fin.addCases (fun j₁ ↦ A i j₁) (fun j₂ ↦ B i j₂) j
theorem appendCols_def :
    appendCols A B = of fun i j ↦ Fin.addCases (fun j₁ ↦ A i j₁) (fun j₂ ↦ B i j₂) j := by rfl
@[simp, grind =] theorem appendCols_castAdd (i : m) (j : Fin r) :
    appendCols A B i (Fin.castAdd s j) = A i j := by simp [appendCols]
@[simp, grind =] theorem appendCols_natAdd (i : m) (j : Fin s) :
    appendCols A B i (Fin.natAdd r j) = B i j := by simp [appendCols]
end AppendCols
/-- Reshape a flat sample `ω : n × k → ℝ` into `Matrix n k ℝ`. -/
@[nolint defsWithUnderscore]
def gaussianSketchMatrix {n k : Type*} (ω : n × k → ℝ) : Matrix n k ℝ := of fun j c ↦ ω (j, c)
theorem gaussianSketchMatrix_def {n k : Type*} (ω : n × k → ℝ) :
    gaussianSketchMatrix ω = of fun j c ↦ ω (j, c) := by rfl
@[simp, grind =] theorem gaussianSketchMatrix_apply {n k : Type*} (ω : n × k → ℝ) (j : n)
    (c : k) : gaussianSketchMatrix ω j c = ω (j, c) := by rfl
variable {m n k b : Type*} [Fintype m] [Fintype n] [Fintype k]
section RandRF
variable {ℓ : ℕ} (X : Matrix m n ℝ) (Ω : Matrix n (Fin ℓ) ℝ) (hℓ : ℓ ≤ Fintype.card m)
/-- Fixed-rank randomized range finder `Q = thinQRQ (X * Ω) hℓ`. -/
@[nolint defsWithUnderscore]
noncomputable def randRangeFinder : Matrix m (Fin ℓ) ℝ := thinQRQ (X * Ω) hℓ
theorem randRangeFinder_def : randRangeFinder X Ω hℓ = thinQRQ (X * Ω) hℓ := by rfl
@[simp, grind =] theorem randRangeFinder_apply (i : m) (j : Fin ℓ) :
    randRangeFinder X Ω hℓ i j = thinQRQ (X * Ω) hℓ i j := by rfl
theorem isOrthonormalCols_randRangeFinder : (randRangeFinder X Ω hℓ).IsOrthonormalCols :=
  isOrthonormalCols_thinQRQ (X * Ω) hℓ
@[simp, grind =] theorem transpose_randRangeFinder_mul_self :
    (randRangeFinder X Ω hℓ)ᵀ * randRangeFinder X Ω hℓ = 1 :=
  isOrthonormalCols_iff.mp (isOrthonormalCols_randRangeFinder X Ω hℓ)
end RandRF
/-- Exact recovery of `X` by `randRangeFinder` whenever `colRange X ≤ colRange (X * Ω)`. -/
theorem randRangeFinder_proj_eq_self_of_colRange_le {ℓ : ℕ} {X : Matrix m n ℝ}
    {Ω : Matrix n (Fin ℓ) ℝ} (hℓ : ℓ ≤ Fintype.card m) (hcol : colRange X ≤ colRange (X * Ω)) :
    randRangeFinder X Ω hℓ * (randRangeFinder X Ω hℓ)ᵀ * X = X :=
  mul_transpose_mul_eq_self_of_colRange_le (isOrthonormalCols_randRangeFinder X Ω hℓ)
    (hcol.trans (colRange_le_colRange_thinQRQ (X * Ω) hℓ))
/-- Pythagorean Frobenius-norm decomposition under orthogonal column projection `Q * Qᵀ`. -/
theorem frobenius_norm_sq_eq_proj_add_sub [DecidableEq k] (X : Matrix m n ℝ) {Q : Matrix m k ℝ}
    (hQ : Q.IsOrthonormalCols) : ‖X‖ ^ 2 = ‖Q * Qᵀ * X‖ ^ 2 + ‖X - Q * Qᵀ * X‖ ^ 2 := by
  have hsub := hQ.frobenius_norm_sq_sub_mul X (Qᵀ * X)
  have hiso := hQ.frobenius_norm_mul_left (Qᵀ * X); rw [← Matrix.mul_assoc] at hsub hiso
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, ← hiso] at hsub; linarith
section ResidualSketch
variable (X : Matrix m n ℝ) (Q : Matrix m k ℝ) (Ω : Matrix n b ℝ)
/-- Blocked residual sketch `S = X * Ω - Q * (Qᵀ * (X * Ω))` in the adaptive range finder. -/
@[nolint defsWithUnderscore]
def residualSketch : Matrix m b ℝ := X * Ω - Q * (Qᵀ * (X * Ω))
theorem residualSketch_def : residualSketch X Q Ω = X * Ω - Q * (Qᵀ * (X * Ω)) := by rfl
@[simp, grind =] theorem residualSketch_apply (i : m) (j : b) :
    residualSketch X Q Ω i j = (X * Ω) i j - (Q * (Qᵀ * (X * Ω))) i j := by rfl
end ResidualSketch
/-- Operator-projection form `residualSketch X Q Ω = (1 - Q * Qᵀ) * X * Ω`. -/
theorem residualSketch_eq_one_sub_proj_mul [DecidableEq m] (X : Matrix m n ℝ) (Q : Matrix m k ℝ)
    (Ω : Matrix n b ℝ) : residualSketch X Q Ω = (1 - Q * Qᵀ) * X * Ω := by
  rw [residualSketch_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc]
section AdapStep
variable {r s : ℕ} (X : Matrix m n ℝ) (Q : Matrix m (Fin r) ℝ) (Ω : Matrix n (Fin s) ℝ)
  (hs : s ≤ Fintype.card m)
/-- Single basis-enrichment iteration `[Q | thinQRQ (residualSketch X Q Ω) hs]`. -/
@[nolint defsWithUnderscore]
noncomputable def adapRangeFinderStep : Matrix m (Fin (r + s)) ℝ :=
  appendCols Q (thinQRQ (residualSketch X Q Ω) hs)
theorem adapRangeFinderStep_def :
    adapRangeFinderStep X Q Ω hs = appendCols Q (thinQRQ (residualSketch X Q Ω) hs) := by rfl
@[simp, grind =] theorem adapRangeFinderStep_apply (i : m) (j : Fin (r + s)) :
    adapRangeFinderStep X Q Ω hs i j = appendCols Q (thinQRQ (residualSketch X Q Ω) hs) i j := by
  rfl
/-- `adapRangeFinderStep` spans the join of the existing basis `Q` and the new sketch `X * Ω`. -/
theorem colRange_le_adapRangeFinderStep :
    colRange Q ⊔ colRange (X * Ω) ≤ colRange (adapRangeFinderStep X Q Ω hs) := by
  have hQ : colRange Q ≤ colRange (adapRangeFinderStep X Q Ω hs) := fun _ hv ↦ by
    obtain ⟨c, rfl⟩ := mem_colRange_iff.mp hv; exact mem_colRange_iff.mpr ⟨Fin.addCases c 0,
      by ext; simp [adapRangeFinderStep, mulVec, dotProduct, Fin.sum_univ_add]⟩
  have hQ1 : colRange (thinQRQ (residualSketch X Q Ω) hs) ≤
      colRange (adapRangeFinderStep X Q Ω hs) := fun _ hv ↦ by
    obtain ⟨c, rfl⟩ := mem_colRange_iff.mp hv; exact mem_colRange_iff.mpr ⟨Fin.addCases 0 c,
      by ext; simp [adapRangeFinderStep, mulVec, dotProduct, Fin.sum_univ_add]⟩
  refine sup_le hQ fun _ hv ↦ ?_; obtain ⟨c, rfl⟩ := mem_colRange_iff.mp hv
  rw [show (X * Ω) *ᵥ c = Q *ᵥ ((Qᵀ * (X * Ω)) *ᵥ c) + residualSketch X Q Ω *ᵥ c by
    simp [residualSketch_def, sub_mulVec, mulVec_mulVec]]
  exact Submodule.add_mem _ (hQ (mem_colRange_iff.mpr ⟨_, rfl⟩))
    (hQ1 (colRange_le_colRange_thinQRQ _ hs (mem_colRange_iff.mpr ⟨c, rfl⟩)))
end AdapStep
/-- When the residual sketch has full column rank `s`, `adapRangeFinderStep` preserves
orthonormal columns. -/
theorem isOrthonormalCols_adapRangeFinderStep {r s : ℕ} {X : Matrix m n ℝ}
    {Q : Matrix m (Fin r) ℝ} {Ω : Matrix n (Fin s) ℝ} (hs : s ≤ Fintype.card m)
    (hQ : Q.IsOrthonormalCols) (hrank : (residualSketch X Q Ω).rank = s) :
    (adapRangeFinderStep X Q Ω hs).IsOrthonormalCols := by
  let S := residualSketch X Q Ω; let Q1 := thinQRQ S hs
  have hQ1 := isOrthonormalCols_thinQRQ S hs
  have hQS : Qᵀ * S = 0 := by
    simp [S, residualSketch_def, Matrix.mul_sub, ← Matrix.mul_assoc, isOrthonormalCols_iff.mp hQ]
  have hcol_eq : colRange S = colRange Q1 := Submodule.eq_of_le_of_finrank_eq
    (colRange_le_colRange_thinQRQ S hs) (by
      rw [colRange_def, colRange_def]
      exact hrank.trans (hQ1.rank_eq_card.trans (Fintype.card_fin s)).symm)
  have hQQ1 : Qᵀ * Q1 = 0 := by
    ext i j; obtain ⟨c, hc⟩ := mem_colRange_iff.mp
      (hcol_eq.symm ▸ mem_colRange_iff.mpr ⟨Pi.single j 1, mulVec_single_one Q1 j⟩)
    have h0 : (Qᵀ *ᵥ (S *ᵥ c)) i = 0 := by rw [mulVec_mulVec, hQS, zero_mulVec, Pi.zero_apply]
    rw [hc] at h0; simpa [Matrix.mul_apply, mulVec, dotProduct] using h0
  rw [isOrthonormalCols_iff]; ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · simpa [adapRangeFinderStep, Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (isOrthonormalCols_iff.mp hQ) i₁) j₁
  · simpa [adapRangeFinderStep, Matrix.mul_apply, one_apply_ne (Fin.ne_of_val_ne (by simp; omega) :
      Fin.castAdd s i₁ ≠ Fin.natAdd r j₂)] using congr_fun (congr_fun hQQ1 i₁) j₂
  · simpa [adapRangeFinderStep, Matrix.mul_apply, mul_comm, one_apply_ne (Fin.ne_of_val_ne
      (by simp; omega) : Fin.natAdd r i₂ ≠ Fin.castAdd s j₁)] using congr_fun (congr_fun hQQ1 j₁) i₂
  · simpa [adapRangeFinderStep, Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (isOrthonormalCols_iff.mp hQ1) i₂) j₂
/-- **Unbiasedness of standard Gaussian Frobenius norm estimator**: for `s ≥ 1` and any matrix `A`,
`𝔼[(1 / s) ‖A * Ω‖_F^2] = ‖A‖_F^2` under i.i.d. `𝒩(0, 1)` entries. -/
theorem gaussian_sketch_frobenius_sq_unbiased {s : ℕ} (hs : 1 ≤ s) (A : Matrix m n ℝ) :
    ∫ ω, (1 / (s : ℝ)) * ‖A * gaussianSketchMatrix ω‖ ^ 2
        ∂(Measure.pi fun _ : n × Fin s ↦ gaussianReal 0 1) = ‖A‖ ^ 2 := by
  classical
  let ν : n × Fin s → Measure ℝ := fun _ ↦ gaussianReal 0 1; let μ := Measure.pi ν
  let g (q : m × Fin s × n × n) (ω : n × Fin s → ℝ) : ℝ :=
    (A q.1 q.2.2.1 * A q.1 q.2.2.2) * (ω (q.2.2.1, q.2.1) * ω (q.2.2.2, q.2.1))
  have hmp (p) := measurePreserving_eval ν p
  have hL2 (p) : MemLp (Function.eval p) 2 μ :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (hmp p)
  have hmeas (p) := (measurable_pi_apply p).aemeasurable (μ := μ)
  have hmean0 (p) : ∫ ω, ω p ∂μ = 0 := by
    rw [← integral_map (hmeas p) continuous_id'.aestronglyMeasurable, (hmp p).map_eq,
      integral_id_gaussianReal]
  have hsq1 (p) : ∫ ω, ω p * ω p ∂μ = 1 := by
    simpa [sq] using (integral_map (hmeas p) (continuous_pow 2).aestronglyMeasurable).symm.trans
      (by rw [(hmp p).map_eq, TauCeti.Probability.integral_sq_gaussianReal]; norm_num)
  have hindep := iIndepFun_pi (μ := ν) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hcov (p₁ p₂) : ∫ ω, ω p₁ * ω p₂ ∂μ = if p₁ = p₂ then 1 else 0 := by
    by_cases hp : p₁ = p₂
    · subst hp; simp [hsq1]
    · simp only [hp, ↓reduceIte]; rw [(hindep.indepFun hp).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply p₁).aestronglyMeasurable
        (measurable_pi_apply p₂).aestronglyMeasurable, hmean0, zero_mul]
  have hexp (ω) : ‖A * gaussianSketchMatrix ω‖ ^ 2 = ∑ q, g q ω := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [g, Fintype.sum_prod_type, Matrix.mul_apply, gaussianSketchMatrix_apply,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  change ∫ ω, (1 / (s : ℝ)) * ‖A * gaussianSketchMatrix ω‖ ^ 2 ∂μ = ‖A‖ ^ 2
  rw [integral_const_mul]; simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun q _ ↦
    ((hL2 (q.2.2.1, q.2.1)).integrable_mul (hL2 (q.2.2.2, q.2.1))).const_mul _]
  simp only [g, integral_const_mul, hcov, Fintype.sum_prod_type]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (∑ i : m, ∑ c : Fin s, ∑ j₁ : n, ∑ j₂ : n,
      A i j₁ * A i j₂ * if (j₁, c) = (j₂, c) then (1 : ℝ) else 0) = (s : ℝ) * ‖A‖ ^ 2 by
    simp [Prod.ext_iff, mul_ite, ← Finset.mul_sum, ← frobenius_real_inner_eq_sum_mul]]
  field_simp [hs_ne]
/-- **Equation (2.5)**: `(1 / s) ‖(1 - Q * Qᵀ) * X * Ω‖_F^2` is an unbiased estimator of the
squared Frobenius residual `‖X - Q * Qᵀ * X‖_F^2`. -/
theorem gaussian_residual_norm_sq_unbiased [DecidableEq m] {s : ℕ} (hs : 1 ≤ s) (X : Matrix m n ℝ)
    (Q : Matrix m k ℝ) : ∫ ω, (1 / (s : ℝ)) * ‖(1 - Q * Qᵀ) * X * gaussianSketchMatrix ω‖ ^ 2
      ∂(Measure.pi fun _ : n × Fin s ↦ gaussianReal 0 1) = ‖X - Q * Qᵀ * X‖ ^ 2 := by
  rw [← show (1 - Q * Qᵀ) * X = X - Q * Qᵀ * X by rw [Matrix.sub_mul, Matrix.one_mul]]
  exact gaussian_sketch_frobenius_sq_unbiased hs ((1 - Q * Qᵀ) * X)
end RangeFinder

end Papers.arxiv_2511_03598
