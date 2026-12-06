module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Cutforth, Tiffany Fan, Tony Zahtila,
   Alireza Doostan, Eric Darve, "Bi-fidelity Interpolative Decomposition for Multimodal Data",
   arXiv:2509.12243 (v1), https://arxiv.org/abs/2509.12243. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12243.DeterministicID
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear-Operator Exact Recovery and Perturbation Bounds for Bi-Fidelity ID

This module formalizes under standard Lean axioms the linear low-fidelity operator analysis
(`L = T * H`) from Appendix B of Cutforth, Fan, Zahtila, Doostan, and Darve
(`arXiv:2509.12243v1`), covering exact rank-`r` interpolative decomposition recovery and
approximate rank-`r` Frobenius and spectral perturbation bounds:

1. **Exact rank-`r` ID existence and linear-operator characterizations**: Cramer existence of a
   rank-`r` interpolative decomposition, necessary and sufficient full-column-rank conditions on
   `skeletonMatrix L J` for exact recovery via Moore–Penrose (`pinv`), normal equations, and
   uniqueness of exact interpolation rules, the necessary rank inequality `H.rank ≤ T.rank`, and
   non-degenerate `2 × 2` / `3 × 3` witnesses.
2. **Approximate linear-operator error bounds**: residual intertwining under `L = T * H`,
   product- and division-form Frobenius lower bounds, invertible-operator Frobenius and spectral
   `ℓ₂` upper bounds, and a `3 × 3` witness exhibiting strictly positive simultaneous bounds.

## Main declarations

- Exact linear-operator recovery:
  `Papers.«arxiv-2509.12243».exists_isInterpolativeDecomp_of_rank_eq`,
  `Papers.«arxiv-2509.12243».exists_isExactID_of_rank_eq`,
  `Papers.«arxiv-2509.12243».prop_linear_op_pinv_eq_iff`,
  `Papers.«arxiv-2509.12243».prop_linear_op_gram_inv_eq_iff`,
  `Papers.«arxiv-2509.12243».prop_linear_op_pinv_eq_iff_mulVec_injective`,
  `Papers.«arxiv-2509.12243».exists_ne_isExactID_of_rank_lt`,
  `Papers.«arxiv-2509.12243».prop_linear_op_unique_interp_iff`,
  `Papers.«arxiv-2509.12243».isExactID_pinv_mul_of_skeleton_rank_eq`,
  `Papers.«arxiv-2509.12243».rank_skeletonMatrix_eq_of_linear_op_full_col_rank`,
  `Papers.«arxiv-2509.12243».isExactID_low_pinv_of_linear_op_full_col_rank`,
  `Papers.«arxiv-2509.12243».bifidelityApprox_eq_of_linear_op_full_col_rank`,
  `Papers.«arxiv-2509.12243».bifidelityApprox_pinv_eq_of_linear_op_full_col_rank`,
  `Papers.«arxiv-2509.12243».rank_le_rank_op_of_skeleton_full_rank`,
  `Papers.«arxiv-2509.12243».exists_rank_le_op_not_skeleton_full_rank_fin_two`,
  `Papers.«arxiv-2509.12243».exists_exact_linear_op_bifidelity_witness_fin_three`.
- Approximate operator error bounds:
  `Papers.«arxiv-2509.12243».idApprox_mul_sub_eq_mul_bifidelityApprox_sub`,
  `Papers.«arxiv-2509.12243».frobenius_sub_lowFidelity_le_opNorm_mul`,
  `Papers.«arxiv-2509.12243».opNorm_toEuclideanLin_pos_of_ne_zero`,
  `Papers.«arxiv-2509.12243».div_opNorm_frobenius_sub_lowFidelity_le`,
  `Papers.«arxiv-2509.12243».frobenius_sub_highFidelity_le_inv_opNorm_mul`,
  `Papers.«arxiv-2509.12243».l2_opNorm_sub_highFidelity_le_inv_opNorm_mul`,
  `Papers.«arxiv-2509.12243».exists_approx_linear_op_bounds_fin_three`.

## Source correspondence

- `sections/A-appendix.tex`, Appendix B (lines 42–85):
  - Rank-`r` ID existence (`H = H_r C_H`, line 44): `exists_isInterpolativeDecomp_of_rank_eq`,
    `exists_isExactID_of_rank_eq`.
  - Proposition and proof (`C_L = C_H ↔` full column rank of `L_r`, lines 46–71):
    `prop_linear_op_pinv_eq_iff`, `prop_linear_op_gram_inv_eq_iff`,
    `prop_linear_op_pinv_eq_iff_mulVec_injective`, `exists_ne_isExactID_of_rank_lt`,
    `prop_linear_op_unique_interp_iff`, `isExactID_pinv_mul_of_skeleton_rank_eq`,
    `rank_skeletonMatrix_eq_of_linear_op_full_col_rank`,
    `isExactID_low_pinv_of_linear_op_full_col_rank`,
    `bifidelityApprox_eq_of_linear_op_full_col_rank`,
    `bifidelityApprox_pinv_eq_of_linear_op_full_col_rank`,
    `exists_exact_linear_op_bifidelity_witness_fin_three`.
  - Necessary but insufficient operator-rank condition (`rank(T) ≥ rank(H)`, line 73):
    `rank_le_rank_op_of_skeleton_full_rank`, `exists_rank_le_op_not_skeleton_full_rank_fin_two`.
  - Approximate regime (`rank(H) > r`) lower and upper Frobenius error bounds (lines 75–84):
    `idApprox_mul_sub_eq_mul_bifidelityApprox_sub`, `frobenius_sub_lowFidelity_le_opNorm_mul`,
    `opNorm_toEuclideanLin_pos_of_ne_zero`, `div_opNorm_frobenius_sub_lowFidelity_le`,
    `frobenius_sub_highFidelity_le_inv_opNorm_mul`,
    `l2_opNorm_sub_highFidelity_le_inv_opNorm_mul`,
    `exists_approx_linear_op_bounds_fin_three`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2509_12243

/-! ### 1. Exact Rank-`r` ID Existence and Linear-Operator Characterizations -/

section LinearOperatorExactID

/-- Maximum-volume Cramer existence of an exact rank-`r` interpolative decomposition: every real
matrix `H : Matrix mH n ℝ` of rank `r` admits an injective column map `J : Fin r → n` and an
interpolation matrix `C_H : Matrix (Fin r) n ℝ` such that `IsInterpolativeDecomp H J C_H` holds
(`idApprox H J C_H = H`, `C_H.submatrix id J = 1`, `∀ i j, |C_H i j| ≤ 1`) and
`(skeletonMatrix H J).rank = r`. -/
theorem exists_isInterpolativeDecomp_of_rank_eq {mH n : Type*} [Fintype n] {r : ℕ}
    (H : Matrix mH n ℝ) (hRank : H.rank = r) :
    ∃ (J : Fin r → n) (C_H : Matrix (Fin r) n ℝ),
      IsInterpolativeDecomp H J C_H ∧ (skeletonMatrix H J).rank = r :=
  Matrix.exists_isInterpolativeDecomp_of_rank_eq H hRank

/-- Every matrix `H : Matrix mH n ℝ` of rank `r` admits an injective column selection
`J : Fin r → n` and interpolation matrix `C_H : Matrix (Fin r) n ℝ` with `C_H.submatrix id J = 1`,
`(skeletonMatrix H J).rank = r`, `IsExactID H J C_H`, and `∀ i j, |C_H i j| ≤ 1`. -/
theorem exists_isExactID_of_rank_eq {mH n : Type*} [Fintype n] {r : ℕ}
    (H : Matrix mH n ℝ) (hRank : H.rank = r) :
    ∃ (J : Fin r → n) (C_H : Matrix (Fin r) n ℝ),
      Function.Injective J ∧ C_H.submatrix id J = 1 ∧ (skeletonMatrix H J).rank = r ∧
        IsExactID H J C_H ∧ ∀ i j, |C_H i j| ≤ 1 := by
  obtain ⟨J, C_H, ⟨hEx, hInj, hSub, hBd⟩, hSkel⟩ := exists_isInterpolativeDecomp_of_rank_eq H hRank
  exact ⟨J, C_H, hInj, hSub, hSkel, hEx, hBd⟩

private lemma skeletonMatrix_mul_interp_eq {mL mH n : Type*} {r : ℕ} [Fintype mH]
    {H : Matrix mH n ℝ} {T : Matrix mL mH ℝ} {L : Matrix mL n ℝ} {J : Fin r → n}
    {C_H : Matrix (Fin r) n ℝ} (hL : L = T * H) (hCH : IsExactID H J C_H) :
    skeletonMatrix L J * C_H = L := by
  calc skeletonMatrix L J * C_H
      = (T * skeletonMatrix H J) * C_H := by rw [hL, ← mul_skeletonMatrix]
    _ = T * (skeletonMatrix H J * C_H) := by rw [Matrix.mul_assoc]
    _ = L := by rw [isExactID_iff.mp hCH, ← hL]

private lemma pinv_mul_self_of_mulVec_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) : A.pinv * A = 1 := by
  have hPosDef : (Aᵀ * A).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_conjTranspose_mul_self_of_mulVec_injective hA
  have hdet : IsUnit (Aᵀ * A).det := hPosDef.det_pos.ne'.isUnit
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.nonsing_inv_mul (Aᵀ * A) hdet

/-- Moore–Penrose least-squares equivalence for a linear low-fidelity operator `L = T * H`: if
`H.rank = r` and `IsExactID H J C_H`, then `(skeletonMatrix L J).pinv * L = C_H` holds if and only
if `skeletonMatrix L J` has full column rank `r`. -/
theorem prop_linear_op_pinv_eq_iff {mL mH n : Type*} [Fintype mL] [Fintype mH] [Fintype n]
    {r : ℕ} {H : Matrix mH n ℝ} {T : Matrix mL mH ℝ} {L : Matrix mL n ℝ} {J : Fin r → n}
    {C_H : Matrix (Fin r) n ℝ} (hL : L = T * H) (hRank : H.rank = r) (hCH : IsExactID H J C_H) :
    (skeletonMatrix L J).pinv * L = C_H ↔ (skeletonMatrix L J).rank = r := by
  refine ⟨fun hpinv ↦ ?_, fun hLr ↦ ?_⟩
  · refine le_antisymm (by simpa using (skeletonMatrix L J).rank_le_card_width) ?_
    have hH : H = skeletonMatrix H J * ((skeletonMatrix L J).pinv * L) :=
      (isExactID_iff.mp hCH).symm.trans (by rw [hpinv])
    calc r = H.rank := hRank.symm
      _ = (skeletonMatrix H J * ((skeletonMatrix L J).pinv * L)).rank := congrArg Matrix.rank hH
      _ ≤ ((skeletonMatrix L J).pinv * L).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (skeletonMatrix L J).pinv.rank := Matrix.rank_mul_le_left _ _
      _ = (skeletonMatrix L J).rank := Matrix.rank_pinv _
  · have hinj : Function.Injective (skeletonMatrix L J).mulVec :=
      ((skeletonMatrix L J).rank_eq_card_iff_mulVec_injective).mp (by simpa using hLr)
    calc (skeletonMatrix L J).pinv * L
        = (skeletonMatrix L J).pinv * (skeletonMatrix L J * C_H) := by
            rw [skeletonMatrix_mul_interp_eq hL hCH]
      _ = ((skeletonMatrix L J).pinv * skeletonMatrix L J) * C_H := by rw [Matrix.mul_assoc]
      _ = C_H := by rw [pinv_mul_self_of_mulVec_injective hinj, Matrix.one_mul]

/-- Explicit normal-equation left pseudoinverse equivalence for a linear low-fidelity operator
`L = T * H`: if `H.rank = r` and `IsExactID H J C_H`, then
`((skeletonMatrix L J)ᵀ * skeletonMatrix L J)⁻¹ * (skeletonMatrix L J)ᵀ * L = C_H` holds if and
only if `skeletonMatrix L J` has full column rank `r`. -/
theorem prop_linear_op_gram_inv_eq_iff {mL mH n : Type*} [Fintype mL] [Fintype mH] [Fintype n]
    {r : ℕ} {H : Matrix mH n ℝ} {T : Matrix mL mH ℝ} {L : Matrix mL n ℝ} {J : Fin r → n}
    {C_H : Matrix (Fin r) n ℝ} (hL : L = T * H) (hRank : H.rank = r) (hCH : IsExactID H J C_H) :
    ((skeletonMatrix L J)ᵀ * skeletonMatrix L J)⁻¹ * (skeletonMatrix L J)ᵀ * L = C_H ↔
      (skeletonMatrix L J).rank = r := by
  refine ⟨fun hgram ↦ ?_, fun hLr ↦ ?_⟩
  · refine le_antisymm (by simpa using (skeletonMatrix L J).rank_le_card_width) ?_
    have hH : H = skeletonMatrix H J *
        (((skeletonMatrix L J)ᵀ * skeletonMatrix L J)⁻¹ * (skeletonMatrix L J)ᵀ * L) :=
      (isExactID_iff.mp hCH).symm.trans (by rw [hgram])
    calc r = H.rank := hRank.symm
      _ = (skeletonMatrix H J *
            (((skeletonMatrix L J)ᵀ * skeletonMatrix L J)⁻¹ *
              (skeletonMatrix L J)ᵀ * L)).rank := congrArg Matrix.rank hH
      _ ≤ (((skeletonMatrix L J)ᵀ * skeletonMatrix L J)⁻¹ *
            (skeletonMatrix L J)ᵀ * L).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (((skeletonMatrix L J)ᵀ * skeletonMatrix L J)⁻¹ *
            (skeletonMatrix L J)ᵀ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (skeletonMatrix L J)ᵀ.rank := Matrix.rank_mul_le_right _ _
      _ = (skeletonMatrix L J).rank := Matrix.rank_transpose _
  · have hinj : Function.Injective (skeletonMatrix L J).mulVec :=
      ((skeletonMatrix L J).rank_eq_card_iff_mulVec_injective).mp (by simpa using hLr)
    have hPosDef : ((skeletonMatrix L J)ᵀ * skeletonMatrix L J).PosDef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posDef_conjTranspose_mul_self_of_mulVec_injective hinj
    have hdet : IsUnit ((skeletonMatrix L J)ᵀ * skeletonMatrix L J).det :=
      hPosDef.det_pos.ne'.isUnit
    calc ((skeletonMatrix L J)ᵀ * skeletonMatrix L J)⁻¹ * (skeletonMatrix L J)ᵀ * L
        = ((skeletonMatrix L J)ᵀ * skeletonMatrix L J)⁻¹ * (skeletonMatrix L J)ᵀ *
            (skeletonMatrix L J * C_H) := by rw [skeletonMatrix_mul_interp_eq hL hCH]
      _ = (((skeletonMatrix L J)ᵀ * skeletonMatrix L J)⁻¹ *
            ((skeletonMatrix L J)ᵀ * skeletonMatrix L J)) * C_H := by
          simp only [Matrix.mul_assoc]
      _ = C_H := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Injectivity form of `prop_linear_op_pinv_eq_iff`: under `L = T * H`, `H.rank = r`, and
`IsExactID H J C_H`, `(skeletonMatrix L J).pinv * L = C_H` holds if and only if
`(skeletonMatrix L J).mulVec` is injective. -/
theorem prop_linear_op_pinv_eq_iff_mulVec_injective {mL mH n : Type*} [Fintype mL] [Fintype mH]
    [Fintype n] {r : ℕ} {H : Matrix mH n ℝ} {T : Matrix mL mH ℝ} {L : Matrix mL n ℝ}
    {J : Fin r → n} {C_H : Matrix (Fin r) n ℝ} (hL : L = T * H) (hRank : H.rank = r)
    (hCH : IsExactID H J C_H) :
    (skeletonMatrix L J).pinv * L = C_H ↔ Function.Injective (skeletonMatrix L J).mulVec := by
  rw [prop_linear_op_pinv_eq_iff hL hRank hCH,
    ← (skeletonMatrix L J).rank_eq_card_iff_mulVec_injective, Fintype.card_fin]

/-- Whenever `skeletonMatrix L J` is column-rank-deficient (`(skeletonMatrix L J).rank < r`) under
`L = T * H`, `H.rank = r`, and `IsExactID H J C_H`, there exists a distinct coefficient matrix
`C_L ≠ C_H` satisfying `IsExactID L J C_L` obtained by adding a nonzero nullspace vector of
`skeletonMatrix L J` to the columns of `C_H`. -/
theorem exists_ne_isExactID_of_rank_lt {mL mH n : Type*} [Fintype mH] [Fintype n]
    {r : ℕ} {H : Matrix mH n ℝ} {T : Matrix mL mH ℝ} {L : Matrix mL n ℝ} {J : Fin r → n}
    {C_H : Matrix (Fin r) n ℝ} (hL : L = T * H) (hRank : H.rank = r) (hCH : IsExactID H J C_H)
    (hlt : (skeletonMatrix L J).rank < r) :
    ∃ C_L : Matrix (Fin r) n ℝ, C_L ≠ C_H ∧ IsExactID L J C_L := by
  have hr_pos : 0 < r := Nat.zero_lt_of_lt hlt
  have hcard_pos : 0 < Fintype.card n :=
    lt_of_lt_of_le (hRank ▸ hr_pos) H.rank_le_card_width
  obtain ⟨j₀⟩ : Nonempty n := Fintype.card_pos_iff.mp hcard_pos
  have hnot_inj : ¬ Function.Injective (skeletonMatrix L J).mulVecLin := by
    rw [Matrix.coe_mulVecLin, ← (skeletonMatrix L J).rank_eq_card_iff_mulVec_injective,
      Fintype.card_fin]
    exact hlt.ne
  have hker_ne : LinearMap.ker (skeletonMatrix L J).mulVecLin ≠ ⊥ := by
    rwa [ne_eq, LinearMap.ker_eq_bot]
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  let C_L : Matrix (Fin r) n ℝ := Matrix.of fun i j ↦ C_H i j + v i
  refine ⟨C_L, fun heq ↦ hi₀ ?_, ?_⟩
  · have h := congrFun (congrFun heq i₀) j₀
    simpa [C_L] using h
  · rw [isExactID_iff]
    have hLCH := skeletonMatrix_mul_interp_eq hL hCH
    have hv0 : skeletonMatrix L J *ᵥ v = 0 := LinearMap.mem_ker.mp hv_ker
    ext k j
    calc (skeletonMatrix L J * C_L) k j
        = (skeletonMatrix L J * C_H) k j + (skeletonMatrix L J *ᵥ v) k := by
            simp [C_L, Matrix.mul_apply, mul_add, Finset.sum_add_distrib, Matrix.mulVec, dotProduct]
      _ = L k j := by rw [hLCH, hv0, Pi.zero_apply, add_zero]

/-- Solution-set uniqueness equivalence for a linear low-fidelity operator `L = T * H`: if
`H.rank = r` and `IsExactID H J C_H`, then `C_H` is the unique exact interpolation matrix for `L`
on basis `J` if and only if `skeletonMatrix L J` has full column rank `r`. -/
theorem prop_linear_op_unique_interp_iff {mL mH n : Type*} [Fintype mH] [Fintype n]
    {r : ℕ} {H : Matrix mH n ℝ} {T : Matrix mL mH ℝ} {L : Matrix mL n ℝ} {J : Fin r → n}
    {C_H : Matrix (Fin r) n ℝ} (hL : L = T * H) (hRank : H.rank = r) (hCH : IsExactID H J C_H) :
    (∀ C_L : Matrix (Fin r) n ℝ, IsExactID L J C_L → C_L = C_H) ↔
      (skeletonMatrix L J).rank = r := by
  refine ⟨fun huniq ↦ ?_, fun hLr C_L hCL ↦ ?_⟩
  · by_contra hne
    have hlt : (skeletonMatrix L J).rank < r :=
      lt_of_le_of_ne (by simpa using (skeletonMatrix L J).rank_le_card_width) hne
    obtain ⟨C_L, hne_CL, hCL⟩ := exists_ne_isExactID_of_rank_lt hL hRank hCH hlt
    exact hne_CL (huniq C_L hCL)
  · have hinj : Function.Injective (skeletonMatrix L J).mulVec :=
      ((skeletonMatrix L J).rank_eq_card_iff_mulVec_injective).mp (by simpa using hLr)
    have hmul : skeletonMatrix L J * C_L = skeletonMatrix L J * C_H :=
      (isExactID_iff.mp hCL).trans (skeletonMatrix_mul_interp_eq hL hCH).symm
    ext i j
    have hcol : skeletonMatrix L J *ᵥ C_L.col j = skeletonMatrix L J *ᵥ C_H.col j := by
      rw [← Matrix.col_mul_eq_mulVec_col, ← Matrix.col_mul_eq_mulVec_col, hmul]
    exact congrFun (hinj hcol) i

/-- Whenever `A : Matrix m n ℝ` has rank `r` and `(skeletonMatrix A J).rank = r`, the Moore–Penrose
coefficient matrix `(skeletonMatrix A J).pinv * A` yields an exact interpolative decomposition of
`A` on `J`. -/
theorem isExactID_pinv_mul_of_skeleton_rank_eq {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    {A : Matrix m n ℝ} {J : Fin r → n} (hRank : A.rank = r)
    (hSkel : (skeletonMatrix A J).rank = r) :
    IsExactID A J ((skeletonMatrix A J).pinv * A) := by
  classical
  have hsub : LinearMap.range (skeletonMatrix A J).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    let E : Matrix n (Fin r) ℝ := (1 : Matrix n n ℝ).submatrix id J
    have hAE : A * E = skeletonMatrix A J := by
      ext i l; simp [E, Matrix.mul_apply, Matrix.one_apply]
    rw [← hAE, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hrange : LinearMap.range (skeletonMatrix A J).mulVecLin = LinearMap.range A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hsub (hSkel.trans hRank.symm)
  rw [isExactID_iff]
  ext i j
  have hcol_mem : A.col j ∈ LinearMap.range (skeletonMatrix A J).mulVecLin := by
    rw [hrange]
    exact ⟨Pi.single j 1, by simp⟩
  obtain ⟨w, hw⟩ := hcol_mem
  have hcol : (skeletonMatrix A J * ((skeletonMatrix A J).pinv * A)).col j = A.col j := by
    calc (skeletonMatrix A J * ((skeletonMatrix A J).pinv * A)).col j
        = (skeletonMatrix A J * (skeletonMatrix A J).pinv) *ᵥ A.col j := by
            rw [← Matrix.mul_assoc, Matrix.col_mul_eq_mulVec_col]
      _ = (skeletonMatrix A J * (skeletonMatrix A J).pinv * skeletonMatrix A J) *ᵥ w := by
            rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      _ = A.col j := by rw [Matrix.mul_pinv_mul_self, ← Matrix.mulVecLin_apply, hw]
  exact congrFun hcol i

/-- Under `L = T * H` and `(skeletonMatrix L J).rank = r`, the high-fidelity skeleton
`skeletonMatrix H J` automatically has full column rank `r`. -/
theorem rank_skeletonMatrix_eq_of_linear_op_full_col_rank {mL mH n : Type*} [Fintype mH] {r : ℕ}
    {H : Matrix mH n ℝ} {T : Matrix mL mH ℝ} {L : Matrix mL n ℝ} {J : Fin r → n}
    (hL : L = T * H) (hLr : (skeletonMatrix L J).rank = r) :
    (skeletonMatrix H J).rank = r := by
  refine le_antisymm (by simpa using (skeletonMatrix H J).rank_le_card_width) ?_
  calc r = (skeletonMatrix L J).rank := hLr.symm
    _ = (T * skeletonMatrix H J).rank := by rw [hL, mul_skeletonMatrix]
    _ ≤ (skeletonMatrix H J).rank := Matrix.rank_mul_le_right _ _

/-- Under `L = T * H`, `H.rank = r`, and `(skeletonMatrix L J).rank = r`, the low-fidelity
Moore–Penrose interpolation rule `(skeletonMatrix L J).pinv * L` is an exact ID of `L` on `J`. -/
theorem isExactID_low_pinv_of_linear_op_full_col_rank {mL mH n : Type*} [Fintype mL] [Fintype mH]
    [Fintype n] {r : ℕ} {H : Matrix mH n ℝ} {T : Matrix mL mH ℝ} {L : Matrix mL n ℝ}
    {J : Fin r → n} (hL : L = T * H) (hRank : H.rank = r)
    (hLr : (skeletonMatrix L J).rank = r) :
    IsExactID L J ((skeletonMatrix L J).pinv * L) := by
  have hHr : (skeletonMatrix H J).rank = r :=
    rank_skeletonMatrix_eq_of_linear_op_full_col_rank hL hLr
  have hCH := isExactID_pinv_mul_of_skeleton_rank_eq hRank hHr
  have hpinv := (prop_linear_op_pinv_eq_iff hL hRank hCH).mpr hLr
  rw [isExactID_iff, hpinv]
  exact skeletonMatrix_mul_interp_eq hL hCH

/-- Unconditional exact bi-fidelity recovery under a linear low-fidelity operator: if `L = T * H`,
`H.rank = r`, and `(skeletonMatrix L J).rank = r`, then every low-fidelity exact ID matrix `C_L`
(`IsExactID L J C_L`) recovers `H` without error via `bifidelityApprox (skeletonMatrix H J) C_L`. -/
theorem bifidelityApprox_eq_of_linear_op_full_col_rank {mL mH n : Type*} [Fintype mH]
    [Fintype n] {r : ℕ} {H : Matrix mH n ℝ} {T : Matrix mL mH ℝ} {L : Matrix mL n ℝ}
    {J : Fin r → n} {C_L : Matrix (Fin r) n ℝ} (hL : L = T * H) (hRank : H.rank = r)
    (hLr : (skeletonMatrix L J).rank = r) (hCL : IsExactID L J C_L) :
    bifidelityApprox (skeletonMatrix H J) C_L = H := by
  have hHr : (skeletonMatrix H J).rank = r :=
    rank_skeletonMatrix_eq_of_linear_op_full_col_rank hL hLr
  have hCH := isExactID_pinv_mul_of_skeleton_rank_eq hRank hHr
  have hEq : C_L = (skeletonMatrix H J).pinv * H :=
    (prop_linear_op_unique_interp_iff hL hRank hCH).mpr hLr C_L hCL
  rw [bifidelityApprox_def, hEq]
  exact isExactID_iff.mp hCH

/-- Unconditional Moore–Penrose bi-fidelity exactness: if `L = T * H`, `H.rank = r`, and
`(skeletonMatrix L J).rank = r`, then `bifidelityApprox (skeletonMatrix H J)
((skeletonMatrix L J).pinv * L) = H`. -/
theorem bifidelityApprox_pinv_eq_of_linear_op_full_col_rank {mL mH n : Type*} [Fintype mL]
    [Fintype mH] [Fintype n] {r : ℕ} {H : Matrix mH n ℝ} {T : Matrix mL mH ℝ} {L : Matrix mL n ℝ}
    {J : Fin r → n} (hL : L = T * H) (hRank : H.rank = r)
    (hLr : (skeletonMatrix L J).rank = r) :
    bifidelityApprox (skeletonMatrix H J) ((skeletonMatrix L J).pinv * L) = H :=
  bifidelityApprox_eq_of_linear_op_full_col_rank hL hRank hLr
    (isExactID_low_pinv_of_linear_op_full_col_rank hL hRank hLr)

/-- Necessary operator-rank condition: if `L = T * H`, `H.rank = r`, and
`(skeletonMatrix L J).rank = r`, then `H.rank ≤ T.rank`. -/
theorem rank_le_rank_op_of_skeleton_full_rank {mL mH n : Type*} [Fintype mH] [Fintype n] {r : ℕ}
    {H : Matrix mH n ℝ} {T : Matrix mL mH ℝ} {L : Matrix mL n ℝ} {J : Fin r → n}
    (hL : L = T * H) (hRank : H.rank = r) (hLr : (skeletonMatrix L J).rank = r) :
    H.rank ≤ T.rank := by
  calc H.rank = r := hRank
    _ = (skeletonMatrix L J).rank := hLr.symm
    _ = (T * skeletonMatrix H J).rank := by rw [hL, mul_skeletonMatrix]
    _ ≤ T.rank := Matrix.rank_mul_le_left _ _

/-- Concrete `2 × 2` witness demonstrating that `H.rank ≤ T.rank` is not sufficient for
`skeletonMatrix (T * H) J` to have full column rank or for `(skeletonMatrix (T * H) J).pinv *
(T * H)` to recover `C_H`. -/
theorem exists_rank_le_op_not_skeleton_full_rank_fin_two :
    ∃ (H T : Matrix (Fin 2) (Fin 2) ℝ) (J : Fin 1 → Fin 2) (C_H : Matrix (Fin 1) (Fin 2) ℝ),
      H.rank = 1 ∧ T.rank = 1 ∧ H.rank ≤ T.rank ∧ (skeletonMatrix H J).rank = 1 ∧
        IsExactID H J C_H ∧ (skeletonMatrix (T * H) J).rank = 0 ∧
        (skeletonMatrix (T * H) J).pinv * (T * H) ≠ C_H := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
  let J : Fin 1 → Fin 2 := fun _ ↦ 0
  let C_H : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  have hExactH : IsExactID H J C_H := by
    rw [isExactID_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, J, C_H, Matrix.mul_apply]
  have hH_le : H.rank ≤ 1 :=
    (H.rank_le_iff_exists_eq_mul 1).mpr ⟨skeletonMatrix H J, C_H, hExactH.symm⟩
  have hH_ge : 1 ≤ H.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨fun _ ↦ 0, Function.injective_of_subsingleton _⟩,
      ⟨fun _ ↦ 0, Function.injective_of_subsingleton _⟩, ?_⟩
    simp [H]
  have hH_rank : H.rank = 1 := le_antisymm hH_le hH_ge
  have hT_fac : T = Matrix.of ![![(1 : ℝ)], ![0]] * Matrix.of ![![(0 : ℝ), 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply]
  have hT_le : T.rank ≤ 1 := (T.rank_le_iff_exists_eq_mul 1).mpr ⟨_, _, hT_fac⟩
  have hT_ge : 1 ≤ T.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨fun _ ↦ 0, Function.injective_of_subsingleton _⟩,
      ⟨fun _ ↦ 1, Function.injective_of_subsingleton _⟩, ?_⟩
    simp [T]
  have hT_rank : T.rank = 1 := le_antisymm hT_le hT_ge
  have hSkelH : (skeletonMatrix H J).rank = 1 := by
    have hcard : H.rank = Fintype.card (Fin 1) := by rw [hH_rank, Fintype.card_fin]
    simpa using Matrix.rank_left_factor_eq hcard (isExactID_iff.mp hExactH).symm
  have hTH : T * H = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, H, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨H, T, J, C_H, hH_rank, hT_rank, by omega, hSkelH, hExactH, ?_, ?_⟩
  · rw [hTH, skeletonMatrix_zero, Matrix.rank_zero]
  · rw [hTH, skeletonMatrix_zero, Matrix.pinv_zero, Matrix.mul_zero]
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [C_H] at h00

/-- Concrete non-degenerate `3 × 3` rank-`2` witness for exact linear-operator bi-fidelity
recovery: with `T = Matrix.diagonal ![(2 : ℝ), 3, 1] ≠ 1` and a rank-`2` matrix `H`, the selected
basis `J : Fin 2 → Fin 3` and bounded interpolation matrix `C_H` satisfy
`IsInterpolativeDecomp H J C_H`, `(skeletonMatrix (T * H) J).rank = 2`, both the Moore–Penrose
and normal-equation left-pseudoinverse identities recovering `C_H` from `T * H`, and exact
bi-fidelity reconstruction `bifidelityApprox (skeletonMatrix H J) C_H = H`. -/
theorem exists_exact_linear_op_bifidelity_witness_fin_three :
    ∃ (T H : Matrix (Fin 3) (Fin 3) ℝ) (J : Fin 2 → Fin 3) (C_H : Matrix (Fin 2) (Fin 3) ℝ),
      T ≠ 1 ∧ H.rank = 2 ∧ IsInterpolativeDecomp H J C_H ∧
        (skeletonMatrix (T * H) J).rank = 2 ∧
        (skeletonMatrix (T * H) J).pinv * (T * H) = C_H ∧
        ((skeletonMatrix (T * H) J)ᵀ * skeletonMatrix (T * H) J)⁻¹ *
          (skeletonMatrix (T * H) J)ᵀ * (T * H) = C_H ∧
        bifidelityApprox (skeletonMatrix H J) C_H = H := by
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 : ℝ), 3, 1]
  let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 1], ![0, 1, 1], ![0, 0, 0]]
  let J : Fin 2 → Fin 3 := Fin.castLE (by decide : 2 ≤ 3)
  let C_H : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 1], ![0, 1, 1]]
  have hT_ne_one : T ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [T] at h00
  have hExact : skeletonMatrix H J * C_H = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, J, C_H, Matrix.mul_apply, Fin.sum_univ_two]
  have hID : IsInterpolativeDecomp H J C_H := by
    rw [isInterpolativeDecomp_iff]
    refine ⟨hExact, Fin.castLE_injective (by decide : 2 ≤ 3), ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J, C_H]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [C_H]
  have hH_le : H.rank ≤ 2 :=
    (H.rank_le_iff_exists_eq_mul 2).mpr ⟨skeletonMatrix H J, C_H, hExact.symm⟩
  have hH_ge : 2 ≤ H.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let emb : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide : 2 ≤ 3)
    refine ⟨emb, emb, ?_⟩
    have hsub : H.submatrix emb emb = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  have hH_rank : H.rank = 2 := le_antisymm hH_le hH_ge
  have hLr_le : (skeletonMatrix (T * H) J).rank ≤ 2 := by
    simpa using (skeletonMatrix (T * H) J).rank_le_card_width
  have hLr_ge : 2 ≤ (skeletonMatrix (T * H) J).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let emb : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide : 2 ≤ 3)
    refine ⟨emb, Function.Embedding.refl (Fin 2), ?_⟩
    have hsub : (skeletonMatrix (T * H) J).submatrix emb (Function.Embedding.refl (Fin 2)) =
        Matrix.diagonal ![(2 : ℝ), 3] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [emb, T, H, J, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hsub, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hLr_rank : (skeletonMatrix (T * H) J).rank = 2 := le_antisymm hLr_le hLr_ge
  have hExactID : IsExactID H J C_H := (isInterpolativeDecomp_iff_exact_and_rule.mp hID).1
  have hpinv : (skeletonMatrix (T * H) J).pinv * (T * H) = C_H :=
    (prop_linear_op_pinv_eq_iff rfl hH_rank hExactID).mpr hLr_rank
  have hgram : ((skeletonMatrix (T * H) J)ᵀ * skeletonMatrix (T * H) J)⁻¹ *
      (skeletonMatrix (T * H) J)ᵀ * (T * H) = C_H :=
    (prop_linear_op_gram_inv_eq_iff rfl hH_rank hExactID).mpr hLr_rank
  exact ⟨T, H, J, C_H, hT_ne_one, hH_rank, hID, hLr_rank, hpinv, hgram, hExact⟩

end LinearOperatorExactID

/-! ### 2. Approximate Linear-Operator Error Bounds -/

section ApproximateOperatorBounds

/-- Exact residual intertwining identity: for `L = T * H`, the low-fidelity ID residual equals `T`
applied to the bi-fidelity high-fidelity residual. -/
theorem idApprox_mul_sub_eq_mul_bifidelityApprox_sub {mL mH n r : Type*} [Fintype mH] [Fintype r]
    (T : Matrix mL mH ℝ) (H : Matrix mH n ℝ) (J : r → n) (C_L : Matrix r n ℝ) :
    idApprox (T * H) J C_L - T * H = T * (bifidelityApprox (skeletonMatrix H J) C_L - H) := by
  rw [idApprox_def, ← mul_skeletonMatrix, Matrix.mul_assoc, ← Matrix.mul_sub, bifidelityApprox_def]

/-- Product-form Frobenius bound relating low-fidelity ID error and bi-fidelity error under
`L = T * H`: `‖idApprox (T * H) J C_L - T * H‖_F ≤ ‖T‖_{2 → 2} * ‖bifidelityApprox H_r C_L - H‖_F`.
-/
theorem frobenius_sub_lowFidelity_le_opNorm_mul {mL mH n r : Type*} [Fintype mL] [Fintype mH]
    [DecidableEq mH] [Fintype n] [Fintype r] (T : Matrix mL mH ℝ) (H : Matrix mH n ℝ) (J : r → n)
    (C_L : Matrix r n ℝ) :
    ‖idApprox (T * H) J C_L - T * H‖ ≤
      ‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ :=
  idApprox_mul_sub_eq_mul_bifidelityApprox_sub T H J C_L ▸
    Matrix.frobenius_norm_mul_le_opNorm_mul T (bifidelityApprox (skeletonMatrix H J) C_L - H)

/-- Every nonzero matrix `T : Matrix mL mH ℝ` induces a continuous linear operator on Euclidean
space with strictly positive operator norm. -/
theorem opNorm_toEuclideanLin_pos_of_ne_zero {mL mH : Type*} [Fintype mL] [Fintype mH]
    [DecidableEq mH] {T : Matrix mL mH ℝ} (hT : T ≠ 0) :
    0 < ‖T.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [norm_pos_iff]
  intro hzero
  apply hT
  ext i j
  have hval := congrArg (fun v : EuclideanSpace ℝ mL ↦ v.ofLp i)
    (ContinuousLinearMap.ext_iff.mp hzero (EuclideanSpace.single j 1))
  simpa [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single] using hval

/-- Division-form Frobenius lower bound on the bi-fidelity high-fidelity error for nonzero `T`:
`‖idApprox (T * H) J C_L - T * H‖_F / ‖T‖_{2 → 2}` is at most
`‖bifidelityApprox (skeletonMatrix H J) C_L - H‖_F`. -/
theorem div_opNorm_frobenius_sub_lowFidelity_le {mL mH n r : Type*} [Fintype mL] [Fintype mH]
    [DecidableEq mH] [Fintype n] [Fintype r] {T : Matrix mL mH ℝ} (hT : T ≠ 0)
    (H : Matrix mH n ℝ) (J : r → n) (C_L : Matrix r n ℝ) :
    ‖idApprox (T * H) J C_L - T * H‖ / ‖T.toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ :=
  (div_le_iff₀' (opNorm_toEuclideanLin_pos_of_ne_zero hT)).mpr
    (frobenius_sub_lowFidelity_le_opNorm_mul T H J C_L)

/-- Frobenius upper bound on the bi-fidelity high-fidelity error for an invertible operator `T`:
`‖bifidelityApprox (skeletonMatrix H J) C_L - H‖_F` is bounded above by
`‖T⁻¹‖_{2 → 2} * ‖idApprox (T * H) J C_L - T * H‖_F`. -/
theorem frobenius_sub_highFidelity_le_inv_opNorm_mul {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype r] {T : Matrix m m ℝ} (hT : IsUnit T) (H : Matrix m n ℝ) (J : r → n)
    (C_L : Matrix r n ℝ) :
    ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ ≤
      ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖idApprox (T * H) J C_L - T * H‖ := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hinv : bifidelityApprox (skeletonMatrix H J) C_L - H =
      T⁻¹ * (idApprox (T * H) J C_L - T * H) := by
    rw [idApprox_mul_sub_eq_mul_bifidelityApprox_sub, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul T hdet, Matrix.one_mul]
  rw [hinv]
  exact Matrix.frobenius_norm_mul_le_opNorm_mul T⁻¹ (idApprox (T * H) J C_L - T * H)

/-- Spectral `ℓ₂` operator-norm companion upper bound on the bi-fidelity high-fidelity error for an
invertible operator `T`. -/
theorem l2_opNorm_sub_highFidelity_le_inv_opNorm_mul {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype r] {T : Matrix m m ℝ} (hT : IsUnit T) (H : Matrix m n ℝ)
    (J : r → n) (C_L : Matrix r n ℝ) :
    ‖(bifidelityApprox (skeletonMatrix H J) C_L - H).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
        ‖(idApprox (T * H) J C_L - T * H).toEuclideanLin.toContinuousLinearMap‖ := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hinv : bifidelityApprox (skeletonMatrix H J) C_L - H =
      T⁻¹ * (idApprox (T * H) J C_L - T * H) := by
    rw [idApprox_mul_sub_eq_mul_bifidelityApprox_sub, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul T hdet, Matrix.one_mul]
  have hmul (M : Matrix m n ℝ) :
      (T⁻¹ * M).toEuclideanLin.toContinuousLinearMap =
        T⁻¹.toEuclideanLin.toContinuousLinearMap.comp M.toEuclideanLin.toContinuousLinearMap := by
    ext x i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hinv, hmul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Concrete non-degenerate `3 × 3` witness with `H.rank = 2 > 1` and non-identity invertible `T`
exhibiting strictly positive low- and high-fidelity residuals simultaneously satisfying both lower
and upper Frobenius error bounds. -/
theorem exists_approx_linear_op_bounds_fin_three :
    ∃ (T H : Matrix (Fin 3) (Fin 3) ℝ) (J : Fin 1 → Fin 3) (C_L : Matrix (Fin 1) (Fin 3) ℝ),
      IsUnit T ∧ T ≠ 1 ∧ T ≠ 0 ∧ H.rank = 2 ∧ IsInterpRule J C_L ∧
        0 < ‖idApprox (T * H) J C_L - T * H‖ / ‖T.toEuclideanLin.toContinuousLinearMap‖ ∧
        ‖idApprox (T * H) J C_L - T * H‖ / ‖T.toEuclideanLin.toContinuousLinearMap‖ ≤
          ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ ∧
        ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖idApprox (T * H) J C_L - T * H‖ := by
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 : ℝ), 3, 1]
  let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 0]]
  let J : Fin 1 → Fin 3 := fun _ ↦ 0
  let C_L : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 0]]
  have hT_unit : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine Ne.isUnit ?_
    simp [T, Matrix.det_diagonal, Fin.prod_univ_three]
  have hT_ne_one : T ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [T] at h00
  have hT_ne_zero : T ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [T] at h00
  have hH_fac : H = Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]] *
      Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two]
  have hH_le : H.rank ≤ 2 := (H.rank_le_iff_exists_eq_mul 2).mpr ⟨_, _, hH_fac⟩
  have hH_ge : 2 ≤ H.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let emb : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide : 2 ≤ 3)
    refine ⟨emb, emb, ?_⟩
    have hsub : H.submatrix emb emb = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  have hH_rank : H.rank = 2 := le_antisymm hH_le hH_ge
  have hRule : IsInterpRule J C_L := by
    refine ⟨Function.injective_of_subsingleton _, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [J, C_L]
    · intro i j; fin_cases i; fin_cases j <;> simp [C_L]
  have hL_res_ne : idApprox (T * H) J C_L - T * H ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [T, H, J, C_L, Matrix.mul_apply, Fin.sum_univ_three] at h11
  have hpos : 0 < ‖idApprox (T * H) J C_L - T * H‖ / ‖T.toEuclideanLin.toContinuousLinearMap‖ :=
    div_pos (norm_pos_iff.mpr hL_res_ne) (opNorm_toEuclideanLin_pos_of_ne_zero hT_ne_zero)
  exact ⟨T, H, J, C_L, hT_unit, hT_ne_one, hT_ne_zero, hH_rank, hRule, hpos,
    div_opNorm_frobenius_sub_lowFidelity_le hT_ne_zero H J C_L,
    frobenius_sub_highFidelity_le_inv_opNorm_mul hT_unit H J C_L⟩

end ApproximateOperatorBounds

end Papers.arxiv_2509_12243
