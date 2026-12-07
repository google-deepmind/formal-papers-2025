module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zilong Cui and Ran Gu, "Heuristic Bundle Upper Bound Based Polyhedral Bundle Method for
Semidefinite Programming", arXiv:2510.12374 (v1), https://arxiv.org/abs/2510.12374.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2510_12374.Defs

import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Simultaneous Orthogonal Diagonalization, SDP Complementarity, and Rank Conditions

This module formalizes simultaneous orthogonal diagonalization of commuting real symmetric
matrices, Lemma 1.1 (the simultaneous-diagonalization complementary slackness characterization of
primal–dual SDP optimality), the complementary rank inequality, the strict complementarity
characterization, and an explicit `Fin 2` witness verifying all Slater, optimality,
diagonalization, and strict complementarity properties.

## Main declarations

- `Papers.arxiv_2510_12374.exists_orthogonal_simultaneous_diag_of_commute`: simultaneous
  orthogonal diagonalization of commuting real symmetric matrices.
- `Papers.arxiv_2510_12374.isOptimal_zeroGap_iff_exists_orthogonal_diag_compl`: unconditional
  zero-gap simultaneous-diagonalization characterization of primal–dual optimality.
- `Papers.arxiv_2510_12374.isOptimal_iff_exists_orthogonal_diag_compl`: simultaneous-diagonal
  characterization under Slater's conditions (Lemma 1.1, `jcm_template.tex:94–105`).
- `Papers.arxiv_2510_12374.rank_add_rank_le_of_compl`: complementary rank bound
  `X.toMatrix.rank + S.toMatrix.rank ≤ n`.
- `Papers.arxiv_2510_12374.strictComplementarity_iff_xor_zero`: strict complementarity
  characterization `X.toMatrix.rank + S.toMatrix.rank = n ↔ ∀ i, (λ i = 0) ≠ (w i = 0)`.
- `Papers.arxiv_2510_12374.unique_primalOptimal_of_strictComplementarity`: uniqueness of the
  primal optimal solution when every optimal pair satisfies strict complementarity.
- `Papers.arxiv_2510_12374.finTwo_slater_kkt_strict_complementarity`: concrete nontrivial `Fin 2`
  intended-domain witness.

## Source correspondence

Formalizes Section 1.1 (Lemma 1.1 at `jcm_template.tex:94–105`, and strict complementarity at
`jcm_template.tex:106–114`) of `arXiv:2510.12374v1`:
- Lemma 1.1, Equation (1.4) (`jcm_template.tex:94–105`):
  `exists_orthogonal_simultaneous_diag_of_commute`,
  `isOptimal_zeroGap_iff_exists_orthogonal_diag_compl`,
  `isOptimal_iff_exists_orthogonal_diag_compl`.
- Section 1.1 rank bound, strict complementarity, and uniqueness (`jcm_template.tex:106–114`):
  `rank_add_rank_le_of_compl`, `strictComplementarity_iff_xor_zero`,
  `unique_primalOptimal_of_strictComplementarity`.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_12374

/-! ### 1. Simultaneous orthogonal diagonalization of commuting symmetric matrices -/

section SimultaneousDiag

private theorem exists_joint_orthonormalBasis_of_commute {n : ℕ}
    {X S : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (hS : S.IsSymm) (hXS : X * S = S * X) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam w : Fin n → ℝ),
      (∀ i : Fin n, X *ᵥ (b i).ofLp = lam i • (b i).ofLp) ∧
      (∀ i : Fin n, S *ᵥ (b i).ofLp = w i • (b i).ofLp) := by
  classical
  let TX : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin X
  let TS : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin S
  have hTX : TX.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hX)
  have hTS : TS.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hS)
  have hcomm : Commute TX TS := by
    change TX ∘ₗ TS = TS ∘ₗ TX
    ext v i
    have hmul : (X * S) *ᵥ v.ofLp = (S * X) *ᵥ v.ofLp := by rw [hXS]
    have h1 := congrFun (Matrix.mulVec_mulVec v.ofLp X S) i
    have h2 := congrFun (Matrix.mulVec_mulVec v.ofLp S X) i
    have h3 := congrFun hmul i
    simpa [TX, TS, LinearMap.comp_apply, Matrix.toLpLin_apply] using h1.trans (h3.trans h2.symm)
  let V : ℝ × ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun p ↦ Module.End.eigenspace TX p.2 ⊓ Module.End.eigenspace TS p.1
  have hV_orth : OrthogonalFamily ℝ (fun p : ℝ × ℝ ↦ V p) fun p ↦ (V p).subtypeₗᵢ :=
    LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hTX hTS
  have hV_int : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hTX hTS hcomm
  let J := {p : ℝ × ℝ // V p ≠ ⊥}
  let _ : Fintype J := hV_int.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hVJ : DirectSum.IsInternal (fun p : J ↦ V p.1) :=
    DirectSum.isInternal_ne_bot_iff.mpr hV_int
  have hOJ : OrthogonalFamily ℝ (fun p : J ↦ V p.1) fun p ↦ (V p.1).subtypeₗᵢ :=
    hV_orth.comp Subtype.val_injective
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    hVJ.subordinateOrthonormalBasis hfin hOJ
  let lam : Fin n → ℝ := fun i ↦ (hVJ.subordinateOrthonormalBasisIndex hfin i hOJ).1.2
  let w : Fin n → ℝ := fun i ↦ (hVJ.subordinateOrthonormalBasisIndex hfin i hOJ).1.1
  have hb_mem : ∀ i : Fin n, b i ∈
      Module.End.eigenspace TX (lam i) ⊓ Module.End.eigenspace TS (w i) := fun i ↦
    hVJ.subordinateOrthonormalBasis_subordinate hfin i hOJ
  refine ⟨b, lam, w, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hmem : b i ∈ Module.End.eigenspace TX (lam i) := (hb_mem i).1
    rw [Module.End.mem_eigenspace_iff] at hmem
    ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp k) hmem
    simpa [TX, Matrix.toLpLin_apply] using hk
  · have hmem : b i ∈ Module.End.eigenspace TS (w i) := (hb_mem i).2
    rw [Module.End.mem_eigenspace_iff] at hmem
    ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp k) hmem
    simpa [TS, Matrix.toLpLin_apply] using hk

/-- **Simultaneous orthogonal diagonalization**: for commuting real symmetric matrices
`X, S : Matrix (Fin n) (Fin n) ℝ`, there exists an orthogonal matrix `Q` (`Qᵀ * Q = 1` and
`Q * Qᵀ = 1`) and eigenvalue vectors `lam w : Fin n → ℝ` such that `X = Q * diagonal lam * Qᵀ`
and `S = Q * diagonal w * Qᵀ`. -/
theorem exists_orthogonal_simultaneous_diag_of_commute {n : ℕ}
    {X S : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (hS : S.IsSymm) (hXS : X * S = S * X) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam w : Fin n → ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
        X = Q * Matrix.diagonal lam * Qᵀ ∧ S = Q * Matrix.diagonal w * Qᵀ := by
  classical
  obtain ⟨b, lam, w, hbX, hbS⟩ := exists_joint_orthonormalBasis_of_commute hX hS hXS
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let Q : Matrix (Fin n) (Fin n) ℝ := e₀.toBasis.toMatrix b.toBasis
  have hQ_orth : Q ∈ Matrix.unitaryGroup (Fin n) ℝ :=
    e₀.toMatrix_orthonormalBasis_mem_unitary b
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hQ_orth)
  have hQQt : Q * Qᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hQ_orth)
  have hQ_apply : ∀ i j : Fin n, Q i j = (b j).ofLp i := fun i j ↦ by
    simp [Q, Module.Basis.toMatrix_apply, e₀, EuclideanSpace.basisFun_repr]
  have hQ_col : ∀ j : Fin n, Q *ᵥ Pi.single j (1 : ℝ) = (b j).ofLp := by
    intro j
    ext i
    rw [Matrix.mulVec_single_one]
    exact hQ_apply i j
  have hQt_mul : ∀ j : Fin n, Qᵀ *ᵥ (b j).ofLp = Pi.single j (1 : ℝ) := by
    intro j
    rw [← hQ_col j, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
  have hdiag : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      (∀ j : Fin n, M *ᵥ (b j).ofLp = d j • (b j).ofLp) →
      M = Q * Matrix.diagonal d * Qᵀ := by
    intro M d hM
    suffices hlin : Matrix.toEuclideanLin M = Matrix.toEuclideanLin (Q * Matrix.diagonal d * Qᵀ) by
      exact Matrix.toEuclideanLin.injective hlin
    apply b.toBasis.ext
    intro j
    ext i
    have hlhs : (Matrix.toEuclideanLin M (b j)).ofLp i = (d j • (b j).ofLp) i := by
      simpa [Matrix.toLpLin_apply] using congrFun (hM j) i
    have hrhs_vec : (Q * Matrix.diagonal d * Qᵀ) *ᵥ (b j).ofLp = d j • (b j).ofLp := by
      rw [← Matrix.mulVec_mulVec (b j).ofLp, hQt_mul j, ← Matrix.mulVec_mulVec,
        Matrix.diagonal_mulVec_single, mul_one,
        show Pi.single j (d j) = d j • Pi.single j (1 : ℝ) by ext k; simp [Pi.single_apply],
        Matrix.mulVec_smul, hQ_col j]
    have hrhs : (Matrix.toEuclideanLin (Q * Matrix.diagonal d * Qᵀ) (b j)).ofLp i =
        (d j • (b j).ofLp) i := by
      have h := congrFun hrhs_vec i
      rw [Matrix.mul_assoc] at h
      simpa [Matrix.toLpLin_apply] using h
    exact hlhs.trans hrhs.symm
  exact ⟨Q, lam, w, hQtQ, hQQt, hdiag X lam hbX, hdiag S w hbS⟩

end SimultaneousDiag

/-! ### 2. Lemma 1.1: simultaneous diagonalization characterization of SDP optimality -/

section LemmaOne

variable {m n : ℕ}

/-- Unconditional zero-duality-gap simultaneous-diagonalization characterization of SDP optimality:
for primal feasible `X` and dual feasible `(y, S)`, they are primal and dual optimal with zero
duality gap `⟪C, X⟫_ℝ = ⟪b, y⟫_ℝ` if and only if `X` and `S` are simultaneously orthogonally
diagonalizable with `λ_i w_i = 0` for all `i`. -/
theorem isOptimal_zeroGap_iff_exists_orthogonal_diag_compl
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)}
    (hX : IsPrimalFeasible A b X) (hS : IsDualFeasible A C y S) :
    (IsPrimalOptimal A b C X ∧ IsDualOptimal A b C y S ∧ ⟪C, X⟫_ℝ = ⟪b, y⟫_ℝ) ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam w : Fin n → ℝ),
        Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
          X.toMatrix = Q * Matrix.diagonal lam * Qᵀ ∧
          S.toMatrix = Q * Matrix.diagonal w * Qᵀ ∧
          ∀ i : Fin n, lam i * w i = 0 := by
  constructor
  · rintro ⟨_, _, hgap⟩
    have hcompl : ⟪X, S⟫_ℝ = 0 := by
      rw [← inner_sub_inner_eq_inner_slack hX hS.1, hgap, sub_self]
    have hXS : X.toMatrix * S.toMatrix = 0 :=
      (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
        (ProperCone.mem_psdCone_iff.mpr hX.2)
        (ProperCone.mem_psdCone_iff.mpr hS.2)).mp hcompl
    have hSX : S.toMatrix * X.toMatrix = 0 :=
      (X.toMatrix_mul_eq_zero_comm S).mp hXS
    have hcomm : X.toMatrix * S.toMatrix = S.toMatrix * X.toMatrix := hXS.trans hSX.symm
    obtain ⟨Q, lam, w, hQtQ, hQQt, hX_eq, hS_eq⟩ :=
      exists_orthogonal_simultaneous_diag_of_commute X.isSymm_toMatrix S.isSymm_toMatrix hcomm
    refine ⟨Q, lam, w, hQtQ, hQQt, hX_eq, hS_eq, fun i ↦ ?_⟩
    have hprod_diag : Q * (Matrix.diagonal lam * Matrix.diagonal w) * Qᵀ = 0 := by
      calc Q * (Matrix.diagonal lam * Matrix.diagonal w) * Qᵀ
          = Q * Matrix.diagonal lam * (Qᵀ * Q) * Matrix.diagonal w * Qᵀ := by
              rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Q * Matrix.diagonal lam * Qᵀ) * (Q * Matrix.diagonal w * Qᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = X.toMatrix * S.toMatrix := by rw [← hX_eq, ← hS_eq]
        _ = 0 := hXS
    have hdiag_zero : Matrix.diagonal lam * Matrix.diagonal w = 0 := by
      calc Matrix.diagonal lam * Matrix.diagonal w
          = (Qᵀ * Q) * (Matrix.diagonal lam * Matrix.diagonal w) * (Qᵀ * Q) := by
              rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
        _ = Qᵀ * (Q * (Matrix.diagonal lam * Matrix.diagonal w) * Qᵀ) * Q := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hprod_diag, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.diagonal_mul_diagonal] at hdiag_zero
    have hii := congrFun (congrFun hdiag_zero i) i
    simpa using hii
  · rintro ⟨Q, lam, w, hQtQ, hQQt, hX_eq, hS_eq, hcs⟩
    have hXS : X.toMatrix * S.toMatrix = 0 := by
      have hdiag : Matrix.diagonal lam * Matrix.diagonal w = 0 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [hcs i]
        · simp [hij]
      calc X.toMatrix * S.toMatrix
          = (Q * Matrix.diagonal lam * Qᵀ) * (Q * Matrix.diagonal w * Qᵀ) := by
              rw [hX_eq, hS_eq]
        _ = Q * Matrix.diagonal lam * (Qᵀ * Q) * Matrix.diagonal w * Qᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal lam * Matrix.diagonal w) * Qᵀ := by
              rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
    have hcompl : ⟪X, S⟫_ℝ = 0 :=
      (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
        (ProperCone.mem_psdCone_iff.mpr hX.2)
        (ProperCone.mem_psdCone_iff.mpr hS.2)).mpr hXS
    have hgap : ⟪C, X⟫_ℝ = ⟪b, y⟫_ℝ := by
      have hsub := inner_sub_inner_eq_inner_slack hX hS.1
      linarith
    have hXopt : IsPrimalOptimal A b C X :=
      ⟨hX, fun X' hX' ↦ hgap ▸ weak_duality hX' hS⟩
    have hYopt : IsDualOptimal A b C y S :=
      ⟨hS, fun y' S' hS' ↦ by linarith [weak_duality hX hS']⟩
    exact ⟨hXopt, hYopt, hgap⟩

/-- **Lemma 1.1** (`jcm_template.tex:94–105`): under Slater's conditions (Assumptions 1.1–1.2),
primal and dual feasible `X` and `(y, S)` are primal and dual optimal if and only if `X` and `S`
are simultaneously orthogonally diagonalizable with complementary eigenvalues `λ_i w_i = 0`. -/
theorem isOptimal_iff_exists_orthogonal_diag_compl
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)}
    (hP : HasPrimalSlater A b) (hD : HasDualSlater A C)
    (hX : IsPrimalFeasible A b X) (hS : IsDualFeasible A C y S) :
    (IsPrimalOptimal A b C X ∧ IsDualOptimal A b C y S) ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam w : Fin n → ℝ),
        Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
          X.toMatrix = Q * Matrix.diagonal lam * Qᵀ ∧
          S.toMatrix = Q * Matrix.diagonal w * Qᵀ ∧
          ∀ i : Fin n, lam i * w i = 0 := by
  rw [← isOptimal_zeroGap_iff_exists_orthogonal_diag_compl hX hS]
  refine ⟨fun ⟨hXopt, hYopt⟩ ↦ ⟨hXopt, hYopt, ?_⟩, fun ⟨hXopt, hYopt, _⟩ ↦ ⟨hXopt, hYopt⟩⟩
  have hXpsd := isPrimalOptimal_iff_psdCone.mp hXopt
  have hYpsd := (isDualOptimal_iff_psdCone.mp hYopt).2
  have hp : (ProperCone.psdCone (Fin n)).primalOptVal A b C = (⟪C, X⟫_ℝ : EReal) :=
    (ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hXpsd).2
  have hd : (ProperCone.psdCone (Fin n)).dualOptVal A b C = (⟪b, y⟫_ℝ : EReal) :=
    (ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hYpsd).2
  have heq : (ProperCone.psdCone (Fin n)).dualOptVal A b C =
      (ProperCone.psdCone (Fin n)).primalOptVal A b C :=
    (ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater
      (hasPrimalSlater_iff_psdCone.mp hP) (hasDualSlater_iff_psdCone.mp hD)).2.1
  exact EReal.coe_eq_coe_iff.mp (hp.symm.trans (heq.symm.trans hd))

end LemmaOne

/-! ### 3. Rank inequality and strict complementarity -/

section RankAndStrictComplementarity

private lemma rank_conj_orthogonal {n : ℕ}
    {M Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQQt : Q * Qᵀ = 1) (hM : M = Q * Matrix.diagonal d * Qᵀ) :
    M.rank = Fintype.card {i : Fin n // d i ≠ 0} := by
  classical
  have hdetQ : IsUnit Q.det := by
    have hmul : Q.det * Qᵀ.det = 1 := by
      rw [← Matrix.det_mul, hQQt, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Qᵀ.det, hmul⟩
  have hdetQt : IsUnit Qᵀ.det := by
    simpa [Matrix.det_transpose] using hdetQ
  rw [hM, Matrix.rank_mul_eq_left_of_isUnit_det Qᵀ _ hdetQt,
    Matrix.rank_mul_eq_right_of_isUnit_det Q _ hdetQ, Matrix.rank_diagonal]

/-- Complementary rank inequality: for any symmetric matrices `X, S : Matrix.SymmFrobenius (Fin n)`
satisfying `X.toMatrix * S.toMatrix = 0`, `X.toMatrix.rank + S.toMatrix.rank ≤ n`. -/
theorem rank_add_rank_le_of_compl {n : ℕ}
    {X S : Matrix.SymmFrobenius (Fin n)} (hXS : X.toMatrix * S.toMatrix = 0) :
    X.toMatrix.rank + S.toMatrix.rank ≤ n := by
  classical
  have hSX : S.toMatrix * X.toMatrix = 0 := (X.toMatrix_mul_eq_zero_comm S).mp hXS
  have hcomm : X.toMatrix * S.toMatrix = S.toMatrix * X.toMatrix := hXS.trans hSX.symm
  obtain ⟨Q, lam, w, hQtQ, hQQt, hX_eq, hS_eq⟩ :=
    exists_orthogonal_simultaneous_diag_of_commute X.isSymm_toMatrix S.isSymm_toMatrix hcomm
  have hprod_diag : Q * (Matrix.diagonal lam * Matrix.diagonal w) * Qᵀ = 0 := by
    calc Q * (Matrix.diagonal lam * Matrix.diagonal w) * Qᵀ
        = Q * Matrix.diagonal lam * (Qᵀ * Q) * Matrix.diagonal w * Qᵀ := by
            rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Q * Matrix.diagonal lam * Qᵀ) * (Q * Matrix.diagonal w * Qᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = X.toMatrix * S.toMatrix := by rw [← hX_eq, ← hS_eq]
      _ = 0 := hXS
  have hdiag_zero : Matrix.diagonal lam * Matrix.diagonal w = 0 := by
    calc Matrix.diagonal lam * Matrix.diagonal w
        = (Qᵀ * Q) * (Matrix.diagonal lam * Matrix.diagonal w) * (Qᵀ * Q) := by
            rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Q * (Matrix.diagonal lam * Matrix.diagonal w) * Qᵀ) * Q := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hprod_diag, Matrix.mul_zero, Matrix.zero_mul]
  have hcs : ∀ i : Fin n, lam i * w i = 0 := fun i ↦ by
    rw [Matrix.diagonal_mul_diagonal] at hdiag_zero
    simpa using congrFun (congrFun hdiag_zero i) i
  have hrX : X.toMatrix.rank = (Finset.univ.filter fun i : Fin n ↦ lam i ≠ 0).card := by
    rw [rank_conj_orthogonal hQQt hX_eq, Fintype.card_subtype]
  have hrS : S.toMatrix.rank = (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0).card := by
    rw [rank_conj_orthogonal hQQt hS_eq, Fintype.card_subtype]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ lam i ≠ 0)
      (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0) := by
    rw [Finset.disjoint_filter]
    intro i _ hli hwi
    exact mul_ne_zero hli hwi (hcs i)
  rw [hrX, hrS, ← Finset.card_union_of_disjoint hdisj]
  calc (Finset.univ.filter (fun i : Fin n ↦ lam i ≠ 0) ∪
          Finset.univ.filter (fun i : Fin n ↦ w i ≠ 0)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- **Strict complementarity characterization**: given a simultaneous orthogonal diagonalization
`X.toMatrix = Q * diagonal lam * Qᵀ`, `S.toMatrix = Q * diagonal w * Qᵀ` with `λ_i w_i = 0`,
`X.toMatrix.rank + S.toMatrix.rank = n` holds if and only if for every `i`, exactly one of
`lam i = 0` and `w i = 0` holds. -/
theorem strictComplementarity_iff_xor_zero {n : ℕ}
    {X S : Matrix.SymmFrobenius (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ} {lam w : Fin n → ℝ}
    (hQQt : Q * Qᵀ = 1)
    (hX_eq : X.toMatrix = Q * Matrix.diagonal lam * Qᵀ)
    (hS_eq : S.toMatrix = Q * Matrix.diagonal w * Qᵀ)
    (hcs : ∀ i : Fin n, lam i * w i = 0) :
    X.toMatrix.rank + S.toMatrix.rank = n ↔ ∀ i : Fin n, (lam i = 0) ≠ (w i = 0) := by
  classical
  let s₁ := Finset.univ.filter fun i : Fin n ↦ lam i ≠ 0
  let s₂ := Finset.univ.filter fun i : Fin n ↦ w i ≠ 0
  have hrX : X.toMatrix.rank = s₁.card := by
    rw [rank_conj_orthogonal hQQt hX_eq, Fintype.card_subtype]
  have hrS : S.toMatrix.rank = s₂.card := by
    rw [rank_conj_orthogonal hQQt hS_eq, Fintype.card_subtype]
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_filter]
    intro i _ hli hwi
    exact mul_ne_zero hli hwi (hcs i)
  have hsum : X.toMatrix.rank + S.toMatrix.rank = (s₁ ∪ s₂).card := by
    rw [hrX, hrS, Finset.card_union_of_disjoint hdisj]
  rw [hsum]
  constructor
  · intro hcard i
    have huniv : s₁ ∪ s₂ = Finset.univ :=
      Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin n).symm)
    have himem : i ∈ s₁ ∪ s₂ := huniv ▸ Finset.mem_univ i
    rcases Finset.mem_union.mp himem with hi | hi
    · have hli : lam i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hwi : w i = 0 := (mul_eq_zero.mp (hcs i)).resolve_left hli
      intro heq
      exact hli (heq.symm ▸ hwi)
    · have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hli : lam i = 0 := (mul_eq_zero.mp (hcs i)).resolve_right hwi
      intro heq
      exact hwi (heq ▸ hli)
  · intro hxor
    have huniv : s₁ ∪ s₂ = Finset.univ := by
      ext i
      simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_contra hboth
      push Not at hboth
      exact hxor i (propext (iff_of_true hboth.1 hboth.2))
    rw [huniv, Finset.card_univ, Fintype.card_fin]

private lemma not_posSemidef_sub_of_ne {n : ℕ} {X₁ X₂ : Matrix.SymmFrobenius (Fin n)}
    (hne : X₁ ≠ X₂) :
    ¬ (X₂ - X₁).toMatrix.PosSemidef ∨ ¬ (X₁ - X₂).toMatrix.PosSemidef := by
  by_contra hboth
  push Not at hboth
  have hzero : (X₂ - X₁).toMatrix = 0 := by
    have hD_herm := (X₂ - X₁).isHermitian_toMatrix
    rw [← hD_herm.eigenvalues_eq_zero_iff]
    ext i
    have hnn1 : 0 ≤ hD_herm.eigenvalues i := hboth.1.eigenvalues_nonneg i
    have hv := hD_herm.mulVec_eigenvectorBasis i
    let v : Fin n → ℝ := (hD_herm.eigenvectorBasis i).ofLp
    have hnorm1 : v ⬝ᵥ v = 1 := by
      have h1 := (hD_herm.eigenvectorBasis.orthonormal.1 i)
      have hsq := EuclideanSpace.norm_sq_eq (hD_herm.eigenvectorBasis i)
      rw [h1, one_pow] at hsq
      simpa [v, dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq.symm
    have hq_eq : v ⬝ᵥ ((X₂ - X₁).toMatrix *ᵥ v) = hD_herm.eigenvalues i := by
      have hmv : (X₂ - X₁).toMatrix *ᵥ v = hD_herm.eigenvalues i • v := by
        simpa [v] using hv
      rw [hmv, dotProduct_smul, smul_eq_mul, hnorm1, mul_one]
    have hneg_eq : (X₁ - X₂).toMatrix = -(X₂ - X₁).toMatrix := by
      rw [← map_neg, neg_sub]
    have hq_le : 0 ≤ -(v ⬝ᵥ ((X₂ - X₁).toMatrix *ᵥ v)) := by
      have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hboth.2).2 v
      rw [hneg_eq, Matrix.neg_mulVec, dotProduct_neg, star_trivial] at h2
      exact h2
    simp only [Pi.zero_apply]
    linarith
  apply hne
  have hsub0 : X₂ - X₁ = 0 := by
    ext i j
    exact congrFun (congrFun hzero i) j
  exact (sub_eq_zero.mp hsub0).symm

private lemma false_of_strictCompl_and_neg_dir {m n : ℕ}
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin m)} {SStar : Matrix.SymmFrobenius (Fin n)}
    (hSopt : IsDualOptimal A b C yStar SStar)
    (hgap : ∀ X : Matrix.SymmFrobenius (Fin n),
      IsPrimalOptimal A b C X → ⟪C, X⟫_ℝ = ⟪b, yStar⟫_ℝ)
    (hstrict : ∀ X : Matrix.SymmFrobenius (Fin n),
      IsPrimalOptimal A b C X → X.toMatrix.rank + SStar.toMatrix.rank = n)
    {X₁ X₂ : Matrix.SymmFrobenius (Fin n)}
    (hX₁ : IsPrimalOptimal A b C X₁) (hX₂ : IsPrimalOptimal A b C X₂)
    (hnotpsd : ¬ (X₂ - X₁).toMatrix.PosSemidef) : False := by
  classical
  let Δ : Matrix.SymmFrobenius (Fin n) := X₂ - X₁
  have hneg_v : ∃ v : Fin n → ℝ, v ⬝ᵥ (Δ.toMatrix *ᵥ v) < 0 := by
    by_contra hge
    push Not at hge
    exact hnotpsd (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨Δ.isHermitian_toMatrix, fun v ↦ by rw [star_trivial]; exact hge v⟩)
  obtain ⟨v₀, hv₀⟩ := hneg_v
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ (X₁ + t • Δ).toMatrix.PosSemidef}
  have h0_mem : (0 : ℝ) ∈ T := ⟨le_rfl, by simpa using hX₁.1.2⟩
  have hbdd : BddAbove T := by
    refine ⟨-(v₀ ⬝ᵥ (X₁.toMatrix *ᵥ v₀)) / (v₀ ⬝ᵥ (Δ.toMatrix *ᵥ v₀)), ?_⟩
    intro t ht
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ht.2).2 v₀
    rw [star_trivial, map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hq
    have hlt : 0 < -(v₀ ⬝ᵥ (Δ.toMatrix *ᵥ v₀)) := neg_pos.mpr hv₀
    rw [show -(v₀ ⬝ᵥ (X₁.toMatrix *ᵥ v₀)) / (v₀ ⬝ᵥ (Δ.toMatrix *ᵥ v₀)) =
      (v₀ ⬝ᵥ (X₁.toMatrix *ᵥ v₀)) / (-(v₀ ⬝ᵥ (Δ.toMatrix *ᵥ v₀))) by ring]
    rw [le_div_iff₀ hlt]
    linarith
  have hclosed : IsClosed T := by
    have hT_eq : T = Set.Ici (0 : ℝ) ∩
        ⋂ u : Fin n → ℝ, {t : ℝ | 0 ≤ u ⬝ᵥ ((X₁ + t • Δ).toMatrix *ᵥ u)} := by
      ext t
      simp only [T, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
      constructor
      · rintro ⟨ht0, hpsd⟩
        exact ⟨ht0, fun u ↦ by
          simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 u⟩
      · rintro ⟨ht0, hq⟩
        exact ⟨ht0, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
          ⟨(X₁ + t • Δ).isHermitian_toMatrix, fun u ↦ by simpa [star_trivial] using hq u⟩⟩
    rw [hT_eq]
    refine isClosed_Ici.inter (isClosed_iInter fun u ↦ ?_)
    have hcont : Continuous (fun t : ℝ ↦ u ⬝ᵥ ((X₁ + t • Δ).toMatrix *ᵥ u)) := by
      have hfun : (fun t : ℝ ↦ u ⬝ᵥ ((X₁ + t • Δ).toMatrix *ᵥ u)) =
          fun t : ℝ ↦ u ⬝ᵥ (X₁.toMatrix *ᵥ u) + t * (u ⬝ᵥ (Δ.toMatrix *ᵥ u)) := by
        ext t
        rw [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
      rw [hfun]
      fun_prop
    exact isClosed_le continuous_const hcont
  let t₀ : ℝ := sSup T
  have ht₀ : t₀ ∈ T := hclosed.csSup_mem ⟨0, h0_mem⟩ hbdd
  let X₀ : Matrix.SymmFrobenius (Fin n) := X₁ + t₀ • Δ
  have hX₀_opt : IsPrimalOptimal A b C X₀ := by
    refine ⟨⟨?_, ht₀.2⟩, fun X' hX' ↦ ?_⟩
    · simp only [X₀, Δ, map_add, map_smul, map_sub, hX₁.1.1, hX₂.1.1, sub_self, smul_zero, add_zero]
    · have hCX : ⟪C, X₀⟫_ℝ = ⟪C, X₁⟫_ℝ := by
        simp only [X₀, Δ, inner_add_right, inner_smul_right, inner_sub_right, hgap X₁ hX₁,
          hgap X₂ hX₂, sub_self, mul_zero, add_zero]
      rw [hCX]
      exact hX₁.2 X' hX'
  obtain ⟨Q, lam, w, hQtQ, hQQt, hX₀_eq, hS_eq, hcs⟩ :=
    (isOptimal_zeroGap_iff_exists_orthogonal_diag_compl hX₀_opt.1 hSopt.1).mp
      ⟨hX₀_opt, hSopt, hgap X₀ hX₀_opt⟩
  have hxor := (strictComplementarity_iff_xor_zero hQQt hX₀_eq hS_eq hcs).mp (hstrict X₀ hX₀_opt)
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ by
    let u : Fin n → ℝ := Q *ᵥ Pi.single i (1 : ℝ)
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX₀_opt.1.2).2 u
    rw [star_trivial, hX₀_eq] at hq
    have hQu : Qᵀ *ᵥ u = Pi.single i (1 : ℝ) := by
      simp only [u, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
    have hval : u ⬝ᵥ ((Q * Matrix.diagonal lam * Qᵀ) *ᵥ u) = lam i := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec, hQu]
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    linarith
  have hmul_zero : ∀ X : Matrix.SymmFrobenius (Fin n),
      IsPrimalOptimal A b C X → X.toMatrix * SStar.toMatrix = 0 := fun X hX ↦ by
    have hinner0 : ⟪X, SStar⟫_ℝ = 0 := by
      rw [← inner_sub_inner_eq_inner_slack hX.1 hSopt.1.1, hgap X hX, sub_self]
    exact (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
      (ProperCone.mem_psdCone_iff.mpr hX.1.2)
      (ProperCone.mem_psdCone_iff.mpr hSopt.1.2)).mp hinner0
  have hΔS : Δ.toMatrix * SStar.toMatrix = 0 := by
    simp only [Δ, map_sub, Matrix.sub_mul, hmul_zero X₂ hX₂, hmul_zero X₁ hX₁, sub_self]
  let M : Matrix (Fin n) (Fin n) ℝ := Qᵀ * Δ.toMatrix * Q
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Δ.transpose_toMatrix, ← Matrix.mul_assoc]
  have hM_zero_of_w : ∀ i j : Fin n, w i ≠ 0 ∨ w j ≠ 0 → M i j = 0 := by
    have hMw : M * Matrix.diagonal w = 0 := by
      calc M * Matrix.diagonal w
          = (Qᵀ * Δ.toMatrix * Q * Matrix.diagonal w) * (Qᵀ * Q) := by
              rw [hQtQ, Matrix.mul_one]
        _ = Qᵀ * (Δ.toMatrix * (Q * Matrix.diagonal w * Qᵀ)) * Q := by
              simp only [Matrix.mul_assoc]
        _ = Qᵀ * (Δ.toMatrix * SStar.toMatrix) * Q := by rw [← hS_eq]
        _ = 0 := by rw [hΔS, Matrix.mul_zero, Matrix.zero_mul]
    intro i j hij
    rcases hij with hwi | hwj
    · have hentry := congrFun (congrFun hMw j) i
      simp only [Matrix.mul_diagonal, Matrix.zero_apply] at hentry
      have hMji : M j i = 0 := (mul_eq_zero.mp hentry).resolve_right hwi
      have hsym : M i j = M j i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hM_symm j) i
      exact hsym.trans hMji
    · have hentry := congrFun (congrFun hMw i) j
      simp only [Matrix.mul_diagonal, Matrix.zero_apply] at hentry
      exact (mul_eq_zero.mp hentry).resolve_right hwj
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ w i = 0
  let c₀ : ℝ := if hI : I.Nonempty then I.inf' hI lam else 1
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    split_ifs with hI
    · rw [Finset.lt_inf'_iff]
      intro i hi
      have hwi : w i = 0 := (Finset.mem_filter.mp hi).2
      have hli_ne : lam i ≠ 0 := by
        intro hli
        exact hxor i (propext (iff_of_true hli hwi))
      exact lt_of_le_of_ne (hlam_nn i) (Ne.symm hli_ne)
    · exact zero_lt_one
  have hc₀_le : ∀ i ∈ I, c₀ ≤ lam i := fun i hi ↦ by
    dsimp only [c₀]
    rw [dite_eq_left ⟨i, hi⟩]
    exact Finset.inf'_le lam hi
  let K : ℝ := (∑ i : Fin n, ∑ j : Fin n, |M i j|) + 1
  have hK_pos : 0 < K := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    linarith
  let δ : ℝ := c₀ / K
  have hδ_pos : 0 < δ := div_pos hc₀_pos hK_pos
  have hstep_psd : (X₁ + (t₀ + δ) • Δ).toMatrix.PosSemidef := by
    have hrew : X₁ + (t₀ + δ) • Δ = X₀ + δ • Δ := by
      simp only [X₀, add_smul, add_assoc]
    rw [hrew]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(X₀ + δ • Δ).isHermitian_toMatrix, fun u ↦ ?_⟩
    rw [star_trivial, map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    let y : Fin n → ℝ := Qᵀ *ᵥ u
    have hX₀_q : u ⬝ᵥ (X₀.toMatrix *ᵥ u) = ∑ i ∈ I, lam i * y i ^ 2 := by
      rw [hX₀_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      change y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · intro i _ hi
        have hwi : w i ≠ 0 := by simpa [I] using hi
        have hli : lam i = 0 := (mul_eq_zero.mp (hcs i)).resolve_right hwi
        simp [hli]
    have hΔ_q : u ⬝ᵥ (Δ.toMatrix *ᵥ u) = ∑ i ∈ I, ∑ j ∈ I, M i j * (y i * y j) := by
      have hΔ_eq : Δ.toMatrix = Q * M * Qᵀ := by
        simp only [M, ← Matrix.mul_assoc, hQQt, Matrix.one_mul]
        rw [Matrix.mul_assoc, hQQt, Matrix.mul_one]
      rw [hΔ_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      change y ⬝ᵥ (M *ᵥ y) = _
      simp only [dotProduct, Matrix.mulVec]
      have houter : ∑ i : Fin n, y i * ∑ j : Fin n, M i j * y j =
          ∑ i : Fin n, ∑ j : Fin n, M i j * (y i * y j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [houter, ← Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ I)]
        intro j _ hj
        have hwj : w j ≠ 0 := by simpa [I] using hj
        rw [hM_zero_of_w i j (Or.inr hwj), zero_mul]
      · intro i _ hi
        have hwi : w i ≠ 0 := by simpa [I] using hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hM_zero_of_w i j (Or.inl hwi), zero_mul]
    have hS_sq : 0 ≤ ∑ k ∈ I, y k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hX₀_lb : c₀ * (∑ k ∈ I, y k ^ 2) ≤ u ⬝ᵥ (X₀.toMatrix *ᵥ u) := by
      rw [hX₀_q, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hc₀_le i hi) (sq_nonneg _)
    have hΔ_ub : |u ⬝ᵥ (Δ.toMatrix *ᵥ u)| ≤ K * (∑ k ∈ I, y k ^ 2) := by
      rw [hΔ_q]
      calc |∑ i ∈ I, ∑ j ∈ I, M i j * (y i * y j)|
          ≤ ∑ i ∈ I, |∑ j ∈ I, M i j * (y i * y j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ I, ∑ j ∈ I, |M i j * (y i * y j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ I, ∑ j ∈ I, |M i j| * (∑ k ∈ I, y k ^ 2) := by
            refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hyi : y i ^ 2 ≤ ∑ k ∈ I, y k ^ 2 :=
              Finset.single_le_sum (fun k _ ↦ sq_nonneg (y k)) hi
            have hyj : y j ^ 2 ≤ ∑ k ∈ I, y k ^ 2 :=
              Finset.single_le_sum (fun k _ ↦ sq_nonneg (y k)) hj
            have hab : |y i * y j| ≤ (y i ^ 2 + y j ^ 2) / 2 := by
              rw [abs_le]
              constructor <;> nlinarith [sq_nonneg (y i + y j), sq_nonneg (y i - y j)]
            linarith
        _ = (∑ i ∈ I, ∑ j ∈ I, |M i j|) * (∑ k ∈ I, y k ^ 2) := by
            simp only [← Finset.sum_mul]
        _ ≤ K * (∑ k ∈ I, y k ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ hS_sq
            have hle_tot : ∑ i ∈ I, ∑ j ∈ I, |M i j| ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| := by
              refine (Finset.sum_le_sum fun i _ ↦
                Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (M i j)).trans ?_
              exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
                Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i j)
            dsimp only [K]
            linarith
    have hΔ_lb : -(K * (∑ k ∈ I, y k ^ 2)) ≤ u ⬝ᵥ (Δ.toMatrix *ᵥ u) := by
      linarith [(neg_le_abs (u ⬝ᵥ (Δ.toMatrix *ᵥ u))).trans hΔ_ub]
    have hδK : δ * K = c₀ := div_mul_cancel₀ c₀ hK_pos.ne'
    nlinarith
  have hmem_next : t₀ + δ ∈ T := ⟨by linarith [ht₀.1], hstep_psd⟩
  have hle_sup : t₀ + δ ≤ t₀ := le_csSup hbdd hmem_next
  linarith

/-- **Uniqueness under strict complementarity (Section 1.1)**: if `(yStar, SStar)` is dual optimal
with zero duality gap against all primal optimal solutions (as ensured by Slater's conditions
`HasPrimalSlater` and `HasDualSlater`), and every primal optimal solution `X` satisfies strict
complementarity `X.toMatrix.rank + SStar.toMatrix.rank = n`, then the primal optimal solution is
unique. -/
theorem unique_primalOptimal_of_strictComplementarity {m n : ℕ}
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin m)} {SStar : Matrix.SymmFrobenius (Fin n)}
    (hSopt : IsDualOptimal A b C yStar SStar)
    (hgap : ∀ X : Matrix.SymmFrobenius (Fin n),
      IsPrimalOptimal A b C X → ⟪C, X⟫_ℝ = ⟪b, yStar⟫_ℝ)
    (hstrict : ∀ X : Matrix.SymmFrobenius (Fin n),
      IsPrimalOptimal A b C X → X.toMatrix.rank + SStar.toMatrix.rank = n)
    {X₁ X₂ : Matrix.SymmFrobenius (Fin n)}
    (hX₁ : IsPrimalOptimal A b C X₁) (hX₂ : IsPrimalOptimal A b C X₂) :
    X₁ = X₂ := by
  by_contra hne
  rcases not_posSemidef_sub_of_ne hne with h12 | h21
  · exact false_of_strictCompl_and_neg_dir hSopt hgap hstrict hX₁ hX₂ h12
  · exact false_of_strictCompl_and_neg_dir hSopt hgap hstrict hX₂ hX₁ h21

end RankAndStrictComplementarity

/-! ### 4. Concrete nontrivial Fin 2 witness -/

section Witness

/-- Concrete nontrivial `Fin 2` witness satisfying primal and dual Slater conditions, primal and
dual optimality, Lemma 1.1 simultaneous diagonalization with complementary eigenvalues `(1, 0)` and
`(0, 1)`, and strict complementarity `rank X + rank S = 2`. -/
theorem finTwo_slater_kkt_strict_complementarity :
    HasPrimalSlater (sdpConstraintOp ![Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0])
        (WithLp.toLp 2 ![1]) ∧
      HasDualSlater (sdpConstraintOp ![Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0])
        (Matrix.SymmFrobenius.symmSingle 1 1) ∧
      IsPrimalOptimal (sdpConstraintOp ![Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0])
        (WithLp.toLp 2 ![1]) (Matrix.SymmFrobenius.symmSingle 1 1)
        (Matrix.SymmFrobenius.symmSingle 0 0) ∧
      IsDualOptimal (sdpConstraintOp ![Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0])
        (WithLp.toLp 2 ![1]) (Matrix.SymmFrobenius.symmSingle 1 1) (WithLp.toLp 2 ![0])
        (Matrix.SymmFrobenius.symmSingle 1 1) ∧
      (∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (lam w : Fin 2 → ℝ),
        Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
          (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix =
            Q * Matrix.diagonal lam * Qᵀ ∧
          (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1).toMatrix =
            Q * Matrix.diagonal w * Qᵀ ∧
          (∀ i : Fin 2, lam i * w i = 0) ∧
          (∀ i : Fin 2, (lam i = 0) ≠ (w i = 0))) ∧
      (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix.rank +
        (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1).toMatrix.rank = 2 := by
  let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let op : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) := sdpConstraintOp ![A0]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let X : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let S : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  have hinner_00_00 : ⟪A0, Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0⟫_ℝ = 1 := by
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp
  have hinner_00_11 : ⟪A0, Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1⟫_ℝ = 0 := by
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_right]
    simp [A0, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hP : HasPrimalSlater op b := by
    let X₀ : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1
    refine ⟨X₀, ?_, ?_⟩
    · ext i
      fin_cases i
      change (sdpConstraintOp ![A0] X₀).ofLp 0 = b.ofLp 0
      rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one, inner_add_right,
        hinner_00_00, hinner_00_11, add_zero]
      simp [b]
    · have hX₀_eq : X₀.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [X₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      rw [hX₀_eq]
      exact Matrix.PosDef.one
  have hD : HasDualSlater op C := by
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    let S₀ : Matrix.SymmFrobenius (Fin 2) := sdpSlack op C y₀
    refine ⟨y₀, S₀, rfl, ?_⟩
    have hS₀_eq : S₀.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp [S₀]
      rw [sdpSlack_def, adjoint_sdpConstraintOp_apply]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [y₀, C, A0, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    rw [hS₀_eq]
    exact Matrix.PosDef.one
  have hXfeas : IsPrimalFeasible op b X := by
    refine ⟨?_, Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0⟩
    ext i
    fin_cases i
    change (sdpConstraintOp ![A0] X).ofLp 0 = b.ofLp 0
    rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one, hinner_00_00]
    simp [b]
  have hSfeas : IsDualFeasible op C y S := by
    refine ⟨?_, Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 1⟩
    rw [sdpSlack_def, adjoint_sdpConstraintOp_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [y, C, S, A0, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hdiagX : X.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![1, 0] *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hdiagS : S.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![0, 1] *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hcs : ∀ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i * (![0, 1] : Fin 2 → ℝ) i = 0 := by
    intro i; fin_cases i <;> norm_num
  have hxor : ∀ i : Fin 2, ((![1, 0] : Fin 2 → ℝ) i = 0) ≠ ((![0, 1] : Fin 2 → ℝ) i = 0) := by
    intro i; fin_cases i <;> norm_num
  have hopt := (isOptimal_iff_exists_orthogonal_diag_compl hP hD hXfeas hSfeas).mpr
    ⟨1, ![1, 0], ![0, 1], by simp, by simp, hdiagX, hdiagS, hcs⟩
  have hrank : X.toMatrix.rank + S.toMatrix.rank = 2 :=
    (strictComplementarity_iff_xor_zero (by simp) hdiagX hdiagS hcs).mpr hxor
  exact ⟨hP, hD, hopt.1, hopt.2,
    ⟨1, ![1, 0], ![0, 1], by simp, by simp, hdiagX, hdiagS, hcs, hxor⟩, hrank⟩

end Witness

end Papers.arxiv_2510_12374
