module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi,
   "Perturbation Bounds for Low-Rank Inverse Approximations under Noise", arXiv:2510.25571 (v1),
   https://arxiv.org/abs/2510.25571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25571.PosDefPerturbation

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Preconditioned Conjugate Gradient Convergence Analysis (`arXiv:2510.25571v1`)

This module formalizes Appendix B of Tran and Vishnoi
(*"Perturbation Bounds for Low-Rank Inverse Approximations under Noise"*, `arXiv:2510.25571v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Spectral decomposition and SPD structure of `lowRankRegPrecond`**: for `4 * ‖E‖ ≤ λ_n(A)` and
   `0 < τ`, the preconditioner `M = (Ã⁻¹)_p + τ (I - (Ã⁻¹)_p (Ã⁻¹)_p†)` is symmetric positive
   definite with `min ((4/5) ‖A‖⁻¹) τ ≤ λ_min(M)`, and
   `A.pcgPrecondMatrix M = M^{1/2} A M^{1/2}` is symmetric positive definite.
2. **Condition-number estimate (Eq. (15))**: when `0 < τ ≤ ‖A‖⁻¹`,
   `κ₂(M^{1/2} A M^{1/2}) ≤ (5/4) (‖A‖ / (τ λ_n)) (‖(Ã⁻¹)_p - A⁻¹_p‖ + 2 / ‖A‖)`,
   specialized both with `posDef_perturbation_bound` and with the
   classical baseline `eyn_posDef_perturbation_bound`.
3. **Repaired Corollary B.1 and Remark B.2 (`EYM–N` comparison)**: split-preconditioned
   CG energy-norm equivalence `energyNorm_pcgIterate_sub_eq`, relative `A`-energy convergence,
   and Euclidean convergence with the repaired hypotheses `τ ≤ ‖A‖⁻¹` and initial error factor
   `‖x₀ - A⁻¹ b‖_A`.

## Main declarations

- `lowRankRegPrecond_posDef`, `pcgMatrix_posDef`: SPD guarantees for `M` and `M^{1/2} A M^{1/2}`.
- `pcgMatrix_l2CondNumber_le_of_inv_approx`, `pcgMatrix_l2CondNumber_le`,
  `pcgMatrix_l2CondNumber_eyn_le`: condition-number bounds (Eq. (15) and EYM–N).
- `energyNorm_pcgIterate_sub_eq`, `energyNorm_pcgIterate_sub_le_l2CondNumber`:
  split-preconditioned CG error identity and Chebyshev rate bound.
- `pcg_energyNorm_convergence`, `pcg_euclidean_convergence`: repaired Corollary B.1.
- `pcg_energyNorm_convergence_eyn`, `pcg_euclidean_convergence_eyn`: EYM–N PCG comparison remark.

## Source correspondence

- `inverse-arxiv.tex`, Appendix B, lines 1401–1562:
  - `lowRankRegPrecond_posDef`, `pcgMatrix_posDef`: lines 1410–1414, 1474–1500.
  - `pcgMatrix_l2CondNumber_le_of_inv_approx`, `pcgMatrix_l2CondNumber_le`: Eq. (15),
    lines 1473–1523.
  - `pcg_energyNorm_convergence`, `pcg_euclidean_convergence`: repaired Corollary B.1,
    lines 1431–1471 and 1524.
  - `pcgMatrix_l2CondNumber_eyn_le`, `pcg_energyNorm_convergence_eyn`,
    `pcg_euclidean_convergence_eyn`: Remark B.2 at lines 1527–1561.

## Formalization notes

- Corollary B.1 (`inverse-arxiv.tex`, lines 1431–1448): the formalization requires
  the regularization bound `τ ≤ ‖A‖⁻¹` (introduced in the proof at line 1500) in the theorem
  hypotheses, states the `A`-energy bound as a relative error reduction, and includes the initial
  error factor `A.energyNorm (x₀ - A⁻¹.toEuclideanLin b)` inside the logarithm of the Euclidean
  iteration bound; see `README.md` (`## Formalization Notes`).
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

/-! ### 1. Eigenbasis Diagonalization and SPD Structure of `lowRankRegPrecond` -/

section PreconditionerSPD

private lemma toEuclideanLin_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id :=
  Matrix.toLpLin_one 2

private lemma toEuclideanLin_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin :=
  Matrix.toLpLin_mul_same 2 A B

private lemma posDef_toEuclideanLin_rightSingularBasis_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι))) :
    B.toEuclideanLin (B.toEuclideanLin.rightSingularBasis i) =
      (B.toEuclideanLin.singularValues i) • B.toEuclideanLin.rightSingularBasis i := by
  let L := B.toEuclideanLin
  let v := L.rightSingularBasis
  let σ := L.singularValues i
  have hgram : (B * B).toEuclideanLin (v i) = (σ ^ 2 : ℝ) • v i := by
    have hadj : LinearMap.adjoint L = L := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB.isHermitian.eq]
    have hL : (B * B).toEuclideanLin = LinearMap.adjoint L ∘ₗ L := by
      rw [hadj]; exact toEuclideanLin_mul B B
    rw [hL]
    simpa [L, v, σ] using L.adjoint_comp_self_rightSingularBasis i
  have hfac : (B + σ • (1 : Matrix ι ι ℝ)) * (B - σ • (1 : Matrix ι ι ℝ)) =
      B * B - (σ ^ 2) • (1 : Matrix ι ι ℝ) := by
    calc (B + σ • (1 : Matrix ι ι ℝ)) * (B - σ • (1 : Matrix ι ι ℝ))
        = B * B - B * (σ • (1 : Matrix ι ι ℝ)) +
            ((σ • (1 : Matrix ι ι ℝ)) * B -
              (σ • (1 : Matrix ι ι ℝ)) * (σ • (1 : Matrix ι ι ℝ))) := by
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
      _ = B * B - σ • B + (σ • B - (σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
            smul_smul, sq]
      _ = B * B - (σ ^ 2) • (1 : Matrix ι ι ℝ) := by abel
  have hzero : (B + σ • (1 : Matrix ι ι ℝ)).toEuclideanLin
      ((B - σ • (1 : Matrix ι ι ℝ)).toEuclideanLin (v i)) = 0 := by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hfac, map_sub, map_smul,
      toEuclideanLin_one, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hgram, sub_self]
  have hpos : (B + σ • (1 : Matrix ι ι ℝ)).PosDef :=
    hB.add_posSemidef (Matrix.PosSemidef.one.smul (L.singularValues_nonneg i))
  have hinj : Function.Injective (B + σ • (1 : Matrix ι ι ℝ)).toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2
      ((Matrix.mulVec_injective_iff_isUnit.mpr hpos.isUnit) (congrArg WithLp.ofLp hxy))
  have hsub0 : (B - σ • (1 : Matrix ι ι ℝ)).toEuclideanLin (v i) = 0 :=
    hinj (hzero.trans (map_zero _).symm)
  rw [map_sub, map_smul, toEuclideanLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hsub0
  exact hsub0

private lemma isHermitian_of_toEuclideanLin_on_orthonormalBasis {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) {T : Matrix ι ι ℝ} {d : κ → ℝ}
    (hT : ∀ i : κ, T.toEuclideanLin (v i) = d i • v i) :
    T.IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff]
  intro x y
  have hTx : T.toEuclideanLin x = ∑ i, (⟪v i, x⟫_ℝ * d i) • v i := by
    calc T.toEuclideanLin x
        = T.toEuclideanLin (∑ i, ⟪v i, x⟫_ℝ • v i) := by rw [v.sum_repr' x]
      _ = ∑ i, ⟪v i, x⟫_ℝ • (d i • v i) := by simp only [map_sum, map_smul, hT]
      _ = ∑ i, (⟪v i, x⟫_ℝ * d i) • v i := by simp only [smul_smul]
  have hTy : T.toEuclideanLin y = ∑ i, (⟪v i, y⟫_ℝ * d i) • v i := by
    calc T.toEuclideanLin y
        = T.toEuclideanLin (∑ i, ⟪v i, y⟫_ℝ • v i) := by rw [v.sum_repr' y]
      _ = ∑ i, ⟪v i, y⟫_ℝ • (d i • v i) := by simp only [map_sum, map_smul, hT]
      _ = ∑ i, (⟪v i, y⟫_ℝ * d i) • v i := by simp only [smul_smul]
  calc ⟪T.toEuclideanLin x, y⟫_ℝ
      = ∑ i, ⟪v i, x⟫_ℝ * d i * ⟪v i, y⟫_ℝ := by
          rw [hTx, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_left, RCLike.conj_to_real]
    _ = ∑ i, ⟪v i, y⟫_ℝ * d i * ⟪x, v i⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm x (v i)]; ring
    _ = ⟪x, T.toEuclideanLin y⟫_ℝ := by
          rw [hTy, inner_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_right]

private lemma inner_toEuclideanLin_eq_sum_of_eigenbasis {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) {T : Matrix ι ι ℝ} {d : κ → ℝ}
    (hT : ∀ i : κ, T.toEuclideanLin (v i) = d i • v i) (x : EuclideanSpace ℝ ι) :
    ⟪x, T.toEuclideanLin x⟫_ℝ = ∑ i, d i * ‖⟪v i, x⟫_ℝ‖ ^ 2 := by
  have hTx : T.toEuclideanLin x = ∑ i, (⟪v i, x⟫_ℝ * d i) • v i := by
    calc T.toEuclideanLin x
        = T.toEuclideanLin (∑ i, ⟪v i, x⟫_ℝ • v i) := by rw [v.sum_repr' x]
      _ = ∑ i, ⟪v i, x⟫_ℝ • (d i • v i) := by simp only [map_sum, map_smul, hT]
      _ = ∑ i, (⟪v i, x⟫_ℝ * d i) • v i := by simp only [smul_smul]
  rw [hTx, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, real_inner_comm x (v i), Real.norm_eq_abs, sq_abs]
  ring

private lemma posSemidef_of_eigenbasis_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) {T : Matrix ι ι ℝ} {d : κ → ℝ}
    (hT : ∀ i : κ, T.toEuclideanLin (v i) = d i • v i) (hd : ∀ i : κ, 0 ≤ d i) :
    T.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_toEuclideanLin_on_orthonormalBasis v hT) fun x ↦ ?_
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hinner : star x ⬝ᵥ T *ᵥ x = ⟪u, T.toEuclideanLin u⟫_ℝ := by
    simpa [u] using (Matrix.inner_toEuclideanCLM T u u).symm
  rw [hinner, inner_toEuclideanLin_eq_sum_of_eigenbasis v hT u]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)

private lemma posDef_of_forall_norm_sq_le_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ) :
    M.PosDef ∧ c ≤ hM.minEigenvalue := by
  have hM_pd : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun x hx ↦ ?_
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h0 ↦ hx (by
      ext i; simpa [v] using congr_fun (congr_arg WithLp.ofLp h0) i)
    have hpos : 0 < c * ‖v‖ ^ 2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv))
    have hinner : ⟪v, M.toEuclideanLin v⟫_ℝ = star x ⬝ᵥ M *ᵥ x := by
      simpa [v] using Matrix.inner_toEuclideanCLM M v v
    exact hpos.trans_le (hinner ▸ hquad v)
  obtain ⟨⟨j, hj⟩, _⟩ := hM.isLeast_range_eigenvalues_minEigenvalue
  let w : EuclideanSpace ℝ ι := hM.eigenvectorBasis j
  have hw1 : ‖w‖ = 1 := hM.eigenvectorBasis.orthonormal.1 j
  have hMw : M.toEuclideanLin w = hM.eigenvalues j • w := by
    apply WithLp.ofLp_injective 2
    simpa [w] using hM.mulVec_eigenvectorBasis j
  have hmin : c ≤ hM.minEigenvalue := by
    have h := hquad w
    rw [hw1, one_pow, mul_one, hMw, inner_smul_right, real_inner_self_eq_norm_sq, hw1,
      one_pow, mul_one, hj] at h
    exact h
  exact ⟨hM_pd, hmin⟩

private lemma truncatedSVD_eigenbasis_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) (p : ℕ) :
    let v := B.toEuclideanLin.rightSingularBasis
    let σ := B.toEuclideanLin.singularValues
    let P := B.truncatedSVD p
    (∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)), 0 < σ i) ∧
      (∀ i, P.toEuclideanLin (v i) = (if (i : ℕ) < p then σ i else 0) • v i) ∧
      P.IsHermitian ∧
      (∀ i, (P * P.pinv).toEuclideanLin (v i) = (if (i : ℕ) < p then (1 : ℝ) else 0) • v i) := by
  intro v σ P
  have hB_eig : ∀ i, B.toEuclideanLin (v i) = σ i • v i :=
    posDef_toEuclideanLin_rightSingularBasis_eq hB
  have hσ_pos : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)), 0 < σ i := fun i ↦ by
    refine lt_of_le_of_ne (B.toEuclideanLin.singularValues_nonneg i) fun h0 ↦ ?_
    have hinj : Function.Injective B.toEuclideanLin := fun x y hxy ↦
      WithLp.ofLp_injective 2
        ((Matrix.mulVec_injective_iff_isUnit.mpr hB.isUnit) (congrArg WithLp.ofLp hxy))
    have hv0 : v i = 0 := hinj (by rw [hB_eig i, ← h0, zero_smul, map_zero])
    have hv1 := v.orthonormal.1 i
    rw [hv0, norm_zero] at hv1
    exact zero_ne_one hv1
  have hP_eig : ∀ i, P.toEuclideanLin (v i) = (if (i : ℕ) < p then σ i else 0) • v i := by
    intro i
    rw [PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis]
    split_ifs with hi
    · exact hB_eig i
    · rw [zero_smul]
  have hP_herm : P.IsHermitian := isHermitian_of_toEuclideanLin_on_orthonormalBasis v hP_eig
  have hproj_eig :
      ∀ i, (P * P.pinv).toEuclideanLin (v i) = (if (i : ℕ) < p then (1 : ℝ) else 0) • v i := by
    intro i
    by_cases hi : (i : ℕ) < p
    · simp only [hi, ↓reduceIte, one_smul]
      have hmul : (P * P.pinv).toEuclideanLin (σ i • v i) = σ i • v i := by
        have hPvi : P.toEuclideanLin (v i) = σ i • v i := by simpa [hi] using hP_eig i
        calc (P * P.pinv).toEuclideanLin (σ i • v i)
            = (P * P.pinv).toEuclideanLin (P.toEuclideanLin (v i)) := by rw [hPvi]
          _ = (P * P.pinv * P).toEuclideanLin (v i) := by
              rw [← LinearMap.comp_apply, ← toEuclideanLin_mul]
          _ = P.toEuclideanLin (v i) := by rw [Matrix.mul_pinv_mul_self P]
          _ = σ i • v i := hPvi
      rw [map_smul] at hmul
      exact smul_right_injective (EuclideanSpace ℝ ι) (hσ_pos i).ne' hmul
    · simp only [hi, ↓reduceIte, zero_smul]
      have hPP_eq : P * P.pinv = P.pinvᴴ * P := by
        calc P * P.pinv = (P * P.pinv)ᴴ := (Matrix.isHermitian_mul_pinv P).eq.symm
          _ = P.pinvᴴ * Pᴴ := Matrix.conjTranspose_mul P P.pinv
          _ = P.pinvᴴ * P := by rw [hP_herm.eq]
      have hPvi : P.toEuclideanLin (v i) = 0 := by simpa [hi] using hP_eig i
      rw [hPP_eq, toEuclideanLin_mul, LinearMap.comp_apply, hPvi, map_zero]
  exact ⟨hσ_pos, hP_eig, hP_herm, hproj_eig⟩

private lemma posDef_add_of_four_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian)
    (hpert : 4 * ‖E‖ ≤ hA.isHermitian.minEigenvalue) : (A + E).PosDef := by
  have hAB : ‖A - (A + E)‖ ≤ (1 / 4 : ℝ) * hA.isHermitian.minEigenvalue := by
    rw [sub_add_cancel_left, norm_neg]
    linarith
  exact hA.posDef_of_l2_opNorm_sub_le (hA.isHermitian.add hE) (b := 1 / 4) (by norm_num) hAB

private lemma lowRankRegPrecond_posDef_and_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian) (p : ℕ)
    (hpert : 4 * ‖E‖ ≤ hA.isHermitian.minEigenvalue) {τ : ℝ} (hτ : 0 < τ) :
    let M := lowRankRegPrecond (A + E) p τ
    ∃ hM : M.PosDef,
      min ((4 / 5 : ℝ) * ‖A‖⁻¹) τ ≤ hM.isHermitian.minEigenvalue := by
  have hAE_pd : (A + E).PosDef := posDef_add_of_four_norm_le hA hE hpert
  let B := (A + E)⁻¹
  have hB : B.PosDef := hAE_pd.inv
  obtain ⟨_, hP_eig, _, hproj_eig⟩ := truncatedSVD_eigenbasis_spec hB p
  let v := B.toEuclideanLin.rightSingularBasis
  let σ := B.toEuclideanLin.singularValues
  let P := B.truncatedSVD p
  let M := lowRankRegPrecond (A + E) p τ
  have hM_eq : M = P + τ • (1 - P * P.pinv) := lowRankRegPrecond_def (A + E) p τ
  let μ : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) → ℝ := fun i ↦
    if (i : ℕ) < p then σ i else τ
  have hM_eig : ∀ i, M.toEuclideanLin (v i) = μ i • v i := fun i ↦ by
    have hP_eig' := hP_eig i
    have hproj_eig' := hproj_eig i
    dsimp only [v, σ, P] at hP_eig' hproj_eig' ⊢
    rw [hM_eq, map_add, map_smul, map_sub, toEuclideanLin_one, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, hP_eig', hproj_eig']
    dsimp only [μ, v, σ]
    split_ifs <;> simp
  have hM_herm : M.IsHermitian := isHermitian_of_toEuclideanLin_on_orthonormalBasis v hM_eig
  have hA_norm_pos : 0 < ‖A‖ := by
    rw [hA.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact hA.minEigenvalue_pos.trans_le hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hmin_le_A : hA.isHermitian.minEigenvalue ≤ ‖A‖ := by
    rw [hA.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hAE_norm_pos : 0 < ‖A + E‖ := by
    rw [hAE_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact hAE_pd.minEigenvalue_pos.trans_le hAE_pd.isHermitian.minEigenvalue_le_maxEigenvalue
  have hAE_norm_le : ‖A + E‖ ≤ (5 / 4 : ℝ) * ‖A‖ := by
    calc ‖A + E‖ ≤ ‖A‖ + ‖E‖ := norm_add_le A E
      _ ≤ ‖A‖ + hA.isHermitian.minEigenvalue / 4 := by linarith
      _ ≤ ‖A‖ + ‖A‖ / 4 := by linarith
      _ = (5 / 4 : ℝ) * ‖A‖ := by ring
  have hB_min_ge : (4 / 5 : ℝ) * ‖A‖⁻¹ ≤ hB.isHermitian.minEigenvalue := by
    rw [show hB.isHermitian.minEigenvalue = hAE_pd.isHermitian.maxEigenvalue⁻¹ from
      hAE_pd.minEigenvalue_inv, ← hAE_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]
    calc (4 / 5 : ℝ) * ‖A‖⁻¹ = ((5 / 4 : ℝ) * ‖A‖)⁻¹ := by field_simp
      _ ≤ ‖A + E‖⁻¹ := inv_anti₀ hAE_norm_pos hAE_norm_le
  have hσ_ge : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)),
      hB.isHermitian.minEigenvalue ≤ σ i := fun i ↦ by
    have hq := hB.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (v i)
    have hv1 := v.orthonormal.1 i
    have hBeig := posDef_toEuclideanLin_rightSingularBasis_eq hB i
    rw [RCLike.re_to_real, hv1, one_pow, mul_one, show B.toEuclideanLin (v i) = σ i • v i from
      hBeig, inner_smul_right, real_inner_self_eq_norm_sq, hv1, one_pow, mul_one] at hq
    exact hq
  let c := min ((4 / 5 : ℝ) * ‖A‖⁻¹) τ
  have hc_pos : 0 < c := lt_min (by positivity) hτ
  have hc_le : ∀ i, c ≤ μ i := fun i ↦ by
    dsimp only [μ]
    split_ifs
    · exact (min_le_left _ _).trans (hB_min_ge.trans (hσ_ge i))
    · exact min_le_right _ _
  have hquad : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := fun x ↦ by
    rw [inner_toEuclideanLin_eq_sum_of_eigenbasis v hM_eig x, ← v.sum_sq_norm_inner_right x,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [v.repr_apply_apply] using mul_le_mul_of_nonneg_right (hc_le i) (sq_nonneg _)
  obtain ⟨hM_pd, hM_min⟩ := posDef_of_forall_norm_sq_le_inner hM_herm hc_pos hquad
  exact ⟨hM_pd, hM_min⟩

/-- For positive definite `A`, symmetric `E` with `4 * ‖E‖ ≤ λ_min(A)`, any rank `p : ℕ`, and
`0 < τ`, the low-rank-plus-regularization preconditioner `lowRankRegPrecond (A + E) p τ` is
symmetric positive definite. -/
theorem lowRankRegPrecond_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian) (p : ℕ)
    (hpert : 4 * ‖E‖ ≤ hA.isHermitian.minEigenvalue) {τ : ℝ} (hτ : 0 < τ) :
    (lowRankRegPrecond (A + E) p τ).PosDef :=
  (lowRankRegPrecond_posDef_and_minEigenvalue hA hE p hpert hτ).1

/-- For positive definite `A`, symmetric `E` with `4 * ‖E‖ ≤ λ_min(A)`, any rank `p : ℕ`, and
`0 < τ`, the symmetrized preconditioned matrix
`A.pcgPrecondMatrix (lowRankRegPrecond (A + E) p τ)` is symmetric positive definite. -/
theorem pcgMatrix_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian) (p : ℕ)
    (hpert : 4 * ‖E‖ ≤ hA.isHermitian.minEigenvalue) {τ : ℝ} (hτ : 0 < τ) :
    (A.pcgPrecondMatrix (lowRankRegPrecond (A + E) p τ)).PosDef :=
  Matrix.posDef_pcgPrecondMatrix hA (lowRankRegPrecond_posDef hA hE p hpert hτ)

end PreconditionerSPD

/-! ### 2. Condition Number Estimates (Eq. (15) and EYM–N Baseline) -/

section CondNumberBounds

private lemma l2_opNorm_le_one_of_posSemidef_of_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef) :
    ‖Q‖ ≤ 1 := by
  rw [hQ.l2_opNorm_eq_maxEigenvalue]
  obtain ⟨⟨j, hj⟩, _⟩ := hQ.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue
  let w : EuclideanSpace ℝ ι := hQ.isHermitian.eigenvectorBasis j
  have hw1 : ‖w‖ = 1 := hQ.isHermitian.eigenvectorBasis.orthonormal.1 j
  have hQw : Q.toEuclideanLin w = hQ.isHermitian.eigenvalues j • w := by
    apply WithLp.ofLp_injective 2
    simpa [w] using hQ.isHermitian.mulVec_eigenvectorBasis j
  have hnonneg : 0 ≤ ⟪w, (1 - Q).toEuclideanLin w⟫_ℝ := by
    change 0 ≤ ⟪w, (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - Q)) w⟫_ℝ
    rw [Matrix.inner_toEuclideanCLM]
    simpa using hQ1.dotProduct_mulVec_nonneg w.ofLp
  rw [map_sub, toEuclideanLin_one, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right,
    real_inner_self_eq_norm_sq, hw1, one_pow, hQw, inner_smul_right, real_inner_self_eq_norm_sq,
    hw1, one_pow, mul_one, hj] at hnonneg
  linarith

private lemma l2_opNorm_sqrt_mul_truncatedSVD_inv_mul_sqrt_le_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (p : ℕ) :
    ‖CFC.sqrt A * (A⁻¹).truncatedSVD p * CFC.sqrt A‖ ≤ 1 := by
  let P₀ := (A⁻¹).truncatedSVD p
  let S := CFC.sqrt A
  obtain ⟨_, hP_eig, _, _⟩ := truncatedSVD_eigenbasis_spec hA.inv p
  let v := A⁻¹.toEuclideanLin.rightSingularBasis
  let σ := A⁻¹.toEuclideanLin.singularValues
  have hAinv_eig : ∀ i, A⁻¹.toEuclideanLin (v i) = σ i • v i :=
    posDef_toEuclideanLin_rightSingularBasis_eq hA.inv
  have hP_psd : P₀.PosSemidef := posSemidef_of_eigenbasis_nonneg v hP_eig fun i ↦ by
    split_ifs
    · exact A⁻¹.toEuclideanLin.singularValues_nonneg i
    · exact le_rfl
  have hsub_eig : ∀ i, (A⁻¹ - P₀).toEuclideanLin (v i) =
      (if (i : ℕ) < p then (0 : ℝ) else σ i) • v i := fun i ↦ by
    dsimp only [v, σ] at hAinv_eig hP_eig ⊢
    rw [map_sub, LinearMap.sub_apply, hAinv_eig i, hP_eig i]
    split_ifs <;> simp
  have hsub_psd : (A⁻¹ - P₀).PosSemidef := posSemidef_of_eigenbasis_nonneg v hsub_eig fun i ↦ by
    split_ifs
    · exact le_rfl
    · exact A⁻¹.toEuclideanLin.singularValues_nonneg i
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSAS : S * A⁻¹ * S = 1 := by
    have hAinv : A⁻¹ = S⁻¹ * S⁻¹ := by rw [← hS_sq, Matrix.mul_inv_rev]
    calc S * A⁻¹ * S = S * (S⁻¹ * S⁻¹) * S := by rw [hAinv]
      _ = (S * S⁻¹) * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv S hS_det, Matrix.nonsing_inv_mul S hS_det, Matrix.mul_one]
  have hQ_psd : (S * P₀ * S).PosSemidef := by
    simpa only [S, hS_herm.eq] using hP_psd.mul_mul_conjTranspose_same S
  have hQ1_psd : (1 - S * P₀ * S).PosSemidef := by
    have hdiff : 1 - S * P₀ * S = S * (A⁻¹ - P₀) * Sᴴ := by
      rw [hS_herm.eq, Matrix.mul_sub, Matrix.sub_mul, hSAS]
    rw [hdiff]
    exact hsub_psd.mul_mul_conjTranspose_same S
  exact l2_opNorm_le_one_of_posSemidef_of_le_one hQ_psd hQ1_psd

/-- **Condition-number bound in terms of truncated-inverse approximation error**
(Eq. (15), `inverse-arxiv.tex`): for positive definite `A`, symmetric `E` with
`4 * ‖E‖ ≤ λ_min(A)`, any `p : ℕ`, and `0 < τ ≤ ‖A‖⁻¹`, the symmetrized preconditioned matrix
`A.pcgPrecondMatrix (lowRankRegPrecond (A + E) p τ)` satisfies
`κ₂(M^{1/2} A M^{1/2}) ≤ (5/4) * (‖A‖ / (τ * λ_min(A))) * (‖(Ã⁻¹)_p - A⁻¹_p‖ + 2 / ‖A‖)`. -/
theorem pcgMatrix_l2CondNumber_le_of_inv_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian) (p : ℕ)
    (hpert : 4 * ‖E‖ ≤ hA.isHermitian.minEigenvalue)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ ‖A‖⁻¹) :
    (A.pcgPrecondMatrix (lowRankRegPrecond (A + E) p τ)).l2CondNumber ≤
      (5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
        (‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ + 2 / ‖A‖) := by
  let M := lowRankRegPrecond (A + E) p τ
  let H := A.pcgPrecondMatrix M
  obtain ⟨hM, hM_min_ge⟩ := lowRankRegPrecond_posDef_and_minEigenvalue hA hE p hpert hτ_pos
  have hM_min : (4 / 5 : ℝ) * τ ≤ hM.isHermitian.minEigenvalue :=
    (le_min (mul_le_mul_of_nonneg_left hτ_le (by norm_num)) (by linarith)).trans hM_min_ge
  have hH : H.PosDef := Matrix.posDef_pcgPrecondMatrix hA hM
  have hA_norm_pos : 0 < ‖A‖ := by
    rw [hA.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact hA.minEigenvalue_pos.trans_le hA.isHermitian.minEigenvalue_le_maxEigenvalue
  let S_A := CFC.sqrt A
  let S_M := CFC.sqrt M
  have hSA_herm : S_A.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hSM_herm : S_M.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hSA_sq : S_A * S_A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSM_sq : S_M * S_M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hSA_norm_sq : ‖S_A‖ * ‖S_A‖ = ‖A‖ := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self S_A
    rw [hSA_herm.eq, hSA_sq] at h1
    exact h1.symm
  have hH_norm_eq : ‖H‖ = ‖S_A * M * S_A‖ := by
    let X := S_M * S_A
    have hXX : X * Xᴴ = H := by
      dsimp only [X, H]
      rw [Matrix.pcgPrecondMatrix_def, Matrix.conjTranspose_mul, hSA_herm.eq, hSM_herm.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc S_A S_A S_M, hSA_sq, Matrix.mul_assoc]
    have hXX' : Xᴴ * X = S_A * M * S_A := by
      dsimp only [X]
      rw [Matrix.conjTranspose_mul, hSA_herm.eq, hSM_herm.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc S_M S_M S_A, hSM_sq, Matrix.mul_assoc]
    rw [← hXX, ← hXX']
    calc ‖X * Xᴴ‖ = ‖(Xᴴ)ᴴ * Xᴴ‖ := by rw [Matrix.conjTranspose_conjTranspose]
      _ = ‖Xᴴ‖ * ‖Xᴴ‖ := Matrix.l2_opNorm_conjTranspose_mul_self Xᴴ
      _ = ‖X‖ * ‖X‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ = ‖Xᴴ * X‖ := (Matrix.l2_opNorm_conjTranspose_mul_self X).symm
  let P := ((A + E)⁻¹).truncatedSVD p
  let P₀ := (A⁻¹).truncatedSVD p
  have hM_decomp : M = (P - P₀) + P₀ + τ • (1 - P * P.pinv) := by
    dsimp only [M, P, P₀]; rw [lowRankRegPrecond_def]; abel
  have hSAS_decomp : S_A * M * S_A =
      S_A * (P - P₀) * S_A + S_A * P₀ * S_A + τ • (S_A * (1 - P * P.pinv) * S_A) := by
    rw [hM_decomp, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hterm1 : ‖S_A * (P - P₀) * S_A‖ ≤ ‖P - P₀‖ * ‖A‖ := by
    calc ‖S_A * (P - P₀) * S_A‖ ≤ ‖S_A * (P - P₀)‖ * ‖S_A‖ := norm_mul_le _ _
      _ ≤ (‖S_A‖ * ‖P - P₀‖) * ‖S_A‖ := by gcongr; exact norm_mul_le _ _
      _ = ‖S_A‖ * ‖S_A‖ * ‖P - P₀‖ := by ring
      _ = ‖P - P₀‖ * ‖A‖ := by rw [hSA_norm_sq, mul_comm]
  have hterm2 : ‖S_A * P₀ * S_A‖ ≤ 1 :=
    l2_opNorm_sqrt_mul_truncatedSVD_inv_mul_sqrt_le_one hA p
  have hproj_norm : ‖1 - P * P.pinv‖ ≤ 1 := by
    have hAE_pd : (A + E).PosDef := posDef_add_of_four_norm_le hA hE hpert
    obtain ⟨_, _, _, hproj_eig⟩ := truncatedSVD_eigenbasis_spec hAE_pd.inv p
    let v := ((A + E)⁻¹).toEuclideanLin.rightSingularBasis
    let Q := 1 - P * P.pinv
    have hQ_eig : ∀ i, Q.toEuclideanLin (v i) = (if (i : ℕ) < p then (0 : ℝ) else 1) • v i :=
      fun i ↦ by
        have hproj' := hproj_eig i
        dsimp only [Q, v, P] at hproj' ⊢
        rw [map_sub, toEuclideanLin_one, LinearMap.sub_apply, LinearMap.id_apply, hproj']
        split_ifs <;> simp
    have hQ_psd : Q.PosSemidef := posSemidef_of_eigenbasis_nonneg v hQ_eig fun i ↦ by
      split_ifs <;> norm_num
    have hQ1_psd : (1 - Q).PosSemidef := by
      have h1Q : 1 - Q = P * P.pinv := by dsimp [Q]; abel
      rw [h1Q]
      exact posSemidef_of_eigenbasis_nonneg v hproj_eig fun i ↦ by split_ifs <;> norm_num
    exact l2_opNorm_le_one_of_posSemidef_of_le_one hQ_psd hQ1_psd
  have hterm3 : ‖τ • (S_A * (1 - P * P.pinv) * S_A)‖ ≤ 1 := by
    have h1 : ‖S_A * (1 - P * P.pinv) * S_A‖ ≤ ‖A‖ := by
      calc ‖S_A * (1 - P * P.pinv) * S_A‖ ≤ ‖S_A * (1 - P * P.pinv)‖ * ‖S_A‖ := norm_mul_le _ _
        _ ≤ (‖S_A‖ * ‖1 - P * P.pinv‖) * ‖S_A‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ (‖S_A‖ * 1) * ‖S_A‖ := by gcongr
        _ = ‖A‖ := by rw [mul_one, hSA_norm_sq]
    rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
    calc τ * ‖S_A * (1 - P * P.pinv) * S_A‖ ≤ τ * ‖A‖ := mul_le_mul_of_nonneg_left h1 hτ_pos.le
      _ ≤ ‖A‖⁻¹ * ‖A‖ := mul_le_mul_of_nonneg_right hτ_le (norm_nonneg A)
      _ = 1 := inv_mul_cancel₀ hA_norm_pos.ne'
  have hH_norm_le : ‖H‖ ≤ ‖A‖ * (‖P - P₀‖ + 2 / ‖A‖) := by
    rw [hH_norm_eq, hSAS_decomp]
    have htri : ‖S_A * (P - P₀) * S_A + S_A * P₀ * S_A +
        τ • (S_A * (1 - P * P.pinv) * S_A)‖ ≤
        ‖S_A * (P - P₀) * S_A‖ + ‖S_A * P₀ * S_A‖ +
          ‖τ • (S_A * (1 - P * P.pinv) * S_A)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc ‖S_A * (P - P₀) * S_A + S_A * P₀ * S_A + τ • (S_A * (1 - P * P.pinv) * S_A)‖
        ≤ ‖P - P₀‖ * ‖A‖ + 1 + 1 := by linarith
      _ = ‖A‖ * (‖P - P₀‖ + 2 / ‖A‖) := by field_simp [hA_norm_pos.ne']; ring
  have hH_min_ge : (4 / 5 : ℝ) * (τ * hA.isHermitian.minEigenvalue) ≤
      hH.isHermitian.minEigenvalue := by
    have hquad : ∀ x : EuclideanSpace ℝ ι,
        ((4 / 5 : ℝ) * (τ * hA.isHermitian.minEigenvalue)) * ‖x‖ ^ 2 ≤
          ⟪x, H.toEuclideanLin x⟫_ℝ := fun x ↦ by
      let y := S_M.toEuclideanLin x
      have hy_inner : ⟪x, H.toEuclideanLin x⟫_ℝ = ⟪y, A.toEuclideanLin y⟫_ℝ := by
        dsimp only [H, y, S_M]; rw [Matrix.pcgPrecondMatrix_def]
        simpa [Matrix.toEuclideanCLM_apply] using
          (Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin M A x).symm
      have hy_norm : ‖y‖ ^ 2 = ⟪x, M.toEuclideanLin x⟫_ℝ := by
        dsimp only [y, S_M]
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hSM_herm.eq, ← LinearMap.comp_apply,
          ← toEuclideanLin_mul, hSM_sq]
      have hAy := hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner y
      have hMx := hM.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x
      rw [RCLike.re_to_real] at hAy hMx
      rw [hy_inner]
      calc ((4 / 5 : ℝ) * (τ * hA.isHermitian.minEigenvalue)) * ‖x‖ ^ 2
          = hA.isHermitian.minEigenvalue * (((4 / 5 : ℝ) * τ) * ‖x‖ ^ 2) := by ring
        _ ≤ hA.isHermitian.minEigenvalue * (hM.isHermitian.minEigenvalue * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hM_min (sq_nonneg _)) hA.minEigenvalue_pos.le
        _ ≤ hA.isHermitian.minEigenvalue * ⟪x, M.toEuclideanLin x⟫_ℝ :=
            mul_le_mul_of_nonneg_left hMx hA.minEigenvalue_pos.le
        _ = hA.isHermitian.minEigenvalue * ‖y‖ ^ 2 := by rw [hy_norm]
        _ ≤ ⟪y, A.toEuclideanLin y⟫_ℝ := hAy
    obtain ⟨⟨j, hj⟩, _⟩ := hH.isHermitian.isLeast_range_eigenvalues_minEigenvalue
    let w : EuclideanSpace ℝ ι := hH.isHermitian.eigenvectorBasis j
    have hw1 : ‖w‖ = 1 := hH.isHermitian.eigenvectorBasis.orthonormal.1 j
    have hHw : H.toEuclideanLin w = hH.isHermitian.eigenvalues j • w := by
      apply WithLp.ofLp_injective 2; simpa [w] using hH.isHermitian.mulVec_eigenvectorBasis j
    have h := hquad w
    rw [hw1, one_pow, mul_one, hHw, inner_smul_right, real_inner_self_eq_norm_sq, hw1,
      one_pow, mul_one, hj] at h
    exact h
  have hH_inv_le : ‖H⁻¹‖ ≤ (5 / 4 : ℝ) / (τ * hA.isHermitian.minEigenvalue) := by
    rw [hH.l2_opNorm_inv_eq_inv_minEigenvalue]
    have hden_pos : 0 < (4 / 5 : ℝ) * (τ * hA.isHermitian.minEigenvalue) :=
      mul_pos (by norm_num) (mul_pos hτ_pos hA.minEigenvalue_pos)
    calc (hH.isHermitian.minEigenvalue)⁻¹
        ≤ ((4 / 5 : ℝ) * (τ * hA.isHermitian.minEigenvalue))⁻¹ := inv_anti₀ hden_pos hH_min_ge
      _ = (5 / 4 : ℝ) / (τ * hA.isHermitian.minEigenvalue) := by ring
  rw [Matrix.l2CondNumber_def]
  calc ‖H‖ * ‖H⁻¹‖
      ≤ (‖A‖ * (‖P - P₀‖ + 2 / ‖A‖)) * ((5 / 4 : ℝ) / (τ * hA.isHermitian.minEigenvalue)) :=
        mul_le_mul hH_norm_le hH_inv_le (norm_nonneg _) (by positivity)
    _ = (5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) * (‖P - P₀‖ + 2 / ‖A‖) := by
        ring

/-- **Preconditioned condition-number bound (Eq. (15), Appendix B)**: combining
`pcgMatrix_l2CondNumber_le_of_inv_approx` with `posDef_perturbation_bound` gives
`κ₂(M^{1/2} A M^{1/2}) ≤ (5/4) (‖A‖ / (τ λ_n)) *`
`(4 ‖E‖ / λ_n^2 + 5 ‖E‖ / (λ_{n-p} δ_{n-p}) + 2 / ‖A‖)`. -/
theorem pcgMatrix_l2CondNumber_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue
      (eigGap hA.isHermitian (Fintype.card ι - p - 1)))
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ ‖A‖⁻¹) :
    (A.pcgPrecondMatrix (lowRankRegPrecond (A + E) p τ)).l2CondNumber ≤
      (5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
        (4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
          5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
            eigGap hA.isHermitian (Fintype.card ι - p - 1)) + 2 / ‖A‖) := by
  have hbase := pcgMatrix_l2CondNumber_le_of_inv_approx hA hE p
    (hpert.trans (min_le_left _ _)) hτ_pos hτ_le
  have hbound := posDef_perturbation_bound hA hE hp1 hp_lt hpert
  have hpref : 0 ≤ (5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) :=
    mul_nonneg (by norm_num)
      (div_nonneg (norm_nonneg A) (mul_nonneg hτ_pos.le hA.minEigenvalue_pos.le))
  exact hbase.trans (mul_le_mul_of_nonneg_left (add_le_add_left hbound (2 / ‖A‖)) hpref)

/-- **EYM–N baseline condition-number bound (Remark, Appendix B)**: replacing
`posDef_perturbation_bound` with `eyn_posDef_perturbation_bound` under `4 * ‖E‖ ≤ λ_n` yields
`κ₂(M^{1/2} A M^{1/2}) ≤ (5/4) (‖A‖ / (τ λ_n)) (8 ‖E‖ / (3 λ_n^2) + 2 / λ_{n-p} + 2 / ‖A‖)`. -/
theorem pcgMatrix_l2CondNumber_eyn_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ hA.isHermitian.minEigenvalue)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ ‖A‖⁻¹) :
    (A.pcgPrecondMatrix (lowRankRegPrecond (A + E) p τ)).l2CondNumber ≤
      (5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
        (8 * ‖E‖ / (3 * hA.isHermitian.minEigenvalue ^ 2) +
          2 / hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ + 2 / ‖A‖) := by
  have hbase := pcgMatrix_l2CondNumber_le_of_inv_approx hA hE p hpert hτ_pos hτ_le
  have heyn := (eyn_posDef_perturbation_bound hA hE hp1 hp_lt hpert).2
  have hpref : 0 ≤ (5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) :=
    mul_nonneg (by norm_num)
      (div_nonneg (norm_nonneg A) (mul_nonneg hτ_pos.le hA.minEigenvalue_pos.le))
  exact hbase.trans (mul_le_mul_of_nonneg_left (add_le_add_left heyn (2 / ‖A‖)) hpref)

end CondNumberBounds

/-! ### 3. Split-Preconditioned CG Identity and Convergence (Corollary B.1 & Remark B.2) -/

section PCGConvergence

private lemma cfc_sqrt_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (v : EuclideanSpace ℝ ι) :
    (CFC.sqrt M).toEuclideanLin ((CFC.sqrt M)⁻¹.toEuclideanLin v) = v ∧
      (CFC.sqrt M)⁻¹.toEuclideanLin ((CFC.sqrt M).toEuclideanLin v) = v := by
  have hdet : IsUnit (CFC.sqrt M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hM.isStrictlyPositive.isUnit_cfcSqrt M)
  refine ⟨?_, ?_⟩ <;>
    · rw [← LinearMap.comp_apply, ← toEuclideanLin_mul]
      simp [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet]

/-- **Split-preconditioned CG energy-norm equivalence**: for SPD `M` and `A`, the `A`-energy error
of `A.pcgIterate M b x₀ k` equals the `A.pcgPrecondMatrix M`-energy error of the transformed
iterate `(A.pcgPrecondMatrix M).cgIterate ((CFC.sqrt M).toEuclideanLin b)`
`((CFC.sqrt M)⁻¹.toEuclideanLin x₀) k`. -/
theorem energyNorm_pcgIterate_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} (hM : M.PosDef) (_hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    A.energyNorm (A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b) =
      (A.pcgPrecondMatrix M).energyNorm
        ((A.pcgPrecondMatrix M).cgIterate ((CFC.sqrt M).toEuclideanLin b)
          ((CFC.sqrt M)⁻¹.toEuclideanLin x₀) k -
            (A.pcgPrecondMatrix M)⁻¹.toEuclideanLin ((CFC.sqrt M).toEuclideanLin b)) := by
  let S := CFC.sqrt M
  let H := A.pcgPrecondMatrix M
  have hH_inv : H⁻¹ = S⁻¹ * A⁻¹ * S⁻¹ := by
    dsimp only [H, S]
    rw [Matrix.pcgPrecondMatrix_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hsol :
      H⁻¹.toEuclideanLin (S.toEuclideanLin b) = S⁻¹.toEuclideanLin (A⁻¹.toEuclideanLin b) := by
    rw [hH_inv, toEuclideanLin_mul, toEuclideanLin_mul, LinearMap.comp_apply,
      LinearMap.comp_apply, (cfc_sqrt_inv_apply hM b).2]
  let yk := H.cgIterate (S.toEuclideanLin b) (S⁻¹.toEuclideanLin x₀) k
  let ystar := H⁻¹.toEuclideanLin (S.toEuclideanLin b)
  have hdiff : A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b = S.toEuclideanLin (yk - ystar) := by
    dsimp only [yk, ystar, S, H]
    rw [Matrix.pcgIterate_def, map_sub, hsol, (cfc_sqrt_inv_apply hM (A⁻¹.toEuclideanLin b)).1]
  rw [hdiff, Matrix.energyNorm_def, Matrix.energyNorm_def, RCLike.re_to_real, RCLike.re_to_real]
  congr 1
  have hinner :
      ⟪S.toEuclideanLin (yk - ystar), A.toEuclideanLin (S.toEuclideanLin (yk - ystar))⟫_ℝ =
        ⟪yk - ystar, H.toEuclideanLin (yk - ystar)⟫_ℝ := by
    dsimp only [H, S]; rw [Matrix.pcgPrecondMatrix_def]
    simpa [Matrix.toEuclideanCLM_apply] using
      Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin M A (yk - ystar)
  exact hinner

/-- **Chebyshev condition-number convergence rate for PCG**: for SPD `M` and `A`,
`‖A.pcgIterate M b x₀ k - A⁻¹ b‖_A` is bounded by
`2 * ((√κ(M^{1/2} A M^{1/2}) - 1) / (√κ(M^{1/2} A M^{1/2}) + 1))^k * ‖x₀ - A⁻¹ b‖_A`. -/
theorem energyNorm_pcgIterate_sub_le_l2CondNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M A : Matrix ι ι ℝ} (hM : M.PosDef) (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    A.energyNorm (A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b) ≤
      2 * ((Real.sqrt (A.pcgPrecondMatrix M).l2CondNumber - 1) /
          (Real.sqrt (A.pcgPrecondMatrix M).l2CondNumber + 1)) ^ k *
        A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) := by
  let S := CFC.sqrt M
  let H := A.pcgPrecondMatrix M
  have hH : H.PosDef := Matrix.posDef_pcgPrecondMatrix hA hM
  have h0 : A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) =
      H.energyNorm (S⁻¹.toEuclideanLin x₀ - H⁻¹.toEuclideanLin (S.toEuclideanLin b)) := by
    have heq := energyNorm_pcgIterate_sub_eq hM hA b x₀ 0
    rw [Matrix.pcgIterate_def, Matrix.cgIterate_zero, (cfc_sqrt_inv_apply hM x₀).1] at heq
    exact heq
  rw [energyNorm_pcgIterate_sub_eq hM hA b x₀ k, h0]
  exact Matrix.energyNorm_cgIterate_sub_le_l2CondNumber hH (S.toEuclideanLin b)
    (S⁻¹.toEuclideanLin x₀) k

private lemma div_sub_one_add_one_lt_exp_neg_two_div {t : ℝ} (ht : 1 ≤ t) :
    (t - 1) / (t + 1) < Real.exp (-2 / t) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let f : ℝ → ℝ := fun x ↦ Real.exp (-2 * x) * (1 + x) - (1 - x)
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    have hderiv : HasDerivAt f (1 - Real.exp (-2 * x) * (2 * x + 1)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * y)) (Real.exp (-2 * x) * (-2)) x := by
        simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ)).exp
      have h2 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have h3 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      convert (h1.mul h2).sub h3 using 1; ring
    rw [hderiv.deriv]
    have hmul_lt : Real.exp (-2 * x) * (2 * x + 1) < Real.exp (-2 * x) * Real.exp (2 * x) :=
      mul_lt_mul_of_pos_left (Real.add_one_lt_exp (by linarith [hx_pos])) (Real.exp_pos _)
    rw [← Real.exp_add, show (-2 * x + 2 * x : ℝ) = 0 by ring, Real.exp_zero] at hmul_lt
    linarith
  have hu_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  have hfu := hmono (Set.mem_Ici.mpr le_rfl) (le_of_lt hu_pos) hu_pos
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hfu
  have hdiv : (1 - t⁻¹) / (1 + t⁻¹) < Real.exp (-2 * t⁻¹) := by
    rw [div_lt_iff₀ (by linarith)]; linarith [hfu]
  calc (t - 1) / (t + 1) = (1 - t⁻¹) / (1 + t⁻¹) := by field_simp [ht_pos.ne']
    _ < Real.exp (-2 * t⁻¹) := hdiv
    _ = Real.exp (-2 / t) := by ring_nf

private lemma pcg_energyNorm_convergence_of_cond_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M A : Matrix ι ι ℝ} (hM : M.PosDef) (hA : A.PosDef)
    {K : ℝ} (hK : (A.pcgPrecondMatrix M).l2CondNumber ≤ K)
    (b x₀ : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : (Real.sqrt K / 2) * Real.log (2 / ε) ≤ (k : ℝ)) :
    A.energyNorm (A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b) ≤
        ε * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) ∧
      (x₀ ≠ A⁻¹.toEuclideanLin b →
        A.energyNorm (A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b) <
          ε * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b)) := by
  let H := A.pcgPrecondMatrix M
  have hκ_ge : 1 ≤ H.l2CondNumber :=
    Matrix.one_le_l2CondNumber (Matrix.posDef_pcgPrecondMatrix hA hM).isUnit
  have hK_ge : 1 ≤ K := hκ_ge.trans hK
  have hsqrtκ_ge : 1 ≤ Real.sqrt H.l2CondNumber := by
    rw [Real.le_sqrt zero_le_one (by linarith), one_pow]; exact hκ_ge
  have hsqrtK_ge : 1 ≤ Real.sqrt K := by
    rw [Real.le_sqrt zero_le_one (by linarith), one_pow]; exact hK_ge
  have hsqrtκ_le : Real.sqrt H.l2CondNumber ≤ Real.sqrt K := Real.sqrt_le_sqrt hK
  have hratio_nonneg : 0 ≤ (Real.sqrt H.l2CondNumber - 1) / (Real.sqrt H.l2CondNumber + 1) :=
    div_nonneg (sub_nonneg.mpr hsqrtκ_ge) (by positivity)
  have hratio_le : (Real.sqrt H.l2CondNumber - 1) / (Real.sqrt H.l2CondNumber + 1) ≤
      (Real.sqrt K - 1) / (Real.sqrt K + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hpow_le :
      ((Real.sqrt H.l2CondNumber - 1) / (Real.sqrt H.l2CondNumber + 1)) ^ k ≤
        ((Real.sqrt K - 1) / (Real.sqrt K + 1)) ^ k :=
    pow_le_pow_left₀ hratio_nonneg hratio_le k
  have hpow_lt : ((Real.sqrt K - 1) / (Real.sqrt K + 1)) ^ k <
      (Real.exp (-2 / Real.sqrt K)) ^ k :=
    pow_lt_pow_left₀ (div_sub_one_add_one_lt_exp_neg_two_div hsqrtK_ge)
      (hratio_nonneg.trans hratio_le) (Nat.pos_iff_ne_zero.mp hk1)
  have hexp_pow :
      (Real.exp (-2 / Real.sqrt K)) ^ k = Real.exp (-(2 * (k : ℝ) / Real.sqrt K)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsqrtK_pos : 0 < Real.sqrt K := lt_of_lt_of_le zero_lt_one hsqrtK_ge
  have hlog_le : Real.log (2 / ε) ≤ 2 * (k : ℝ) / Real.sqrt K := by
    calc Real.log (2 / ε) = (2 / Real.sqrt K) * ((Real.sqrt K / 2) * Real.log (2 / ε)) := by
          field_simp [hsqrtK_pos.ne']
      _ ≤ (2 / Real.sqrt K) * (k : ℝ) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 2 * (k : ℝ) / Real.sqrt K := by ring
  have hexp_le : Real.exp (-(2 * (k : ℝ) / Real.sqrt K)) ≤ ε / 2 := by
    have hinv : Real.log (ε / 2) = -Real.log (2 / ε) := by
      rw [← Real.log_inv (2 / ε), inv_div]
    calc Real.exp (-(2 * (k : ℝ) / Real.sqrt K))
        ≤ Real.exp (Real.log (ε / 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = ε / 2 := Real.exp_log (by positivity)
  have hfactor_lt :
      2 * ((Real.sqrt H.l2CondNumber - 1) / (Real.sqrt H.l2CondNumber + 1)) ^ k < ε := by
    calc 2 * ((Real.sqrt H.l2CondNumber - 1) / (Real.sqrt H.l2CondNumber + 1)) ^ k
        ≤ 2 * ((Real.sqrt K - 1) / (Real.sqrt K + 1)) ^ k :=
          mul_le_mul_of_nonneg_left hpow_le zero_le_two
      _ < 2 * (Real.exp (-2 / Real.sqrt K)) ^ k := mul_lt_mul_of_pos_left hpow_lt zero_lt_two
      _ = 2 * Real.exp (-(2 * (k : ℝ) / Real.sqrt K)) := by rw [hexp_pow]
      _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_left hexp_le zero_le_two
      _ = ε := by ring
  have hcheb := energyNorm_pcgIterate_sub_le_l2CondNumber hM hA b x₀ k
  refine ⟨hcheb.trans (mul_le_mul_of_nonneg_right hfactor_lt.le (A.energyNorm_nonneg _)),
    fun hx₀ ↦ ?_⟩
  have he0_pos : 0 < A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) :=
    lt_of_le_of_ne (A.energyNorm_nonneg _) fun h0 ↦
      hx₀ (sub_eq_zero.mp ((A.energyNorm_eq_zero_iff hA).mp h0.symm))
  exact hcheb.trans_lt (mul_lt_mul_of_pos_right hfactor_lt he0_pos)

private lemma pcg_euclidean_convergence_of_cond_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M A : Matrix ι ι ℝ} (hM : M.PosDef) (hA : A.PosDef)
    {K : ℝ} (hK : (A.pcgPrecondMatrix M).l2CondNumber ≤ K)
    (b x₀ : EuclideanSpace ℝ ι) (hx₀ : x₀ ≠ A⁻¹.toEuclideanLin b)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : (Real.sqrt K / 2) *
      Real.log (2 * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) /
        (ε * Real.sqrt hA.isHermitian.minEigenvalue)) ≤ (k : ℝ)) :
    ‖A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b‖ < ε := by
  have he0_pos : 0 < A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) :=
    lt_of_le_of_ne (A.energyNorm_nonneg _) fun h0 ↦
      hx₀ (sub_eq_zero.mp ((A.energyNorm_eq_zero_iff hA).mp h0.symm))
  have hsqrt_min_pos : 0 < Real.sqrt hA.isHermitian.minEigenvalue :=
    Real.sqrt_pos.mpr hA.minEigenvalue_pos
  let ε' : ℝ := ε * Real.sqrt hA.isHermitian.minEigenvalue /
    A.energyNorm (x₀ - A⁻¹.toEuclideanLin b)
  have hε' : 0 < ε' := by positivity
  have h2div : 2 / ε' = 2 * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) /
      (ε * Real.sqrt hA.isHermitian.minEigenvalue) := by
    dsimp only [ε']; field_simp [hε.ne', hsqrt_min_pos.ne', he0_pos.ne']
  rw [← h2div] at hk
  have hen := (pcg_energyNorm_convergence_of_cond_le hM hA hK b x₀ hε' hk1 hk).2 hx₀
  have hlt : A.energyNorm (A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b) <
      ε * Real.sqrt hA.isHermitian.minEigenvalue := by
    refine hen.trans_eq ?_; dsimp only [ε']; field_simp [he0_pos.ne']
  let ek := A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b
  have hlow : Real.sqrt hA.isHermitian.minEigenvalue * ‖ek‖ ≤ A.energyNorm ek := by
    have hquad := hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner ek
    rw [Matrix.energyNorm_def, ← Real.sqrt_sq (mul_nonneg hsqrt_min_pos.le (norm_nonneg ek)),
      mul_pow, Real.sq_sqrt hA.minEigenvalue_pos.le]
    exact Real.sqrt_le_sqrt hquad
  have hmul : ‖ek‖ * Real.sqrt hA.isHermitian.minEigenvalue <
      ε * Real.sqrt hA.isHermitian.minEigenvalue := by
    linarith [hlow, hlt]
  exact lt_of_mul_lt_mul_right hmul hsqrt_min_pos.le

/-- **Repaired Corollary B.1 ($A$-energy convergence, Appendix B)**:
for positive definite `A`, symmetric `E`, `1 ≤ p < Fintype.card ι`,
`4 * ‖E‖ ≤ min λ_n δ_{n-p}`, `0 < τ ≤ ‖A‖⁻¹`, `0 < ε`, and `1 ≤ k` with
`(√K / 2) * Real.log (2 / ε) ≤ k`, the `k`-th PCG iterate satisfies
`‖x̂^{(k)} - A⁻¹ b‖_A ≤ ε ‖x₀ - A⁻¹ b‖_A` (strictly whenever `x₀ ≠ A⁻¹ b`). -/
theorem pcg_energyNorm_convergence {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue
      (eigGap hA.isHermitian (Fintype.card ι - p - 1)))
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ ‖A‖⁻¹)
    (b x₀ : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : let K := (5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
        (4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
          5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
            eigGap hA.isHermitian (Fintype.card ι - p - 1)) + 2 / ‖A‖)
      (Real.sqrt K / 2) * Real.log (2 / ε) ≤ (k : ℝ)) :
    let M := lowRankRegPrecond (A + E) p τ
    A.energyNorm (A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b) ≤
        ε * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) ∧
      (x₀ ≠ A⁻¹.toEuclideanLin b →
        A.energyNorm (A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b) <
          ε * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b)) :=
  pcg_energyNorm_convergence_of_cond_le
    (lowRankRegPrecond_posDef hA hE p (hpert.trans (min_le_left _ _)) hτ_pos)
    hA (pcgMatrix_l2CondNumber_le hA hE hp1 hp_lt hpert hτ_pos hτ_le) b x₀ hε hk1 hk

/-- **Repaired Corollary B.1 (Euclidean convergence, Appendix B)**:
under the hypotheses of `pcg_energyNorm_convergence`, if `x₀ ≠ A⁻¹ b` and `1 ≤ k` satisfies
`(√K / 2) * Real.log (2 * ‖x₀ - A⁻¹ b‖_A / (ε * √λ_n)) ≤ k`, then
`‖x̂^{(k)} - A⁻¹ b‖ < ε`. -/
theorem pcg_euclidean_convergence {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue
      (eigGap hA.isHermitian (Fintype.card ι - p - 1)))
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ ‖A‖⁻¹)
    (b x₀ : EuclideanSpace ℝ ι) (hx₀ : x₀ ≠ A⁻¹.toEuclideanLin b)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : let K := (5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
        (4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
          5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
            eigGap hA.isHermitian (Fintype.card ι - p - 1)) + 2 / ‖A‖)
      (Real.sqrt K / 2) *
        Real.log (2 * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) /
          (ε * Real.sqrt hA.isHermitian.minEigenvalue)) ≤ (k : ℝ)) :
    ‖A.pcgIterate (lowRankRegPrecond (A + E) p τ) b x₀ k - A⁻¹.toEuclideanLin b‖ < ε :=
  pcg_euclidean_convergence_of_cond_le
    (lowRankRegPrecond_posDef hA hE p (hpert.trans (min_le_left _ _)) hτ_pos)
    hA (pcgMatrix_l2CondNumber_le hA hE hp1 hp_lt hpert hτ_pos hτ_le) b x₀ hx₀ hε hk1 hk

/-- **EYM–N baseline PCG convergence ($A$-energy norm, Remark, Appendix B)**:
for `4 * ‖E‖ ≤ λ_n` and `0 < τ ≤ ‖A‖⁻¹`, using the EYM–N condition-number bound `K_eyn`,
`(√K_eyn / 2) * Real.log (2 / ε) ≤ k` (`1 ≤ k`) yields
`‖x̂^{(k)} - A⁻¹ b‖_A ≤ ε ‖x₀ - A⁻¹ b‖_A` (strictly whenever `x₀ ≠ A⁻¹ b`). -/
theorem pcg_energyNorm_convergence_eyn {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ hA.isHermitian.minEigenvalue)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ ‖A‖⁻¹)
    (b x₀ : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : let K := (5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
        (8 * ‖E‖ / (3 * hA.isHermitian.minEigenvalue ^ 2) +
          2 / hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ + 2 / ‖A‖)
      (Real.sqrt K / 2) * Real.log (2 / ε) ≤ (k : ℝ)) :
    let M := lowRankRegPrecond (A + E) p τ
    A.energyNorm (A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b) ≤
        ε * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) ∧
      (x₀ ≠ A⁻¹.toEuclideanLin b →
        A.energyNorm (A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b) <
          ε * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b)) :=
  pcg_energyNorm_convergence_of_cond_le (lowRankRegPrecond_posDef hA hE p hpert hτ_pos)
    hA (pcgMatrix_l2CondNumber_eyn_le hA hE hp1 hp_lt hpert hτ_pos hτ_le) b x₀ hε hk1 hk

/-- **EYM–N baseline PCG convergence (Euclidean norm, Remark, Appendix B)**:
for `4 * ‖E‖ ≤ λ_n`, `0 < τ ≤ ‖A‖⁻¹`, and `x₀ ≠ A⁻¹ b`, using the EYM–N condition-number bound
`K_eyn`, `(√K_eyn / 2) * Real.log (2 * ‖x₀ - A⁻¹ b‖_A / (ε * √λ_n)) ≤ k` (`1 ≤ k`) yields
`‖x̂^{(k)} - A⁻¹ b‖ < ε`. -/
theorem pcg_euclidean_convergence_eyn {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ hA.isHermitian.minEigenvalue)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ ‖A‖⁻¹)
    (b x₀ : EuclideanSpace ℝ ι) (hx₀ : x₀ ≠ A⁻¹.toEuclideanLin b)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : let K := (5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
        (8 * ‖E‖ / (3 * hA.isHermitian.minEigenvalue ^ 2) +
          2 / hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ + 2 / ‖A‖)
      (Real.sqrt K / 2) *
        Real.log (2 * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) /
          (ε * Real.sqrt hA.isHermitian.minEigenvalue)) ≤ (k : ℝ)) :
    ‖A.pcgIterate (lowRankRegPrecond (A + E) p τ) b x₀ k - A⁻¹.toEuclideanLin b‖ < ε :=
  pcg_euclidean_convergence_of_cond_le (lowRankRegPrecond_posDef hA hE p hpert hτ_pos)
    hA (pcgMatrix_l2CondNumber_eyn_le hA hE hp1 hp_lt hpert hτ_pos hτ_le) b x₀ hx₀ hε hk1 hk

end PCGConvergence

end Papers.arxiv_2510_25571
