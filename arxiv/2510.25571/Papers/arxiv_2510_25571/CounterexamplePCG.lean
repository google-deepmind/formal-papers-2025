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

public import Papers.arxiv_2510_25571.Counterexamples

/-!
# Counterexamples to Un-Repaired Corollary B.1 (`arXiv:2510.25571v1`)

This module formalizes the two compiling counterexamples for the statement discrepancies in
Corollary B.1 and Eq. (15) (`inverse-arxiv.tex`, lines 1431–1525;
see `README.md`, `## Formalization Notes`), showing why the repaired
statements require both:
1. the regularization constraint `τ ≤ ‖A‖⁻¹` stated explicitly as a hypothesis
   (`erratum_cor_PCG_tau_counterexample`), and
2. the initial error factor `A.energyNorm (x₀ - A⁻¹ b)` inside the logarithm for the Euclidean
   convergence guarantee (`erratum_cor_PCG_initial_error_counterexample`).

## Source correspondence

- `inverse-arxiv.tex`, Corollary B.1 and
  Eq. (15), lines 1431–1525.
-/

public section

open Polynomial
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

section CounterexamplePCG

private lemma aeval_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i ↦ p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, hp, hq]
      ext i j; by_cases hij : i = j <;> simp [hij]
  | monomial n c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]

private lemma abs_entry_le_norm_euclidean {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (i : ι) : |v.ofLp i| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v.ofLp j)) (Finset.mem_univ i)

private lemma abs_entry_le_energyNorm_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 1 ≤ d i) (v : EuclideanSpace ℝ ι) (i : ι) :
    |v.ofLp i| ≤ (Matrix.diagonal d).energyNorm v := by
  rw [Matrix.energyNorm_def, RCLike.re_to_real, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hinner : ⟪v, (Matrix.diagonal d).toEuclideanLin v⟫_ℝ =
      ∑ j : ι, d j * v.ofLp j ^ 2 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    change ((Matrix.diagonal d) *ᵥ v.ofLp) j * v.ofLp j = d j * v.ofLp j ^ 2
    rw [Matrix.mulVec_diagonal]; ring
  rw [hinner]
  calc v.ofLp i ^ 2 ≤ d i * v.ofLp i ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (hd i)
    _ ≤ ∑ j : ι, d j * v.ofLp j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_trans zero_le_one (hd j)) (sq_nonneg _))
          (Finset.mem_univ i)

private lemma l2_opNorm_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (i₀ : ι) (hi₀ : ∀ i, d i ≤ d i₀) :
    ‖Matrix.diagonal d‖ = d i₀ := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (hd i₀)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hd i)]
    exact hi₀ i
  · calc d i₀ = ‖d i₀‖ := (Real.norm_of_nonneg (hd i₀)).symm
      _ ≤ ‖d‖ := norm_le_pi_norm d i₀

private def swap2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- **Counterexample 1 to un-repaired Corollary B.1 and Eq. (15)
(`inverse-arxiv.tex`, lines 1431–1525)**: without the hypothesis `τ ≤ ‖A‖⁻¹`, for every
constant `C > 0` there exist a `2 × 2` SPD matrix `A`, perturbation `E = 0`, `p = 1`, `τ > ‖A‖⁻¹`,
`b`, `x₀ = 0`, `ε = 1 / 2`, and `k = 1` such that:
1. `4 ‖E‖ ≤ min λ_2 δ_1` and the un-repaired iteration threshold for `k = 1` hold (both with `C`
   inside `√(C K)` and outside `C √K`),
2. Eq. (15) fails
   (`C * ((1 + ‖(Ã⁻¹)_1 - A⁻¹_1‖ ‖A‖) / (τ λ_2)) < κ₂(M^{1/2} A M^{1/2})`),
3. both the Euclidean error bound `‖x̂^{(1)} - A⁻¹ b‖ < 1 / 2` and the `A`-energy error bounds
   fail. -/
theorem erratum_cor_PCG_tau_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ (A E : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef), E.IsHermitian ∧
      4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue (eigGap hA.isHermitian 0) ∧
      ∃ τ : ℝ, 0 < τ ∧ ‖A‖⁻¹ < τ ∧
      let M := lowRankRegPrecond (A + E) 1 τ
      let H := A.pcgPrecondMatrix M
      let K_raw := (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
        (‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
          ‖E‖ / (eigGap hA.isHermitian 0 * hA.isHermitian.eigenvalues₀ 0) + 1 / ‖A‖)
      C * ((1 + ‖((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1‖ * ‖A‖) /
          (τ * hA.isHermitian.minEigenvalue)) < H.l2CondNumber ∧
      (Real.sqrt (C * K_raw) / 2) * Real.log (2 / (1 / 2 : ℝ)) ≤ (1 : ℝ) ∧
      C * ((Real.sqrt K_raw / 2) * Real.log (2 / (1 / 2 : ℝ))) ≤ (1 : ℝ) ∧
      ∃ (b x₀ : EuclideanSpace ℝ (Fin 2)),
        x₀ ≠ A⁻¹.toEuclideanLin b ∧
        (1 / 2 : ℝ) < ‖A.pcgIterate M b x₀ 1 - A⁻¹.toEuclideanLin b‖ ∧
        (1 / 2 : ℝ) * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) <
          A.energyNorm (A.pcgIterate M b x₀ 1 - A⁻¹.toEuclideanLin b) := by
  let τ : ℝ := max 4 (16 * C ^ 2 + 16 * C + 4)
  have hτ4 : 4 ≤ τ := le_max_left _ _
  have hτ_big : 16 * C ^ 2 + 16 * C + 4 ≤ τ := le_max_right _ _
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) hτ4
  let d : Fin 2 → ℝ := ![2, 1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  let E : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [d]
  have hE : E.IsHermitian := Matrix.isHermitian_zero
  have hd_strict : StrictAnti d := strictAnti_fin_of_succ fun i hi ↦ by
    have hi1 : i = 0 := by omega
    subst hi1; norm_num [d]
  have heig : ∀ (i : Fin (Fintype.card (Fin 2))) (j : Fin 2), (i : ℕ) = (j : ℕ) →
      hA.isHermitian.eigenvalues₀ i = d j :=
    diagonal_eigenvalues₀_apply_nat d hd_strict.antitone
  have hlam0 : hA.isHermitian.eigenvalues₀ 0 = 2 := heig 0 0 (by simp)
  have hlam1 : hA.isHermitian.eigenvalues₀ 1 = 1 := heig 1 1 (by simp)
  have hmin : hA.isHermitian.minEigenvalue = 1 := by
    rw [hA.isHermitian.minEigenvalue_eq_eigenvalues₀_last]; exact heig _ 1 (by simp)
  have hgap : eigGap hA.isHermitian 0 = 1 := by
    rw [eigGap_of_lt _ (by simp), heig _ 0 (by simp), heig _ 1 (by simp)]
    norm_num [d]
  have hnormA : ‖A‖ = 2 := by
    refine l2_opNorm_diagonal_real d (fun i ↦ by fin_cases i <;> norm_num [d]) 0 (fun i ↦ ?_)
    fin_cases i <;> norm_num [d]
  have hnormE : ‖E‖ = 0 := norm_zero
  have hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue (eigGap hA.isHermitian 0) := by
    rw [hnormE, hmin, hgap]; norm_num
  have hτ_gt : ‖A‖⁻¹ < τ := by rw [hnormA]; linarith
  have hP_eq : (A⁻¹).truncatedSVD 1 =
      Matrix.diagonal (fun i : Fin 2 ↦ if (i : ℕ) = 1 then 1 else 0) := by
    have hAinv : A⁻¹ = Matrix.diagonal (fun i : Fin 2 ↦ (d i)⁻¹) :=
      diagonal_inv_eq d fun i ↦ by fin_cases i <;> norm_num [d]
    rw [hAinv]
    have hlo : ∀ i : Fin 2, (i : ℕ) < 1 → (3 / 4 : ℝ) ≤ (d (swap2 i))⁻¹ := fun i hi ↦ by
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; norm_num [swap2, d]
    have hhi : (d (swap2 ⟨1, by decide⟩))⁻¹ < (3 / 4 : ℝ) := by norm_num [swap2, d]
    have hanti : Antitone ((fun i : Fin 2 ↦ (d i)⁻¹) ∘ swap2) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [swap2, d]; norm_num
    rw [diagonal_truncatedSVD_eq_of_finPerm (fun i : Fin 2 ↦ (d i)⁻¹)
      (fun i ↦ by fin_cases i <;> norm_num [d]) swap2 hanti (by decide : 1 < 2) hlo hhi]
    congr 1; ext i; fin_cases i <;> norm_num [d]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 ↦ if (i : ℕ) = 1 then 1 else 0)
  have hM_eq : lowRankRegPrecond (A + E) 1 τ = Matrix.diagonal ![τ, 1] := by
    rw [add_zero, lowRankRegPrecond_def, hP_eq]
    change P + τ • (1 - P * P.pinv) = Matrix.diagonal ![τ, 1]
    rw [diagonal_proj_pinv 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hS_eq : CFC.sqrt (lowRankRegPrecond (A + E) 1 τ) = Matrix.diagonal ![Real.sqrt τ, 1] := by
    rw [hM_eq, cfc_sqrt_diagonal (fun i ↦ by fin_cases i <;> simp [hτ_pos.le])]
    congr 1; ext i; fin_cases i <;> simp
  have hH_eq :
      A.pcgPrecondMatrix (lowRankRegPrecond (A + E) 1 τ) = Matrix.diagonal ![2 * τ, 1] := by
    rw [Matrix.pcgPrecondMatrix_def, hS_eq]
    change Matrix.diagonal ![Real.sqrt τ, 1] * Matrix.diagonal d *
      Matrix.diagonal ![Real.sqrt τ, 1] = Matrix.diagonal ![2 * τ, 1]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i
    · simp only [d]
      calc Real.sqrt τ * 2 * Real.sqrt τ = 2 * (Real.sqrt τ * Real.sqrt τ) := by ring
        _ = 2 * τ := by rw [Real.mul_self_sqrt hτ_pos.le]
    · simp [d]
  have hHinv_eq : (A.pcgPrecondMatrix (lowRankRegPrecond (A + E) 1 τ))⁻¹ =
      Matrix.diagonal ![(2 * τ)⁻¹, 1] := by
    rw [hH_eq]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    field_simp [hτ_pos.ne']
  have hH_cond : (A.pcgPrecondMatrix (lowRankRegPrecond (A + E) 1 τ)).l2CondNumber = 2 * τ := by
    rw [Matrix.l2CondNumber_def]
    have hHnorm : ‖A.pcgPrecondMatrix (lowRankRegPrecond (A + E) 1 τ)‖ = 2 * τ := by
      rw [hH_eq]
      refine l2_opNorm_diagonal_real _ (fun i ↦ by fin_cases i <;> simp [hτ_pos.le]) 0 fun i ↦ ?_
      fin_cases i
      · simp
      · simp; linarith
    have hHinvnorm : ‖(A.pcgPrecondMatrix (lowRankRegPrecond (A + E) 1 τ))⁻¹‖ = 1 := by
      rw [hHinv_eq]
      refine l2_opNorm_diagonal_real _ (fun i ↦ by fin_cases i <;> simp [hτ_pos.le]) 1 fun i ↦ ?_
      fin_cases i
      · dsimp; rw [inv_le_one_iff₀]; right; linarith
      · simp
    rw [hHnorm, hHinvnorm, mul_one]
  have hkappa_fail :
      C * ((1 + ‖((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1‖ * ‖A‖) /
          (τ * hA.isHermitian.minEigenvalue)) <
        (A.pcgPrecondMatrix (lowRankRegPrecond (A + E) 1 τ)).l2CondNumber := by
    rw [hH_cond, add_zero, sub_self, norm_zero, zero_mul, add_zero, hmin, mul_one]
    have hCτ : C * (1 / τ) < 1 := by
      rw [mul_one_div, div_lt_one hτ_pos]; nlinarith
    linarith
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at h ⊢; exact h
  have hk_raw_in : (Real.sqrt (C * ((‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
      (‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
        ‖E‖ / (eigGap hA.isHermitian 0 * hA.isHermitian.eigenvalues₀ 0) + 1 / ‖A‖))) / 2) *
      Real.log (2 / (1 / 2 : ℝ)) ≤ (1 : ℝ) := by
    rw [hnormA, hmin, hnormE, hgap, hlam0]
    simp only [zero_div, zero_add]
    have hfrac : (2 / (τ * 1)) * (1 / 2 : ℝ) = 1 / τ := by ring
    rw [hfrac]
    have hsqrt_le : Real.sqrt (C * (1 / τ)) ≤ 1 / 4 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [mul_one_div, div_le_iff₀ hτ_pos]
      have hCsq : 16 * C ≤ 16 * C ^ 2 + 16 * C + 4 := by nlinarith [sq_nonneg C]
      linarith
    have hlog_nn : 0 ≤ Real.log (2 / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
    nlinarith
  have hk_raw_out : C * ((Real.sqrt ((‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
      (‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
        ‖E‖ / (eigGap hA.isHermitian 0 * hA.isHermitian.eigenvalues₀ 0) + 1 / ‖A‖)) / 2) *
      Real.log (2 / (1 / 2 : ℝ))) ≤ (1 : ℝ) := by
    rw [hnormA, hmin, hnormE, hgap, hlam0]
    simp only [zero_div, zero_add]
    have hfrac : (2 / (τ * 1)) * (1 / 2 : ℝ) = 1 / τ := by ring
    rw [hfrac]
    have hsqrt_le : Real.sqrt (1 / τ) ≤ 1 / (4 * C) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, one_pow, one_div, one_div, inv_le_inv₀ hτ_pos (by positivity)]
      linarith
    have hmul : C * Real.sqrt (1 / τ) ≤ 1 / 4 := by
      calc C * Real.sqrt (1 / τ) ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left hsqrt_le hC.le
        _ = 1 / 4 := by field_simp [hC.ne']
    have hlog_nn : 0 ≤ Real.log (2 / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
    nlinarith
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let M := lowRankRegPrecond (A + E) 1 τ
  let S := CFC.sqrt M
  let H := A.pcgPrecondMatrix M
  have hM : M.PosDef := lowRankRegPrecond_posDef hA hE 1 (by rw [hnormE, hmin]; norm_num) hτ_pos
  have hH : H.PosDef := by
    dsimp only [H, M]
    rw [hH_eq]
    exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [hτ_pos]
  let b' := S.toEuclideanLin b
  let y := H.cgIterate b' 0 1
  have hy_mem : y - 0 ∈ Module.End.krylovSubspace H.toEuclideanLin (b' - H.toEuclideanLin 0) 1 :=
    Matrix.cgIterate_sub_mem_krylovSubspace hH b' 0 1
  rw [sub_zero, map_zero, sub_zero] at hy_mem
  obtain ⟨q, hq_deg, hqy⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hy_mem
  have hq_natDeg : q.natDegree = 0 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hlt :=
        (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (Polynomial.mem_degreeLT.mp hq_deg)
      omega
  have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_natDeg
  let α : ℝ := q.coeff 0
  have hy_eq : y = α • b' := by
    rw [← hqy, hq_eq, Polynomial.aeval_C, Module.algebraMap_end_apply]
  have hb'_mem : b' ∈ Module.End.krylovSubspace H.toEuclideanLin (b' - H.toEuclideanLin 0) 1 := by
    rw [map_zero, sub_zero]
    exact Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr
      ⟨Polynomial.C 1, Polynomial.mem_degreeLT.mpr (by
        exact (Polynomial.degree_C_le).trans_lt (by norm_num)), by simp⟩
  have horth := Matrix.cgIterate_orthog hH b' 0 1 hb'_mem
  change ⟪b' - H.toEuclideanLin y, b'⟫_ℝ = 0 at horth
  rw [hy_eq, map_smul, inner_sub_left, inner_smul_left, conj_trivial] at horth
  have hb'_coord : b'.ofLp = ![Real.sqrt τ, 1] := by
    ext i
    change ((S *ᵥ b.ofLp) i) = ![Real.sqrt τ, 1] i
    dsimp only [S, M]
    rw [hS_eq, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [b]
  have hbb' : ⟪b', b'⟫_ℝ = τ + 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, hb'_coord]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.mul_self_sqrt hτ_pos.le]
    ring
  have hHbb' : ⟪H.toEuclideanLin b', b'⟫_ℝ = 2 * τ ^ 2 + 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hH0 : (H.toEuclideanLin b').ofLp 0 = (2 * τ) * Real.sqrt τ := by
      change (H *ᵥ b'.ofLp) 0 = _
      dsimp only [H, M]
      rw [hH_eq, Matrix.mulVec_diagonal, hb'_coord]; simp
    have hH1 : (H.toEuclideanLin b').ofLp 1 = 1 := by
      change (H *ᵥ b'.ofLp) 1 = _
      dsimp only [H, M]
      rw [hH_eq, Matrix.mulVec_diagonal, hb'_coord]; simp
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, hH0, hH1, hb'_coord]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc Real.sqrt τ * (2 * τ * Real.sqrt τ) + 1 * 1 =
          2 * τ * (Real.sqrt τ * Real.sqrt τ) + 1 := by ring
      _ = 2 * τ * τ + 1 := by rw [Real.mul_self_sqrt hτ_pos.le]
      _ = 2 * τ ^ 2 + 1 := by ring
  rw [hbb', hHbb'] at horth
  have hα_eq : α = (τ + 1) / (2 * τ ^ 2 + 1) := by
    have hden : 2 * τ ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden]; linarith
  have hx1_eq : (A.pcgIterate M b x₀ 1).ofLp 1 = α := by
    have hS0 : S⁻¹.toEuclideanLin x₀ = 0 := by simp [x₀]
    rw [Matrix.pcgIterate_def, hS0]
    change (S.toEuclideanLin y).ofLp 1 = α
    rw [hy_eq, map_smul, PiLp.smul_apply, smul_eq_mul]
    have hSy1 : (S.toEuclideanLin b').ofLp 1 = 1 := by
      change (S *ᵥ b'.ofLp) 1 = 1
      dsimp only [S, M]
      rw [hS_eq, Matrix.mulVec_diagonal, hb'_coord]; simp
    rw [hSy1, mul_one]
  have hAinv_eq : A⁻¹ = Matrix.diagonal ![(2 : ℝ)⁻¹, 1] := by
    rw [diagonal_inv_eq d (fun i ↦ by fin_cases i <;> norm_num [d])]
    congr 1; ext i; fin_cases i <;> norm_num [d]
  have hxstar1 : (A⁻¹.toEuclideanLin b).ofLp 1 = 1 := by
    change (A⁻¹ *ᵥ b.ofLp) 1 = 1
    rw [hAinv_eq, Matrix.mulVec_diagonal]; simp [b]
  have herr1 : (3 / 4 : ℝ) < |(A.pcgIterate M b x₀ 1 - A⁻¹.toEuclideanLin b).ofLp 1| := by
    rw [PiLp.sub_apply, hx1_eq, hxstar1, hα_eq]
    have hpos_num : 0 < 2 * τ ^ 2 - τ := by nlinarith
    have hpos_den : 0 < 2 * τ ^ 2 + 1 := by positivity
    rw [abs_sub_comm, show (1 - (τ + 1) / (2 * τ ^ 2 + 1) : ℝ) = (2 * τ ^ 2 - τ) / (2 * τ ^ 2 + 1)
      by field_simp [hpos_den.ne']; ring, abs_of_pos (div_pos hpos_num hpos_den),
      lt_div_iff₀ hpos_den]
    nlinarith
  have hx0_ne : x₀ ≠ A⁻¹.toEuclideanLin b := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp only [x₀, WithLp.ofLp_zero, Pi.zero_apply, hxstar1] at h1
    norm_num at h1
  have hnorm_fail : (1 / 2 : ℝ) < ‖A.pcgIterate M b x₀ 1 - A⁻¹.toEuclideanLin b‖ :=
    lt_of_lt_of_le (by linarith)
      (herr1.le.trans (abs_entry_le_norm_euclidean _ 1))
  have he0_eq : A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) = Real.sqrt (3 / 2) := by
    rw [Matrix.energyNorm_def, RCLike.re_to_real]
    congr 1
    have hsub : x₀ - A⁻¹.toEuclideanLin b = -(A⁻¹.toEuclideanLin b) := by simp [x₀]
    rw [hsub, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    have h0 : (A⁻¹.toEuclideanLin b).ofLp 0 = 1 / 2 := by
      change (A⁻¹ *ᵥ b.ofLp) 0 = 1 / 2
      rw [hAinv_eq, Matrix.mulVec_diagonal]; norm_num [b]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hA0 : (A.toEuclideanLin (A⁻¹.toEuclideanLin b)).ofLp 0 = 1 := by
      change (A *ᵥ (A⁻¹.toEuclideanLin b).ofLp) 0 = 1
      rw [Matrix.mulVec_diagonal, h0]; norm_num [d]
    have hA1 : (A.toEuclideanLin (A⁻¹.toEuclideanLin b)).ofLp 1 = 1 := by
      change (A *ᵥ (A⁻¹.toEuclideanLin b).ofLp) 1 = 1
      rw [Matrix.mulVec_diagonal, hxstar1]; norm_num [d]
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, h0, hxstar1, hA0, hA1]
    norm_num
  have hen_fail : (1 / 2 : ℝ) * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) <
      A.energyNorm (A.pcgIterate M b x₀ 1 - A⁻¹.toEuclideanLin b) := by
    have hlow := abs_entry_le_energyNorm_diagonal (d := d)
      (fun i ↦ by fin_cases i <;> norm_num [d]) (A.pcgIterate M b x₀ 1 - A⁻¹.toEuclideanLin b) 1
    have hlt_sq : (1 / 2 : ℝ) * Real.sqrt (3 / 2) < 3 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4),
        show (1 / 2 : ℝ) * Real.sqrt (3 / 2) = Real.sqrt ((1 / 2) ^ 2 * (3 / 2)) by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [he0_eq]
    exact lt_of_lt_of_le (hlt_sq.trans herr1) hlow
  exact ⟨A, E, hA, hE, hpert, τ, hτ_pos, hτ_gt, hkappa_fail, hk_raw_in, hk_raw_out,
    b, x₀, hx0_ne, hnorm_fail, hen_fail⟩

private noncomputable def dPCGInit (n : ℕ) : Fin n → ℝ := fun i ↦
  if (i : ℕ) = 0 then 10
  else if (i : ℕ) = n - 1 then 1
  else 2 + 6 * (((n - 1 - (i : ℕ) : ℕ) : ℝ) / (n : ℝ))

private lemma dPCGInit_zero (n : ℕ) [NeZero n] : dPCGInit n 0 = 10 := by
  simp [dPCGInit]

private lemma dPCGInit_last {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (hi : (i : ℕ) = n - 1) :
    dPCGInit n i = 1 := by
  dsimp [dPCGInit]
  rw [ite_eq_right (by omega), ite_eq_left hi]

private lemma dPCGInit_mid {n : ℕ} (i : Fin n) (hi0 : (i : ℕ) ≠ 0) (hilast : (i : ℕ) ≠ n - 1) :
    dPCGInit n i = 2 + 6 * (((n - 1 - (i : ℕ) : ℕ) : ℝ) / (n : ℝ)) := by
  dsimp [dPCGInit]
  rw [ite_eq_right hi0, ite_eq_right hilast]

private lemma pcg_init_data (k : ℕ) (hk10 : 10 ≤ k) :
    ∃ (A E : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (hA : A.PosDef), E.IsHermitian ∧
      4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue (eigGap hA.isHermitian k) ∧
      (‖A‖ = 10 ∧ ‖E‖ = 0 ∧ hA.isHermitian.minEigenvalue = 1) ∧
      ∃ τ : ℝ, τ = 1 / 10 ∧ 0 < τ ∧ τ ≤ ‖A‖⁻¹ ∧
      (Real.sqrt ((5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
          (4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
            5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩ *
              eigGap hA.isHermitian k) + 2 / ‖A‖)) / 2) *
          Real.log (2 / (1 / 2 : ℝ)) ≤ (k : ℝ) ∧
        let M := lowRankRegPrecond (A + E) 1 τ
        ∃ (b x₀ : EuclideanSpace ℝ (Fin (k + 2))),
          x₀ ≠ A⁻¹.toEuclideanLin b ∧
          A.energyNorm (A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b) ≤
            (1 / 2 : ℝ) * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) ∧
          ‖A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b‖ = 1 := by
  let d := dPCGInit (k + 2)
  let A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := Matrix.diagonal d
  let E : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := 0
  have hd_strict : StrictAnti d := strictAnti_fin_of_succ fun i hi ↦ by
    have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    dsimp only [d]
    by_cases hi0 : i = 0
    · subst hi0
      have hz : (⟨0, by omega⟩ : Fin (k + 2)) = 0 := rfl
      rw [hz, dPCGInit_zero]
      have h1_0 : ((⟨1, by omega⟩ : Fin (k + 2)) : ℕ) ≠ 0 := by simp
      have h1_last : ((⟨1, by omega⟩ : Fin (k + 2)) : ℕ) ≠ k + 2 - 1 := by simp; omega
      change dPCGInit (k + 2) ⟨1, by omega⟩ < 10
      rw [dPCGInit_mid _ h1_0 h1_last]
      have hdiv : ((k + 2 - 1 - 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one hn_pos]
        exact_mod_cast (by omega : k + 2 - 1 - 1 < k + 2)
      dsimp only
      linarith
    · by_cases hi_last : i + 1 = k + 2 - 1
      · change dPCGInit (k + 2) ⟨i + 1, hi⟩ < dPCGInit (k + 2) ⟨i, by omega⟩
        rw [dPCGInit_last (by omega) ⟨i + 1, hi⟩ (by dsimp; omega)]
        rw [dPCGInit_mid ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        have hnn : (0 : ℝ) ≤ ((k + 2 - 1 - i : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by positivity
        dsimp only
        linarith
      · change dPCGInit (k + 2) ⟨i + 1, hi⟩ < dPCGInit (k + 2) ⟨i, by omega⟩
        rw [dPCGInit_mid ⟨i + 1, hi⟩ (by dsimp; omega) (by dsimp; omega),
          dPCGInit_mid ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        dsimp only
        have hlt : ((k + 2 - 1 - (i + 1) : ℕ) : ℝ) < ((k + 2 - 1 - i : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + 2 - 1 - (i + 1) < k + 2 - 1 - i)
        have hdiv : ((k + 2 - 1 - (i + 1) : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) <
            ((k + 2 - 1 - i : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) :=
          div_lt_div_of_pos_right hlt hn_pos
        linarith
  have hd_ge1 : ∀ i : Fin (k + 2), 1 ≤ d i := fun i ↦ by
    have hle := hd_strict.antitone (show i ≤ ⟨k + 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    have hval : d ⟨k + 1, by omega⟩ = 1 :=
      dPCGInit_last (by omega) ⟨k + 1, by omega⟩ rfl
    linarith
  have hd_le10 : ∀ i : Fin (k + 2), d i ≤ 10 := fun i ↦ by
    have hle := hd_strict.antitone (Fin.zero_le i)
    have h0 : d 0 = 10 := dPCGInit_zero (k + 2)
    linarith
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ lt_of_lt_of_le zero_lt_one (hd_ge1 i)
  have hE : E.IsHermitian := Matrix.isHermitian_zero
  have heig : ∀ (i : Fin (Fintype.card (Fin (k + 2)))) (j : Fin (k + 2)), (i : ℕ) = (j : ℕ) →
      hA.isHermitian.eigenvalues₀ i = d j :=
    diagonal_eigenvalues₀_apply_nat d hd_strict.antitone
  have hmin : hA.isHermitian.minEigenvalue = 1 := by
    rw [hA.isHermitian.minEigenvalue_eq_eigenvalues₀_last]
    rw [heig _ ⟨k + 1, by omega⟩ (by rw [Fin.val_mk, Fin.val_mk, Fintype.card_fin]; omega)]
    exact dPCGInit_last (by omega) ⟨k + 1, by omega⟩ rfl
  have hgap : 1 < eigGap hA.isHermitian k := by
    rw [eigGap_of_lt _ (by rw [Fintype.card_fin]; omega),
      heig ⟨k, by rw [Fintype.card_fin]; omega⟩ ⟨k, by omega⟩ rfl,
      heig ⟨k + 1, by rw [Fintype.card_fin]; omega⟩ ⟨k + 1, by omega⟩ rfl]
    dsimp only [d]
    rw [dPCGInit_mid ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      dPCGInit_last (by omega) ⟨k + 1, by omega⟩ rfl]
    dsimp only
    have hsub1 : (k + 2 - 1 - k : ℕ) = 1 := by omega
    rw [hsub1]
    have hpos : (0 : ℝ) < ((1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by positivity
    linarith
  have hnormA : ‖A‖ = 10 :=
    l2_opNorm_diagonal_real d (fun i ↦ le_trans zero_le_one (hd_ge1 i)) 0 hd_le10
  have hnormE : ‖E‖ = 0 := norm_zero
  have hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue (eigGap hA.isHermitian k) := by
    rw [hnormE, hmin, min_eq_left hgap.le]; norm_num
  let τ : ℝ := 1 / 10
  have hτ_pos : 0 < τ := by norm_num
  have hτ_le : τ ≤ ‖A‖⁻¹ := by rw [hnormA]; norm_num
  have hk1 : 1 ≤ k := by omega
  let permRev : Equiv.Perm (Fin (k + 2)) := Fin.revPerm
  have hP_eq : (A⁻¹).truncatedSVD 1 =
      Matrix.diagonal (fun i : Fin (k + 2) ↦ if (i : ℕ) = k + 1 then 1 else 0) := by
    have hAinv : A⁻¹ = Matrix.diagonal (fun i : Fin (k + 2) ↦ (d i)⁻¹) :=
      diagonal_inv_eq d fun i ↦ (lt_of_lt_of_le zero_lt_one (hd_ge1 i)).ne'
    rw [hAinv]
    have hanti : Antitone (fun i : Fin (k + 2) ↦ (d (permRev i))⁻¹) := fun i j hij ↦ by
      have hrev : permRev j ≤ permRev i := Fin.rev_le_rev.mpr hij
      exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (hd_ge1 _)) (hd_strict.antitone hrev)
    have hlast_rev : permRev 0 = ⟨k + 1, by omega⟩ := Fin.ext (by simp [permRev])
    have hlo : ∀ i : Fin (k + 2), (i : ℕ) < 1 → (9 / 10 : ℝ) ≤ (d (permRev i))⁻¹ := fun i hi ↦ by
      have hi_val : (i : ℕ) = 0 := by omega
      have hi0 : i = 0 := Fin.ext hi_val
      subst hi0; rw [hlast_rev]
      have h1 : d ⟨k + 1, by omega⟩ = 1 :=
        dPCGInit_last (by omega) ⟨k + 1, by omega⟩ rfl
      rw [h1]; norm_num
    have hhi : (d (permRev ⟨1, by omega⟩))⁻¹ < (9 / 10 : ℝ) := by
      have hidx : (permRev ⟨1, by omega⟩ : ℕ) = k := by
        simp [permRev, Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
      have hlt2 : (2 : ℝ) < d (permRev ⟨1, by omega⟩) := by
        dsimp only [d]
        rw [dPCGInit_mid _ (by omega) (by omega), hidx]
        have hsub1 : (k + 2 - 1 - k : ℕ) = 1 := by omega
        rw [hsub1]
        have hpos : (0 : ℝ) < ((1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by positivity
        linarith
      have hlt_inv : (d (permRev ⟨1, by omega⟩))⁻¹ < (2 : ℝ)⁻¹ :=
        (inv_lt_inv₀ (by linarith) (by norm_num : (0 : ℝ) < 2)).mpr hlt2
      linarith
    rw [diagonal_truncatedSVD_eq_of_finPerm (fun i : Fin (k + 2) ↦ (d i)⁻¹)
      (fun i ↦ inv_nonneg.mpr (le_trans zero_le_one (hd_ge1 i))) permRev hanti (by omega) hlo hhi]
    congr 1; ext i
    by_cases hi : (i : ℕ) = k + 1
    · have hdi : d i = 1 := dPCGInit_last (by omega) i (by omega)
      simp [hi, hdi]; norm_num
    · have hgt : (2 : ℝ) ≤ d i := by
        dsimp only [d]
        by_cases hi0 : (i : ℕ) = 0
        · have hi_eq : i = 0 := Fin.ext hi0
          rw [hi_eq, dPCGInit_zero]; norm_num
        · rw [dPCGInit_mid i hi0 (by omega)]
          have hnn : (0 : ℝ) ≤ ((k + 2 - 1 - (i : ℕ) : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
            positivity
          linarith
      have hlt : (d i)⁻¹ < 9 / 10 := calc
        (d i)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hgt
        _ < 9 / 10 := by norm_num
      simp [hi, not_le.mpr hlt]
  let P : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
    Matrix.diagonal (fun i : Fin (k + 2) ↦ if (i : ℕ) = k + 1 then 1 else 0)
  let M := lowRankRegPrecond (A + E) 1 τ
  have hM_eq :
      M = Matrix.diagonal (fun i : Fin (k + 2) ↦ if (i : ℕ) = k + 1 then 1 else 1 / 10) := by
    dsimp only [M]
    rw [add_zero, lowRankRegPrecond_def, hP_eq]
    change P + τ • (1 - P * P.pinv) = _
    have hP2 : P * P = P := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext a; split_ifs <;> simp
    rw [diagonal_proj_pinv (k + 1), hP2]
    ext i j
    by_cases hij : i = j
    · subst hij
      dsimp only [P]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      by_cases hi : (i : ℕ) = k + 1 <;> simp [τ, hi]
    · simp [P, hij]
  let s_vec : Fin (k + 2) → ℝ := fun i ↦ if (i : ℕ) = k + 1 then 1 else Real.sqrt (1 / 10)
  have hS_eq : CFC.sqrt M = Matrix.diagonal s_vec := by
    rw [hM_eq, cfc_sqrt_diagonal (fun i ↦ by split_ifs <;> norm_num)]
    congr 1; ext i; dsimp only [s_vec]; split_ifs <;> simp
  let h_vec : Fin (k + 2) → ℝ := fun i ↦ if (i : ℕ) = k + 1 then 1 else d i / 10
  let H := A.pcgPrecondMatrix M
  have hH_eq : H = Matrix.diagonal h_vec := by
    dsimp only [H]
    rw [Matrix.pcgPrecondMatrix_def, hS_eq]
    change Matrix.diagonal s_vec * Matrix.diagonal d * Matrix.diagonal s_vec = Matrix.diagonal h_vec
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    by_cases hi : (i : ℕ) = k + 1
    · have hdi : d i = 1 := dPCGInit_last (by omega) i (by omega)
      simp [s_vec, h_vec, hi, hdi]
    · simp only [s_vec, h_vec, hi, ↓reduceIte]
      calc Real.sqrt (1 / 10) * d i * Real.sqrt (1 / 10) =
            d i * (Real.sqrt (1 / 10) * Real.sqrt (1 / 10)) := by ring
        _ = d i * (1 / 10) := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = d i / 10 := by ring
  have h_pos : ∀ i : Fin (k + 2), 0 < h_vec i := fun i ↦ by
    dsimp only [h_vec]; split_ifs
    · norm_num
    · exact div_pos (lt_of_lt_of_le zero_lt_one (hd_ge1 i)) (by norm_num)
  have hH_pd : H.PosDef := by
    rw [hH_eq]; exact Matrix.posDef_diagonal_iff.mpr h_pos
  have hHinv_eq : H⁻¹ = Matrix.diagonal (fun i ↦ (h_vec i)⁻¹) := by
    rw [hH_eq]; exact diagonal_inv_eq h_vec (fun i ↦ (h_pos i).ne')
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at h ⊢; exact h
  have hlog_nn : 0 ≤ Real.log (2 / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
  have hk_rep : (Real.sqrt ((5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
      (4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
        5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩ *
          eigGap hA.isHermitian k) + 2 / ‖A‖)) / 2) *
      Real.log (2 / (1 / 2 : ℝ)) ≤ (k : ℝ) := by
    rw [hnormA, hmin, hnormE]
    simp only [mul_zero, zero_div, zero_add]
    have hfrac : (5 / 4 : ℝ) * (10 / (τ * 1)) * (2 / 10 : ℝ) = 25 := by dsimp [τ]; norm_num
    rw [hfrac, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hk_ge : 10 ≤ (k : ℝ) := by exact_mod_cast hk10
    nlinarith
  let b₀ : EuclideanSpace ℝ (Fin (k + 2)) :=
    WithLp.toLp 2 (fun i : Fin (k + 2) ↦ if (i : ℕ) = 0 then 0 else 1)
  let S := CFC.sqrt M
  let b'₀ := S.toEuclideanLin b₀
  let y₀ := H.cgIterate b'₀ 0 k
  have hy₀_mem :
      y₀ - 0 ∈ Module.End.krylovSubspace H.toEuclideanLin (b'₀ - H.toEuclideanLin 0) k :=
    Matrix.cgIterate_sub_mem_krylovSubspace hH_pd b'₀ 0 k
  have himg := Matrix.cgError_affineKrylov_eq_image_residualPolySet hH_pd.isUnit b'₀ 0 k
  have hmem_err : y₀ - H⁻¹.toEuclideanLin b'₀ ∈
      (fun p : ℝ[X] ↦ (Polynomial.aeval H.toEuclideanLin p) (0 - H⁻¹.toEuclideanLin b'₀)) ''
        Polynomial.residualPolySet ℝ k := by
    rw [← himg]; exact ⟨y₀, hy₀_mem, rfl⟩
  obtain ⟨P_res, hP_mem, hP_eq⟩ := hmem_err
  obtain ⟨hP_deg, hP_zero⟩ := Polynomial.mem_residualPolySet_iff.mp hP_mem
  have hP_ne0 : P_res ≠ 0 := fun h ↦ by simp [h] at hP_zero
  have hP_natDeg : P_res.natDegree ≤ k :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP_deg)
  have h_inj_tail : ∀ i j : Fin (k + 2), 1 ≤ (i : ℕ) → 1 ≤ (j : ℕ) → i ≠ j →
      h_vec i ≠ h_vec j := by
    intro i j hi hj hij
    dsimp [h_vec]
    by_cases hi_last : (i : ℕ) = k + 1 <;> by_cases hj_last : (j : ℕ) = k + 1
    · exact absurd (Fin.ext (by omega)) hij
    · have hdj : d j < 8 := by
        dsimp only [d]; rw [dPCGInit_mid j (by omega) (by omega)]
        have hlt : ((k + 2 - 1 - (j : ℕ) : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by exact_mod_cast (by omega : 0 < k + 2))]
          exact_mod_cast (by omega : k + 2 - 1 - (j : ℕ) < k + 2)
        linarith
      rw [ite_eq_left hi_last, ite_eq_right hj_last]; linarith
    · have hdi : d i < 8 := by
        dsimp only [d]; rw [dPCGInit_mid i (by omega) (by omega)]
        have hlt : ((k + 2 - 1 - (i : ℕ) : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by exact_mod_cast (by omega : 0 < k + 2))]
          exact_mod_cast (by omega : k + 2 - 1 - (i : ℕ) < k + 2)
        linarith
      rw [ite_eq_right hi_last, ite_eq_left hj_last]; linarith
    · rw [ite_eq_right hi_last, ite_eq_right hj_last]
      intro hdiv
      exact hij (hd_strict.injective (by linarith))
  have herr_ne0 : A.pcgIterate M b₀ 0 k - A⁻¹.toEuclideanLin b₀ ≠ 0 := by
    intro herr0
    have hM_pd : M.PosDef :=
      lowRankRegPrecond_posDef hA hE 1 (by rw [hnormE, hmin]; norm_num) hτ_pos
    have he'0 : y₀ - H⁻¹.toEuclideanLin b'₀ = 0 := by
      have hsol : H⁻¹.toEuclideanLin b'₀ = S⁻¹.toEuclideanLin (A⁻¹.toEuclideanLin b₀) := by
        have hHinv : H⁻¹ = S⁻¹ * A⁻¹ * S⁻¹ := by
          dsimp only [H, S]
          rw [Matrix.pcgPrecondMatrix_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
            Matrix.mul_assoc]
        have hS_det : IsUnit S.det :=
          (Matrix.isUnit_iff_isUnit_det _).mp (hM_pd.isStrictlyPositive.isUnit_cfcSqrt M)
        rw [hHinv, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          LinearMap.comp_apply]
        congr 1; congr 1
        dsimp only [b'₀]
        apply WithLp.ofLp_injective 2
        change S⁻¹ *ᵥ (S *ᵥ b₀.ofLp) = b₀.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mulVec]
      have hS_inj : Function.Injective S.toEuclideanLin := fun u v huv ↦
        WithLp.ofLp_injective 2 ((Matrix.mulVec_injective_iff_isUnit.mpr
          (hM_pd.isStrictlyPositive.isUnit_cfcSqrt M)) (congrArg WithLp.ofLp huv))
      refine hS_inj ?_
      rw [map_sub, map_zero, hsol]
      have hSS : S.toEuclideanLin (S⁻¹.toEuclideanLin (A⁻¹.toEuclideanLin b₀)) =
          A⁻¹.toEuclideanLin b₀ := by
        have hS_det : IsUnit S.det :=
          (Matrix.isUnit_iff_isUnit_det _).mp (hM_pd.isStrictlyPositive.isUnit_cfcSqrt M)
        apply WithLp.ofLp_injective 2
        change S *ᵥ (S⁻¹ *ᵥ (A⁻¹.toEuclideanLin b₀).ofLp) = _
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mulVec]
      rw [hSS]
      simpa [Matrix.pcgIterate_def, S, H, y₀, b'₀] using herr0
    have hroots : ∀ i : Fin (k + 2), 1 ≤ (i : ℕ) → P_res.eval (h_vec i) = 0 := fun i hi ↦ by
      have hcoord := congr_fun (congrArg WithLp.ofLp (hP_eq.trans he'0)) i
      dsimp only at hcoord
      rw [Matrix.aeval_toEuclideanLin_eq, hH_eq, aeval_diagonal, zero_sub, map_neg] at hcoord
      change -(((Matrix.diagonal fun j ↦ P_res.eval (h_vec j)) *ᵥ
        ((Matrix.diagonal h_vec)⁻¹ *ᵥ b'₀.ofLp)) i) = 0 at hcoord
      rw [Matrix.mulVec_diagonal, ← hH_eq, hHinv_eq, Matrix.mulVec_diagonal] at hcoord
      have hb'i : b'₀.ofLp i = s_vec i := by
        change (S *ᵥ b₀.ofLp) i = s_vec i
        dsimp only [S]
        rw [hS_eq, Matrix.mulVec_diagonal]
        have hi0 : (i : ℕ) ≠ 0 := by omega
        simp [b₀, hi0]
      rw [hb'i] at hcoord
      have hsi0 : s_vec i ≠ 0 := by dsimp [s_vec]; split_ifs <;> positivity
      have hhi0 : (h_vec i)⁻¹ ≠ 0 := inv_ne_zero (h_pos i).ne'
      have hmul0 : P_res.eval (h_vec i) * ((h_vec i)⁻¹ * s_vec i) = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_right (mul_ne_zero hhi0 hsi0)
    let tail : Finset (Fin (k + 2)) := Finset.univ.filter fun i : Fin (k + 2) ↦ 1 ≤ (i : ℕ)
    have htail_card : tail.card = k + 1 := by
      have hcomp : tail = Finset.univ.erase (0 : Fin (k + 2)) := by
        ext i
        have hi0 : i ≠ (0 : Fin (k + 2)) ↔ 1 ≤ (i : ℕ) := by
          rw [ne_eq, Fin.ext_iff, Fin.val_zero]; omega
        simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true, hi0]
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
    have himg_card : (tail.image h_vec).card = tail.card :=
      Finset.card_image_of_injOn fun i hi j hj hheq ↦
        by_contra fun hne ↦ h_inj_tail i j (Finset.mem_filter.mp hi).2
          (Finset.mem_filter.mp hj).2 hne hheq
    have hsub : tail.image h_vec ⊆ P_res.roots.toFinset := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0]
      exact hroots i (Finset.mem_filter.mp hi).2
    have hle_roots : k + 1 ≤ P_res.roots.card := by
      calc k + 1 = tail.card := htail_card.symm
        _ = (tail.image h_vec).card := himg_card.symm
        _ ≤ P_res.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P_res.roots.card := Multiset.toFinset_card_le _
    have hcard_le := Polynomial.card_roots' P_res
    omega
  let δ₀ : ℝ := ‖A.pcgIterate M b₀ 0 k - A⁻¹.toEuclideanLin b₀‖
  have hδ₀_pos : 0 < δ₀ := norm_pos_iff.mpr herr_ne0
  let b : EuclideanSpace ℝ (Fin (k + 2)) := δ₀⁻¹ • b₀
  have hM_pd : M.PosDef := lowRankRegPrecond_posDef hA hE 1 (by rw [hnormE, hmin]; norm_num) hτ_pos
  have herr_scale : A.pcgIterate M b 0 k - A⁻¹.toEuclideanLin b =
      δ₀⁻¹ • (A.pcgIterate M b₀ 0 k - A⁻¹.toEuclideanLin b₀) := by
    rw [pcgIterate_smul_zero hM_pd hA b₀ (inv_ne_zero hδ₀_pos.ne') k, map_smul, smul_sub]
  have hnorm_eq1 : ‖A.pcgIterate M b 0 k - A⁻¹.toEuclideanLin b‖ = 1 := by
    rw [herr_scale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ₀_pos.le)]
    exact inv_mul_cancel₀ hδ₀_pos.ne'
  have henergy : A.energyNorm (A.pcgIterate M b 0 k - A⁻¹.toEuclideanLin b) ≤
      (1 / 2 : ℝ) * A.energyNorm (0 - A⁻¹.toEuclideanLin b) :=
    (pcg_energyNorm_convergence hA hE (by norm_num) (by rw [Fintype.card_fin]; omega)
      (by simpa only [Fintype.card_fin, show k + 2 - 1 - 1 = k by omega] using hpert)
      hτ_pos hτ_le b 0 (by norm_num) hk1
      (by simpa [Fintype.card_fin] using hk_rep)).1
  have hx0_ne : (0 : EuclideanSpace ℝ (Fin (k + 2))) ≠ A⁻¹.toEuclideanLin b := fun h ↦ by
    have h1 := congr_arg A.toEuclideanLin h
    have hinv : A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b := by
      apply WithLp.ofLp_injective 2
      change A *ᵥ (A⁻¹ *ᵥ b.ofLp) = b.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        hA.isUnit), Matrix.one_mulVec]
    rw [map_zero, hinv] at h1
    have hlast := congr_fun (congr_arg WithLp.ofLp h1) ⟨k + 1, by omega⟩
    have hne0 : (⟨k + 1, by omega⟩ : Fin (k + 2)).val ≠ 0 := by dsimp; omega
    simp only [WithLp.ofLp_zero, Pi.zero_apply, b, b₀, PiLp.smul_apply, smul_eq_mul,
      hne0, ↓reduceIte, mul_one] at hlast
    exact inv_ne_zero hδ₀_pos.ne' hlast.symm
  exact ⟨A, E, hA, hE, hpert, ⟨hnormA, hnormE, hmin⟩, τ, rfl, hτ_pos, hτ_le, hk_rep,
    b, 0, hx0_ne, henergy, hnorm_eq1⟩

/-- **Counterexample 2 to un-repaired Corollary B.1 (`inverse-arxiv.tex`,
lines 1431–1471)**: without the initial error factor `‖x₀ - A⁻¹ b‖_A` in the logarithm of the
Euclidean bound, even when `0 < τ ≤ ‖A‖⁻¹` and `4 ‖E‖ ≤ min λ_n δ_{n-p}`, for every constant
`C > 0` there exist dimension `n = m + 2 ≥ 12`, SPD `A`, `E = 0`, `p = 1`, `τ = ‖A‖⁻¹`, `b`,
`x₀ = 0`, `ε = 1 / 2`, and `k` satisfying BOTH the un-repaired iteration threshold and the repaired
`A`-energy convergence bound, yet `‖x̂^{(k)} - A⁻¹ b‖ = 1 > 1 / 2`. -/
theorem erratum_cor_PCG_initial_error_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ (m : ℕ) (A E : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (hA : A.PosDef), E.IsHermitian ∧
      4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue (eigGap hA.isHermitian m) ∧
      ∃ τ : ℝ, 0 < τ ∧ τ ≤ ‖A‖⁻¹ ∧
      ∃ k : ℕ, 1 ≤ k ∧
        let M := lowRankRegPrecond (A + E) 1 τ
        let K_raw := (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
          (‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
            ‖E‖ / (eigGap hA.isHermitian m *
              hA.isHermitian.eigenvalues₀ ⟨m, by rw [Fintype.card_fin]; omega⟩) + 1 / ‖A‖)
        let K_rep := (5 / 4 : ℝ) * (‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
          (4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
            5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨m, by rw [Fintype.card_fin]; omega⟩ *
              eigGap hA.isHermitian m) + 2 / ‖A‖)
        (Real.sqrt (C * K_raw) / 2) * Real.log (2 / (1 / 2 : ℝ)) ≤ (k : ℝ) ∧
        C * ((Real.sqrt K_raw / 2) * Real.log (2 / (1 / 2 : ℝ))) ≤ (k : ℝ) ∧
        (Real.sqrt K_rep / 2) * Real.log (2 / (1 / 2 : ℝ)) ≤ (k : ℝ) ∧
        ∃ (b x₀ : EuclideanSpace ℝ (Fin (m + 2))),
          x₀ ≠ A⁻¹.toEuclideanLin b ∧
          A.energyNorm (A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b) ≤
            (1 / 2 : ℝ) * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) ∧
          (1 / 2 : ℝ) < ‖A.pcgIterate M b x₀ k - A⁻¹.toEuclideanLin b‖ := by
  let k : ℕ := Nat.ceil (C * 20) + 10
  have hk10 : 10 ≤ k := by dsimp [k]; omega
  obtain ⟨A, E, hA, hE, hpert, ⟨hnormA, hnormE, hmin⟩, τ, hτ_eq, hτ_pos, hτ_le, hk_rep,
      b, x₀, hx0_ne, henergy, hnorm_eq1⟩ := pcg_init_data k hk10
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at h ⊢; exact h
  have hlog_nn : 0 ≤ Real.log (2 / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
  have hk_ge : 20 * C + 10 ≤ (k : ℝ) := by
    have hceil : C * 20 ≤ (Nat.ceil (C * 20) : ℝ) := Nat.le_ceil _
    dsimp [k]; push_cast; linarith
  have hk_raw_in : (Real.sqrt (C * ((‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
      (‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
        ‖E‖ / (eigGap hA.isHermitian k *
          hA.isHermitian.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩) + 1 / ‖A‖))) / 2) *
      Real.log (2 / (1 / 2 : ℝ)) ≤ (k : ℝ) := by
    rw [hnormA, hmin, hnormE, hτ_eq]
    simp only [zero_div, zero_add]
    have hfrac : (10 / ((1 / 10 : ℝ) * 1)) * (1 / 10 : ℝ) = 10 := by norm_num
    rw [hfrac]
    have hsqrt_le : Real.sqrt (C * 10) ≤ 10 * C + 1 := by
      have hsq : C * 10 ≤ (10 * C + 1) ^ 2 := by nlinarith [sq_nonneg C]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hprod : (Real.sqrt (C * 10) / 2) * Real.log (2 / (1 / 2 : ℝ)) ≤
        ((10 * C + 1) / 2) * 3 := by
      gcongr
    linarith
  have hk_raw_out : C * ((Real.sqrt ((‖A‖ / (τ * hA.isHermitian.minEigenvalue)) *
      (‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
        ‖E‖ / (eigGap hA.isHermitian k *
          hA.isHermitian.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩) + 1 / ‖A‖)) / 2) *
      Real.log (2 / (1 / 2 : ℝ))) ≤ (k : ℝ) := by
    rw [hnormA, hmin, hnormE, hτ_eq]
    simp only [zero_div, zero_add]
    have hfrac : (10 / ((1 / 10 : ℝ) * 1)) * (1 / 10 : ℝ) = 10 := by norm_num
    rw [hfrac]
    have hsqrt_le : Real.sqrt 10 ≤ 4 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by norm_num⟩
    have hprod : C * ((Real.sqrt 10 / 2) * Real.log (2 / (1 / 2 : ℝ))) ≤ C * ((4 / 2) * 3) := by
      gcongr
    linarith
  exact ⟨k, A, E, hA, hE, hpert, τ, hτ_pos, hτ_le, k, by omega,
    hk_raw_in, hk_raw_out, hk_rep, b, x₀, hx0_ne, henergy, by rw [hnorm_eq1]; norm_num⟩

end CounterexamplePCG

end Papers.arxiv_2510_25571
