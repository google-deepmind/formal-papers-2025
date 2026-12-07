module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Mendoza-Smith, "Geometric Data
   Valuation via Leverage Scores", arXiv:2511.02100 (v1), https://arxiv.org/abs/2511.02100.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.RidgeLeverage

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Matrix Chernoff Concentration, Scalar Factor Bounds, and Ridge Contraction

This module formalizes the three analytical ingredients in Appendix B of Rodrigo Mendoza-Smith,
*Geometric Data Valuation via Leverage Scores* (`arXiv:2511.02100v1`):

- **Theorem 4**: Tropp's (2012) Matrix Chernoff upper- and
  lower-tail inequalities for finite sums of independent real symmetric positive-semidefinite
  random matrices, in classical power (`rpow`) form (both with arbitrary mean-eigenvalue bounds and
  with the exact expectation `M = E[∑_t Y_t]`, `mu_max = λ_max(M)`, `mu_min = λ_min(M)`, covering
  the full closed interval `eps ∈ [0, 1]` for the lower tail) and in quadratic (`eps ^ 2 / 3`,
  `eps ^ 2 / 2`) forms (`isHermitian_integral_sum_of_nonneg`, `matrixChernoff_maxEigenvalue_rpow`,
  `matrixChernoff_minEigenvalue_rpow`, `matrixChernoff_maxEigenvalue_rpow_exact`,
  `matrixChernoff_minEigenvalue_rpow_exact`, `matrixChernoff_maxEigenvalue_exp_div_three`,
  `matrixChernoff_minEigenvalue_exp_div_two`).
- **Lemma 5**: sharp exponential upper bounds
  `exp(eps) / (1 + eps)^(1 + eps) ≤ exp(-eps^2 / 3)` and
  `exp(-eps) / (1 - eps)^(1 - eps) ≤ exp(-eps^2 / 2)` for `eps ∈ (0, 1 / 2)`
  (`scalarFactor_upper_le_exp`, `scalarFactor_lower_le_exp`).
- **Lemma 6**: exact characterization of the unique ridge
  regression minimizer `ridgeSolution X y lam = (Xᵀ X + lam • I)⁻¹ Xᵀ y`, its realizable-target
  identities `A⁻¹ (Xᵀ X) thetaLin = (I - lam • A⁻¹) thetaLin`, and contraction
  `‖thetaStar‖_A ≤ ‖thetaLin‖_A` in the `A`-ellipsoid norm (`ridgeSolution`,
  `isMinOn_ridgeSolution`, `ridgeSolution_eq_of_isMinOn`,
  `ridgeSolution_realizable_eq_inv_gram`, `ridgeSolution_realizable_eq`,
  `ellipsoidNorm_ridgeSolution_le`).

## Main declarations
- `Papers.arxiv_2511_02100.isHermitian_integral_sum_of_nonneg`,
  `matrixChernoff_maxEigenvalue_rpow`, `matrixChernoff_minEigenvalue_rpow`,
  `matrixChernoff_maxEigenvalue_rpow_exact`, `matrixChernoff_minEigenvalue_rpow_exact`,
  `matrixChernoff_maxEigenvalue_exp_div_three`, `matrixChernoff_minEigenvalue_exp_div_two`
- `Papers.arxiv_2511_02100.scalarFactor_upper_le_exp`, `scalarFactor_lower_le_exp`
- `Papers.arxiv_2511_02100.ridgeSolution`, `ridgeSolution_def`, `isMinOn_ridgeSolution`,
  `ridgeSolution_eq_of_isMinOn`, `ridgeSolution_realizable_eq_inv_gram`,
  `ridgeSolution_realizable_eq`, `ellipsoidNorm_ridgeSolution_le`

## Source correspondence
`main.tex` (`arXiv:2511.02100v1`, Appendix B):
- Theorem 4 (`main.tex:433-465`):
  `isHermitian_integral_sum_of_nonneg`, `matrixChernoff_maxEigenvalue_rpow`,
  `matrixChernoff_minEigenvalue_rpow`, `matrixChernoff_maxEigenvalue_rpow_exact`,
  `matrixChernoff_minEigenvalue_rpow_exact`, `matrixChernoff_maxEigenvalue_exp_div_three`,
  `matrixChernoff_minEigenvalue_exp_div_two`
- Lemma 5 (`main.tex:469-476`):
  `scalarFactor_upper_le_exp`, `scalarFactor_lower_le_exp`
- Lemma 6 (`main.tex:487-500`):
  `ridgeSolution`, `isMinOn_ridgeSolution`, `ridgeSolution_eq_of_isMinOn`,
  `ridgeSolution_realizable_eq_inv_gram`, `ridgeSolution_realizable_eq`,
  `ellipsoidNorm_ridgeSolution_le`

## Formalization notes
None in this module; see `Papers/arxiv_2511_02100/README.md` (`## Formalization Notes`) for global
source notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02100

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Theorem 4: Real Symmetric Matrix Chernoff Inequalities -/

section MatrixChernoff

variable {d Ω : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma le_maxEigenvalue_smul_one_local {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    A ≤ hA.maxEigenvalue • (1 : Matrix d d ℝ) := by
  rw [Matrix.le_iff]
  have hspec := hA.spectral_theorem
  set U : Matrix d d ℝ := (hA.eigenvectorUnitary : Matrix d d ℝ)
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiag : (Matrix.diagonal (fun i : d ↦ hA.maxEigenvalue - hA.eigenvalues i)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hA.eigenvalues_le_maxEigenvalue i)
  have heq : hA.maxEigenvalue • (1 : Matrix d d ℝ) - A =
      U * Matrix.diagonal (fun i : d ↦ hA.maxEigenvalue - hA.eigenvalues i) * star U := by
    conv_lhs => arg 2; rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id]
    have h1 : hA.maxEigenvalue • (1 : Matrix d d ℝ) =
        U * Matrix.diagonal (fun _ : d ↦ hA.maxEigenvalue) * star U := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Function.comp_apply, id_eq]
    split_ifs <;> ring
  rw [heq]
  simpa [Matrix.star_eq_conjTranspose] using hdiag.mul_mul_conjTranspose_same U

private lemma minEigenvalue_smul_one_le_local {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    hA.minEigenvalue • (1 : Matrix d d ℝ) ≤ A := by
  rw [Matrix.le_iff]
  have hspec := hA.spectral_theorem
  set U : Matrix d d ℝ := (hA.eigenvectorUnitary : Matrix d d ℝ)
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiag : (Matrix.diagonal (fun i : d ↦ hA.eigenvalues i - hA.minEigenvalue)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hA.minEigenvalue_le_eigenvalues i)
  have heq : A - hA.minEigenvalue • (1 : Matrix d d ℝ) =
      U * Matrix.diagonal (fun i : d ↦ hA.eigenvalues i - hA.minEigenvalue) * star U := by
    conv_lhs => arg 1; rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id]
    have h1 : hA.minEigenvalue • (1 : Matrix d d ℝ) =
        U * Matrix.diagonal (fun _ : d ↦ hA.minEigenvalue) * star U := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Function.comp_apply, id_eq]
    split_ifs <;> ring
  rw [heq]
  simpa [Matrix.star_eq_conjTranspose] using hdiag.mul_mul_conjTranspose_same U

omit [Nonempty d] in
private lemma eigenvalues_le_of_le_smul_one_local {A : Matrix d d ℝ} (hA : A.IsHermitian) {t : ℝ}
    (hle : A ≤ t • (1 : Matrix d d ℝ)) (i : d) : hA.eigenvalues i ≤ t := by
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (hA.eigenvectorBasis i)
  rw [EuclideanSpace.inner_eq_star_dotProduct, hA.eigenvectorBasis.norm_eq_one i,
    dotProduct_comm] at hi
  have h1 : (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
    simpa using hi
  simpa only [sub_mulVec, smul_mulVec, one_mulVec, hA.mulVec_eigenvectorBasis i, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, RCLike.re_to_real, h1, mul_one, sub_nonneg] using
    (Matrix.le_iff.mp hle).re_dotProduct_nonneg (hA.eigenvectorBasis i).ofLp

omit [Nonempty d] in
private lemma integrable_of_posSemidef_le_local {Z : Ω → Matrix d d ℝ}
    (hZ_meas : AEMeasurable Z μ) {R : ℝ} (hR : 0 < R) (hZ_nonneg : ∀ ω, 0 ≤ Z ω)
    (hZ_le : ∀ᵐ ω ∂μ, Z ω ≤ R • (1 : Matrix d d ℝ)) : Integrable Z μ := by
  refine Integrable.of_bound hZ_meas.aestronglyMeasurable R (hZ_le.mono fun ω hle ↦ ?_)
  have hpsd : (Z ω).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hZ_nonneg ω)
  rw [hpsd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun i ↦
    (Real.norm_of_nonneg (hpsd.eigenvalues_nonneg i)).trans_le
      (eigenvalues_le_of_le_smul_one_local hpsd.isHermitian hle i)

omit [Nonempty d] [IsProbabilityMeasure μ] in
private lemma integrable_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → Ω → Matrix d d ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Nonempty d] [IsProbabilityMeasure μ] in
private lemma integral_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → Ω → Matrix d d ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s')
    have hs'_int : ∀ i ∈ s', Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s', f i ω) μ :=
      integrable_finset_sum_local s' hs'_int
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs'_int]

omit [Nonempty d] in
/-- Finite sums of bounded measurable Loewner-nonnegative random matrices are integrable. -/
theorem integrable_sum_of_nonneg_le {m : ℕ} {Y : Fin m → Ω → Matrix d d ℝ}
    (hY_meas : ∀ t, AEMeasurable (Y t) μ) {R : ℝ} (hR : 0 < R)
    (hY_nonneg : ∀ t : Fin m, ∀ ω, 0 ≤ Y t ω)
    (hY_le : ∀ t : Fin m, ∀ᵐ ω ∂μ, Y t ω ≤ R • (1 : Matrix d d ℝ)) :
    Integrable (fun ω ↦ ∑ t : Fin m, Y t ω) μ :=
  integrable_finset_sum_local Finset.univ fun t _ ↦
    integrable_of_posSemidef_le_local (hY_meas t) hR (hY_nonneg t) (hY_le t)

omit [Nonempty d] [IsProbabilityMeasure μ] in
/-- The expectation `∫ ω, ∑ t : Fin m, Y t ω ∂μ` of an integrable finite sum of
Loewner-nonnegative random matrices is symmetric (`IsHermitian`). -/
theorem isHermitian_integral_sum_of_nonneg {m : ℕ} {Y : Fin m → Ω → Matrix d d ℝ}
    (hY_nonneg : ∀ t : Fin m, ∀ ω, 0 ≤ Y t ω)
    (hint : Integrable (fun ω ↦ ∑ t : Fin m, Y t ω) μ) :
    (∫ ω, ∑ t : Fin m, Y t ω ∂μ).IsHermitian := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ :=
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun c M ↦ by simp
      cont := continuous_matrix fun i j ↦ continuous_id.matrix_elem j i }
  change T (∫ ω, ∑ t : Fin m, Y t ω ∂μ) = ∫ ω, ∑ t : Fin m, Y t ω ∂μ
  exact (T.integral_comp_comm hint).symm.trans
    (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      (Matrix.isHermitian_sum_of_nonneg (s := Finset.univ)
        (fun t _ ω' ↦ hY_nonneg t ω') ω).eq))

/-- **Theorem 4 (`main.tex:433-465`, Upper Tail, Power Form)**: for independent real
symmetric PSD random matrices `Y_1, ..., Y_m` satisfying `0 ≤ Y_t ≤ R • 1` almost surely and
`∑ t, ∫ ω, Y_t ω ∂μ ≤ mu_max • 1`, for every `eps ≥ 0`,
`ℙ[λ_max(∑_t Y_t) ≥ (1 + eps) mu_max] ≤ d * (exp(eps) / (1 + eps)^(1 + eps))^(mu_max / R)`. -/
theorem matrixChernoff_maxEigenvalue_rpow {m : ℕ} {Y : Fin m → Ω → Matrix d d ℝ}
    (hY_ind : iIndepFun Y μ) (hY_meas : ∀ t, AEMeasurable (Y t) μ) {R mu_max eps : ℝ}
    (hR : 0 < R) (hY_nonneg : ∀ t : Fin m, ∀ ω, 0 ≤ Y t ω)
    (hY_le : ∀ t : Fin m, ∀ᵐ ω ∂μ, Y t ω ≤ R • (1 : Matrix d d ℝ))
    (hmean : ∑ t : Fin m, ∫ ω, Y t ω ∂μ ≤ mu_max • (1 : Matrix d d ℝ)) (heps : 0 ≤ eps) :
    μ.real {ω | (1 + eps) * mu_max ≤
        (Matrix.isHermitian_sum_of_nonneg (s := Finset.univ)
          (fun t _ ω' ↦ hY_nonneg t ω') ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) * (Real.exp eps / (1 + eps) ^ (1 + eps)) ^ (mu_max / R) :=
  Matrix.probReal_maxEigenvalue_sum_ge_le_rpow hY_ind hY_meas hR
    (fun t _ ω ↦ hY_nonneg t ω) (fun t _ ↦ hY_le t) hmean heps

/-- **Theorem 4 (`main.tex:433-465`, Lower Tail, Power Form)**: for independent real
symmetric PSD random matrices `Y_1, ..., Y_m` satisfying `0 ≤ Y_t ≤ R • 1` almost surely and
`mu_min • 1 ≤ ∑ t, ∫ ω, Y_t ω ∂μ`, for every `eps ∈ [0, 1]`,
`ℙ[λ_min(∑_t Y_t) ≤ (1 - eps) mu_min] ≤ d * (exp(-eps) / (1 - eps)^(1 - eps))^(mu_min / R)`. -/
theorem matrixChernoff_minEigenvalue_rpow {m : ℕ} {Y : Fin m → Ω → Matrix d d ℝ}
    (hY_ind : iIndepFun Y μ) (hY_meas : ∀ t, AEMeasurable (Y t) μ) {R mu_min eps : ℝ}
    (hR : 0 < R) (hY_nonneg : ∀ t : Fin m, ∀ ω, 0 ≤ Y t ω)
    (hY_le : ∀ t : Fin m, ∀ᵐ ω ∂μ, Y t ω ≤ R • (1 : Matrix d d ℝ))
    (hmean : mu_min • (1 : Matrix d d ℝ) ≤ ∑ t : Fin m, ∫ ω, Y t ω ∂μ)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) :
    μ.real {ω | (Matrix.isHermitian_sum_of_nonneg (s := Finset.univ)
        (fun t _ ω' ↦ hY_nonneg t ω') ω).minEigenvalue ≤ (1 - eps) * mu_min} ≤
      (Fintype.card d : ℝ) * (Real.exp (-eps) / (1 - eps) ^ (1 - eps)) ^ (mu_min / R) := by
  rcases heps1.lt_or_eq with hlt | rfl
  · exact Matrix.probReal_minEigenvalue_sum_le_rpow hY_ind hY_meas hR
      (fun t _ ω ↦ hY_nonneg t ω) (fun t _ ↦ hY_le t) hmean heps0 hlt
  · simp only [sub_self, zero_mul, Real.rpow_zero, div_one]
    rcases le_or_gt mu_min 0 with hmu | hmu
    · have hprob : μ.real {ω | (Matrix.isHermitian_sum_of_nonneg (s := Finset.univ)
          (fun t _ ω' ↦ hY_nonneg t ω') ω).minEigenvalue ≤ 0} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hcard : (1 : ℝ) ≤ (Fintype.card d : ℝ) :=
        Nat.one_le_cast.mpr Fintype.card_pos
      have hexp : 1 ≤ Real.exp (-1) ^ (mu_min / R) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
        exact Real.one_le_exp (by
          rw [neg_one_mul]
          exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hmu hR.le))
      calc μ.real {ω | (Matrix.isHermitian_sum_of_nonneg (s := Finset.univ)
              (fun t _ ω' ↦ hY_nonneg t ω') ω).minEigenvalue ≤ 0}
          ≤ 1 := hprob
        _ = 1 * 1 := (mul_one 1).symm
        _ ≤ (Fintype.card d : ℝ) * Real.exp (-1) ^ (mu_min / R) :=
            mul_le_mul hcard hexp zero_le_one (Nat.cast_nonneg _)
    · set g : ℝ → ℝ := fun δ ↦
        (Fintype.card d : ℝ) *
          (Real.exp (-δ) / Real.exp ((1 - δ) * Real.log (1 - δ))) ^ (mu_min / R)
      have hg_cont : ContinuousAt g 1 := by
        have h1 : ContinuousAt (fun δ : ℝ ↦ Real.exp (-δ)) 1 :=
          (Real.continuous_exp.comp continuous_neg).continuousAt
        have h2 : ContinuousAt (fun δ : ℝ ↦ Real.exp ((1 - δ) * Real.log (1 - δ))) 1 :=
          (Real.continuous_exp.comp
            (Real.Continuous.mul_log (continuous_const.sub continuous_id))).continuousAt
        have h2_ne : Real.exp ((1 - (1 : ℝ)) * Real.log (1 - (1 : ℝ))) ≠ 0 :=
          (Real.exp_pos _).ne'
        have hdiv : ContinuousAt
            (fun δ : ℝ ↦ Real.exp (-δ) / Real.exp ((1 - δ) * Real.log (1 - δ))) 1 :=
          h1.div h2 h2_ne
        have hdiv_ne : Real.exp (-(1 : ℝ)) /
            Real.exp ((1 - (1 : ℝ)) * Real.log (1 - (1 : ℝ))) ≠ 0 :=
          div_ne_zero (Real.exp_pos _).ne' h2_ne
        exact continuousAt_const.mul (hdiv.rpow_const (Or.inl hdiv_ne))
      have hg_val : g 1 = (Fintype.card d : ℝ) * Real.exp (-1) ^ (mu_min / R) := by
        simp [g]
      have htend : Filter.Tendsto g (𝓝[<] (1 : ℝ))
          (𝓝 ((Fintype.card d : ℝ) * Real.exp (-1) ^ (mu_min / R))) :=
        hg_val ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with δ hδ
      have h1d : 0 < 1 - δ := sub_pos.mpr hδ.2
      have hsub : {ω | (Matrix.isHermitian_sum_of_nonneg (s := Finset.univ)
            (fun t _ ω' ↦ hY_nonneg t ω') ω).minEigenvalue ≤ 0} ⊆
          {ω | (Matrix.isHermitian_sum_of_nonneg (s := Finset.univ)
            (fun t _ ω' ↦ hY_nonneg t ω') ω).minEigenvalue ≤ (1 - δ) * mu_min} :=
        fun ω hω ↦ le_trans hω (mul_nonneg h1d.le hmu.le)
      have hbd := (measureReal_mono hsub).trans
        (Matrix.probReal_minEigenvalue_sum_le_rpow hY_ind hY_meas hR
          (fun t _ ω ↦ hY_nonneg t ω) (fun t _ ↦ hY_le t) hmean hδ.1.le hδ.2)
      have hrpow_eq : (1 - δ) ^ (1 - δ) = Real.exp ((1 - δ) * Real.log (1 - δ)) := by
        rw [Real.rpow_def_of_pos h1d, mul_comm]
      simpa only [g, hrpow_eq] using hbd

/-- **Theorem 4 (`main.tex:433-465`, Upper Tail, Exact Expectation)**: for independent
real symmetric PSD random matrices `Y_1, ..., Y_m` satisfying `0 ≤ Y_t ≤ R • 1` almost surely,
setting `M = E[∑_t Y_t]` and `mu_max = λ_max(M)`, for every `eps ≥ 0`,
`ℙ[λ_max(∑_t Y_t) ≥ (1 + eps) mu_max] ≤ d * (exp(eps) / (1 + eps)^(1 + eps))^(mu_max / R)`. -/
theorem matrixChernoff_maxEigenvalue_rpow_exact {m : ℕ} {Y : Fin m → Ω → Matrix d d ℝ}
    (hY_ind : iIndepFun Y μ) (hY_meas : ∀ t, AEMeasurable (Y t) μ) {R eps : ℝ}
    (hR : 0 < R) (hY_nonneg : ∀ t : Fin m, ∀ ω, 0 ≤ Y t ω)
    (hY_le : ∀ t : Fin m, ∀ᵐ ω ∂μ, Y t ω ≤ R • (1 : Matrix d d ℝ)) (heps : 0 ≤ eps) :
    let mu_max := (isHermitian_integral_sum_of_nonneg (μ := μ) hY_nonneg
      (integrable_sum_of_nonneg_le hY_meas hR hY_nonneg hY_le)).maxEigenvalue
    μ.real {ω | (1 + eps) * mu_max ≤
        (Matrix.isHermitian_sum_of_nonneg (s := Finset.univ)
          (fun t _ ω' ↦ hY_nonneg t ω') ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) * (Real.exp eps / (1 + eps) ^ (1 + eps)) ^ (mu_max / R) := by
  dsimp only
  have hint := integrable_sum_of_nonneg_le hY_meas hR hY_nonneg hY_le
  have hsum_eq : ∫ ω, ∑ t : Fin m, Y t ω ∂μ = ∑ t : Fin m, ∫ ω, Y t ω ∂μ :=
    integral_finset_sum_local Finset.univ fun t _ ↦
      integrable_of_posSemidef_le_local (hY_meas t) hR (hY_nonneg t) (hY_le t)
  have hmean : ∑ t : Fin m, ∫ ω, Y t ω ∂μ ≤
      (isHermitian_integral_sum_of_nonneg (μ := μ) hY_nonneg hint).maxEigenvalue •
        (1 : Matrix d d ℝ) :=
    hsum_eq ▸
      le_maxEigenvalue_smul_one_local (isHermitian_integral_sum_of_nonneg (μ := μ) hY_nonneg hint)
  exact matrixChernoff_maxEigenvalue_rpow hY_ind hY_meas hR hY_nonneg hY_le hmean heps

/-- **Theorem 4 (`main.tex:433-465`, Lower Tail, Exact Expectation)**: for independent
real symmetric PSD random matrices `Y_1, ..., Y_m` satisfying `0 ≤ Y_t ≤ R • 1` almost surely,
setting `M = E[∑_t Y_t]` and `mu_min = λ_min(M)`, for every `eps ∈ [0, 1]`,
`ℙ[λ_min(∑_t Y_t) ≤ (1 - eps) mu_min] ≤ d * (exp(-eps) / (1 - eps)^(1 - eps))^(mu_min / R)`. -/
theorem matrixChernoff_minEigenvalue_rpow_exact {m : ℕ} {Y : Fin m → Ω → Matrix d d ℝ}
    (hY_ind : iIndepFun Y μ) (hY_meas : ∀ t, AEMeasurable (Y t) μ) {R eps : ℝ}
    (hR : 0 < R) (hY_nonneg : ∀ t : Fin m, ∀ ω, 0 ≤ Y t ω)
    (hY_le : ∀ t : Fin m, ∀ᵐ ω ∂μ, Y t ω ≤ R • (1 : Matrix d d ℝ))
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) :
    let mu_min := (isHermitian_integral_sum_of_nonneg (μ := μ) hY_nonneg
      (integrable_sum_of_nonneg_le hY_meas hR hY_nonneg hY_le)).minEigenvalue
    μ.real {ω | (Matrix.isHermitian_sum_of_nonneg (s := Finset.univ)
        (fun t _ ω' ↦ hY_nonneg t ω') ω).minEigenvalue ≤ (1 - eps) * mu_min} ≤
      (Fintype.card d : ℝ) * (Real.exp (-eps) / (1 - eps) ^ (1 - eps)) ^ (mu_min / R) := by
  dsimp only
  have hint := integrable_sum_of_nonneg_le hY_meas hR hY_nonneg hY_le
  have hsum_eq : ∫ ω, ∑ t : Fin m, Y t ω ∂μ = ∑ t : Fin m, ∫ ω, Y t ω ∂μ :=
    integral_finset_sum_local Finset.univ fun t _ ↦
      integrable_of_posSemidef_le_local (hY_meas t) hR (hY_nonneg t) (hY_le t)
  have hmean : (isHermitian_integral_sum_of_nonneg (μ := μ) hY_nonneg hint).minEigenvalue •
      (1 : Matrix d d ℝ) ≤ ∑ t : Fin m, ∫ ω, Y t ω ∂μ :=
    hsum_eq ▸
      minEigenvalue_smul_one_le_local (isHermitian_integral_sum_of_nonneg (μ := μ) hY_nonneg hint)
  exact matrixChernoff_minEigenvalue_rpow hY_ind hY_meas hR hY_nonneg hY_le hmean heps0 heps1

/-- **Matrix Chernoff Upper Tail (`eps ∈ (0, 1/2)` Quadratic Form)**:
`ℙ[λ_max(∑_t Y_t) ≥ (1 + eps) mu_max] ≤ d * exp(-eps^2 * mu_max / (3 * R))`. -/
theorem matrixChernoff_maxEigenvalue_exp_div_three {m : ℕ} {Y : Fin m → Ω → Matrix d d ℝ}
    (hY_ind : iIndepFun Y μ) (hY_meas : ∀ t, AEMeasurable (Y t) μ) {R mu_max eps : ℝ}
    (hR : 0 < R) (hY_nonneg : ∀ t : Fin m, ∀ ω, 0 ≤ Y t ω)
    (hY_le : ∀ t : Fin m, ∀ᵐ ω ∂μ, Y t ω ≤ R • (1 : Matrix d d ℝ))
    (hmean : ∑ t : Fin m, ∫ ω, Y t ω ∂μ ≤ mu_max • (1 : Matrix d d ℝ))
    (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    μ.real {ω | (1 + eps) * mu_max ≤
        (Matrix.isHermitian_sum_of_nonneg (s := Finset.univ)
          (fun t _ ω' ↦ hY_nonneg t ω') ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) * Real.exp (-eps ^ 2 * mu_max / (3 * R)) :=
  Matrix.probReal_maxEigenvalue_sum_ge_le_exp_div_three hY_ind hY_meas hR
    (fun t _ ω ↦ hY_nonneg t ω) (fun t _ ↦ hY_le t) hmean heps0.le (by linarith)

/-- **Matrix Chernoff Lower Tail (`eps ∈ (0, 1/2)` Quadratic Form)**:
`ℙ[λ_min(∑_t Y_t) ≤ (1 - eps) mu_min] ≤ d * exp(-eps^2 * mu_min / (2 * R))`. -/
theorem matrixChernoff_minEigenvalue_exp_div_two {m : ℕ} {Y : Fin m → Ω → Matrix d d ℝ}
    (hY_ind : iIndepFun Y μ) (hY_meas : ∀ t, AEMeasurable (Y t) μ) {R mu_min eps : ℝ}
    (hR : 0 < R) (hmu_nn : 0 ≤ mu_min) (hY_nonneg : ∀ t : Fin m, ∀ ω, 0 ≤ Y t ω)
    (hY_le : ∀ t : Fin m, ∀ᵐ ω ∂μ, Y t ω ≤ R • (1 : Matrix d d ℝ))
    (hmean : mu_min • (1 : Matrix d d ℝ) ≤ ∑ t : Fin m, ∫ ω, Y t ω ∂μ)
    (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    μ.real {ω | (Matrix.isHermitian_sum_of_nonneg (s := Finset.univ)
        (fun t _ ω' ↦ hY_nonneg t ω') ω).minEigenvalue ≤ (1 - eps) * mu_min} ≤
      (Fintype.card d : ℝ) * Real.exp (-eps ^ 2 * mu_min / (2 * R)) :=
  Matrix.probReal_minEigenvalue_sum_le_exp_div_two hY_ind hY_meas hR hmu_nn
    (fun t _ ω ↦ hY_nonneg t ω) (fun t _ ↦ hY_le t) hmean heps0.le (by linarith)

end MatrixChernoff

/-! ### 2. Lemma 5: Scalar Factor Bounds -/

section ScalarFactors

/-- **Lemma 5 (`main.tex:469-476`, Upper Factor)**: for `eps ∈ (0, 1 / 2)`,
`exp(eps) / (1 + eps)^(1 + eps) ≤ exp(-eps^2 / 3)`. -/
theorem scalarFactor_upper_le_exp {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    Real.exp eps / (1 + eps) ^ (1 + eps) ≤ Real.exp (-eps ^ 2 / 3) := by
  have hrpow := Real.exp_neg_mul_bennettRate_eq_rpow 1 heps0.le
  rw [Real.rpow_one, neg_one_mul] at hrpow
  rw [← hrpow]
  refine Real.exp_le_exp.mpr ?_
  have hbern := bernstein_rate_le_bennettRate heps0.le
  have hdiv : eps ^ 2 / 3 ≤ eps ^ 2 / (2 * (1 + eps / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg eps) (by positivity) (by linarith)
  linarith [show -eps ^ 2 / 3 = -(eps ^ 2 / 3) by ring]

/-- **Lemma 5 (`main.tex:469-476`, Lower Factor)**: for `eps ∈ (0, 1 / 2)`,
`exp(-eps) / (1 - eps)^(1 - eps) ≤ exp(-eps^2 / 2)`. -/
theorem scalarFactor_lower_le_exp {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    Real.exp (-eps) / (1 - eps) ^ (1 - eps) ≤ Real.exp (-eps ^ 2 / 2) := by
  have hrpow := Real.exp_neg_mul_bennettRate_neg_eq_rpow 1 (by linarith : eps < 1)
  rw [Real.rpow_one, neg_one_mul] at hrpow
  rw [← hrpow]
  refine Real.exp_le_exp.mpr ?_
  have hsq := sq_div_two_le_bennettRate_neg heps0.le (by linarith : eps < 1)
  linarith [show -eps ^ 2 / 2 = -(eps ^ 2 / 2) by ring]

end ScalarFactors

/-! ### 3. Lemma 6: Ridge Regression Minimizer and Ellipsoid-Norm Contraction -/

section RidgeContraction

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]

/-- The closed-form full-data ridge regression solution
`thetaStar = (Xᵀ X + lam • I_d)⁻¹ (Xᵀ y)` (Theorem 3, `main.tex:322`). -/
def ridgeSolution (X : Matrix n d ℝ) (y : n → ℝ) (lam : ℝ) : d → ℝ :=
  (Matrix.ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- Definitional unfolding of `ridgeSolution`. -/
theorem ridgeSolution_def (X : Matrix n d ℝ) (y : n → ℝ) (lam : ℝ) :
    ridgeSolution X y lam = (Matrix.ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ y) := by
  rfl

/-- **Variational optimality of `ridgeSolution`**: for `lam > 0`, `ridgeSolution X y lam`
globally minimizes `Matrix.ridgeObj X y lam` over `d → ℝ`. -/
theorem isMinOn_ridgeSolution (X : Matrix n d ℝ) (y : n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (Matrix.ridgeObj X y lam) Set.univ (ridgeSolution X y lam) := by
  rw [ridgeSolution_def]
  exact Matrix.isMinOn_ridgeObj X y hlam

/-- **Uniqueness of the ridge minimizer**: for `lam > 0`, any global minimizer of
`Matrix.ridgeObj X y lam` equals `ridgeSolution X y lam`. -/
theorem ridgeSolution_eq_of_isMinOn (X : Matrix n d ℝ) (y : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {theta : d → ℝ} (hmin : IsMinOn (Matrix.ridgeObj X y lam) Set.univ theta) :
    theta = ridgeSolution X y lam := by
  have hle : Matrix.ridgeObj X y lam theta ≤ Matrix.ridgeObj X y lam (ridgeSolution X y lam) :=
    hmin (Set.mem_univ _)
  have hdiff := Matrix.ridgeObj_sub_eq_half_ellipsoidNorm_sq X y hlam theta
  dsimp only at hdiff
  rw [← ridgeSolution_def] at hdiff
  have hnorm0 :
      Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) (theta - ridgeSolution X y lam) = 0 := by
    have hsq0 :
        Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) (theta - ridgeSolution X y lam) ^ 2 ≤ 0 := by
      linarith
    exact le_antisymm (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))).le
      (Real.sqrt_nonneg _)
  have hA := Matrix.posDef_ridgeGram X hlam
  have hsq_eq := Matrix.ellipsoidNorm_sq hA.posSemidef (theta - ridgeSolution X y lam)
  rw [hnorm0] at hsq_eq
  have hdot0 : (theta - ridgeSolution X y lam) ⬝ᵥ
      (Matrix.ridgeGram X lam *ᵥ (theta - ridgeSolution X y lam)) = 0 := by
    linarith
  by_contra hne
  have hsub_ne : theta - ridgeSolution X y lam ≠ 0 := sub_ne_zero.mpr hne
  exact (hA.re_dotProduct_pos hsub_ne).ne' (by simpa using hdot0)

/-- **Lemma 6 (`main.tex:487-500`, First Algebraic Equality)**: when
`y = X *ᵥ thetaLin`, `ridgeSolution X y lam = A⁻¹ *ᵥ ((Xᵀ * X) *ᵥ thetaLin)` where
`A = Xᵀ X + lam • I_d`. -/
theorem ridgeSolution_realizable_eq_inv_gram (X : Matrix n d ℝ) (lam : ℝ) (thetaLin : d → ℝ) :
    ridgeSolution X (X *ᵥ thetaLin) lam =
      (Matrix.ridgeGram X lam)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ thetaLin) := by
  rw [ridgeSolution_def, Matrix.mulVec_mulVec thetaLin Xᵀ X]

/-- **Lemma 6 (`main.tex:487-500`, Algebraic Shrinkage Identity)**: when
`y = X *ᵥ thetaLin` and `lam > 0`, `ridgeSolution X y lam = (1 - lam • A⁻¹) *ᵥ thetaLin`. -/
theorem ridgeSolution_realizable_eq (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam)
    (thetaLin : d → ℝ) :
    ridgeSolution X (X *ᵥ thetaLin) lam =
      (1 - lam • (Matrix.ridgeGram X lam)⁻¹) *ᵥ thetaLin := by
  rw [ridgeSolution_def]
  exact Matrix.ridgeMinimizer_realizable_eq X hlam thetaLin

/-- **Lemma 6 (`main.tex:487-500`, Ellipsoid-Norm Contraction)**: when
`y = X *ᵥ thetaLin` and `lam > 0`, `‖ridgeSolution X y lam‖_A ≤ ‖thetaLin‖_A` where
`A = Xᵀ X + lam • I_d`. -/
theorem ellipsoidNorm_ridgeSolution_le (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam)
    (thetaLin : d → ℝ) :
    Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) (ridgeSolution X (X *ᵥ thetaLin) lam) ≤
      Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin := by
  rw [ridgeSolution_def]
  exact Matrix.ellipsoidNorm_ridgeMinimizer_le X hlam thetaLin

end RidgeContraction

end Papers.arxiv_2511_02100
