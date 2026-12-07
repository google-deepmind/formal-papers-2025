module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Nguyen, Binh Nguyen, Duy Nguyen, Viet
   Anh Nguyen, "Distributional Surgery for Language Model Activations", arXiv:2501.15758 (v2),
   https://arxiv.org/abs/2501.15758v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15758.Intervention

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Counterexample for Strict Classifier Events at Rational Tolerance `γ = 1 / 25`

This module sharpens the singular boundary analysis of `Papers.arxiv_2501_15758.Intervention`
on `EuclideanSpace ℝ (Fin 2)` using the explicit rational tolerance `γ = 1 / 25 ∈ (0, 1 / 2)`,
proving that the chance-constrained SDP formulation and its affine pushforward formula fail to
satisfy the strict headwise classifier event `{a | headClassifier θ ϑ a = 0}` on the unguarded
formulation:

1. **Concrete quantile bound (`one_lt_gaussianReliabilityIndex_one_div_25`)**: bounding the upper
   standard Gaussian tail from below by the density at `x = 2` together with `π < 4` and
   `Real.exp 1 < 2.7182818286` yields `1 < ChanceConstrained.gaussianReliabilityIndex (1 / 25)`.
2. **Unique SDP global minimizer (`counterexample_unique_sdp_minimizer`)**: for `θ = e₀`, `ϑ = 0`,
   `μhat = e₀`, `Shat = 1` (`PosDef`), and `γ = 1 / 25`, the triple
   `(μStar = 0, SStar = diag(0, 1), tStar = 0)` is feasible for `IsSDPFeasible`, achieves
   objective `2`, and is the unique global SDP minimizer.
3. **Strict infeasibility and unattained infimum (`counterexample_strict_infeasible`,
   `counterexample_strict_program_inf_eq_two`)**: the closed-form optimal transport map
   `(GStar, gStar)` puts probability `0` on `{a | headClassifier θ ϑ a = 0}`, failing
   `IsInterventionStrictFeasible`. Every strict-feasible affine intervention incurs divergence
   strictly greater than `2`, while the explicit sequence `(diag(0, 1), -((n + 1)⁻¹) • e₀)` is
   strictly feasible for every `n : ℕ` with divergence converging to `2`.

## Main declarations

- `one_lt_gaussianReliabilityIndex_one_div_25`
- `counterexample_unique_sdp_minimizer`
- `counterexample_strict_infeasible`
- `counterexample_strict_program_inf_eq_two`

## Source correspondence

Anchored to `acl.tex` (`arXiv:2501.15758v2`):
- Section `\label{sec:probe}`, Section `\label{sec:OT-intervene}` (`\label{thm:intervene}`,
  `\eqref{eq:intervention}`, `\eqref{eq:sdp}`), and Appendix `\label{sec:proof}`: explicit
  counterexample witnessing the discrepancy between the strict classifier event
  `{a | ϑ + ⟪θ, a⟫_ℝ < 0}` and the closed halfspace event `{a | ϑ + ⟪θ, a⟫_ℝ ≤ 0}` at
  `γ = 1 / 25`.

## Formalization Notes

Documents and formally verifies the strict-vs-closed halfspace boundary discrepancy for the
optimal headwise intervention theorem in `arXiv:2501.15758v2`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15758

open Filter MeasureTheory PaperLib ProbabilityTheory Topology
open scoped Matrix MatrixOrder

section ErrataCounterexample

/-- At tolerance `γ = 1 / 25`, the standard Gaussian reliability index satisfies `1 < Φ⁻¹(24 / 25)`.
-/
theorem one_lt_gaussianReliabilityIndex_one_div_25 :
    1 < ChanceConstrained.gaussianReliabilityIndex (1 / 25) := by
  have hpi : 2 * Real.pi < 9 := by linarith [Real.pi_lt_four]
  have hsqrt_lt : √(2 * Real.pi) < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hexp1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2_lt : Real.exp 2 < 8 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hprod_lt : √(2 * Real.pi) * Real.exp 2 < 25 := by
    have hs_pos : 0 ≤ √(2 * Real.pi) := Real.sqrt_nonneg _
    have he_pos : 0 < Real.exp 2 := Real.exp_pos 2
    nlinarith
  have hdens_gt : (1 / 25 : ℝ) < ProbabilityTheory.gaussianPDFReal 0 1 2 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hpow : -(2 ^ 2 / 2 : ℝ) = -2 := by norm_num
    rw [hpow, Real.exp_neg, ← mul_inv]
    have hprod_pos : 0 < √(2 * Real.pi) * Real.exp 2 :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos 2)
    rw [one_div, inv_lt_inv₀ (by norm_num) hprod_pos]
    exact hprod_lt
  have htail := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := 0) (s := 1) (t := 1) (1 : NNReal) zero_le_one
  rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 1,
    show (0 - 1 : ℝ) / √((1 : NNReal) : ℝ) = -1 by norm_num,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg 1] at htail
  have hcdf_lt : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 < 1 - 1 / 25 := by
    linarith
  have hγ : (1 / 25 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hcdf_idx : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      (ChanceConstrained.gaussianReliabilityIndex (1 / 25)) = 1 - 1 / 25 :=
    ChanceConstrained.cdf_gaussianReliabilityIndex hγ
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  exact hmono.lt_iff_lt.mp (hcdf_idx ▸ hcdf_lt)

private lemma sStar_fin_two_posSemidef :
    (Matrix.diagonal (![0, 1] : Fin 2 → ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private lemma sStar_fin_two_mul_e0 :
    (Matrix.diagonal (![0, 1] : Fin 2 → ℝ)).toEuclideanLin (EuclideanSpace.single 0 1) = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

private lemma sStar_fin_two_mul_self :
    Matrix.diagonal (![0, 1] : Fin 2 → ℝ) * 1 *
        (Matrix.diagonal (![0, 1] : Fin 2 → ℝ))ᵀ =
      Matrix.diagonal (![0, 1] : Fin 2 → ℝ) * Matrix.diagonal (![0, 1] : Fin 2 → ℝ) := by
  rw [Matrix.mul_one, Matrix.diagonal_transpose]

private lemma sStar_fin_two_mul_self_eq_self :
    Matrix.diagonal (![0, 1] : Fin 2 → ℝ) * Matrix.diagonal (![0, 1] : Fin 2 → ℝ) =
      Matrix.diagonal (![0, 1] : Fin 2 → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal]

private lemma sdpObjective_fin_two_eq (S : Matrix (Fin 2) (Fin 2) ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    sdpObjective (EuclideanSpace.single 0 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) μ S =
      (μ 0 - 1) ^ 2 + μ 1 ^ 2 +
        ((S 0 0 - 1) ^ 2 + S 0 1 ^ 2 + S 1 0 ^ 2 + (S 1 1 - 1) ^ 2) := by
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := CFC.sqrt_one
  rw [sdpObjective_eq_sum_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    hsqrt1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hμ0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  have hμ1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  have h100 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by simp
  have h101 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp
  have h110 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by simp
  have h111 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by simp
  simp only [PiLp.sub_apply, hμ0, hμ1, sub_zero, h100, h101, h110, h111,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Unique global SDP minimizer on `EuclideanSpace ℝ (Fin 2)` at rational tolerance `γ = 1 / 25`:
with `θ = e₀`, `ϑ = 0`, `μhat = e₀`, `Shat = 1` (`PosDef`), `(μStar = 0, SStar = diag(0, 1),
tStar = 0)` is feasible for `IsSDPFeasible`, attains objective `2`, and is the unique global
minimizer of the SDP objective over all feasible triples. -/
theorem counterexample_unique_sdp_minimizer :
    let θ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ϑ : ℝ := 0
    let γ : ℝ := 1 / 25
    let μhat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Shat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μStar : EuclideanSpace ℝ (Fin 2) := 0
    let SStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let tStar : ℝ := 0
    Shat.PosDef ∧ γ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ headClassifier θ ϑ μhat = 1 ∧
      IsSDPFeasible θ ϑ γ μStar SStar tStar ∧ sdpObjective μhat Shat μStar SStar = 2 ∧
      (∀ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ),
        IsSDPFeasible θ ϑ γ μ S t → 2 ≤ sdpObjective μhat Shat μ S) ∧
      (∀ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ),
        IsSDPFeasible θ ϑ γ μ S t → sdpObjective μhat Shat μ S = 2 →
          μ = μStar ∧ S = SStar ∧ t = tStar) := by
  intro θ ϑ γ μhat Shat μStar SStar tStar
  have hShat : Shat.PosDef := Matrix.PosDef.one
  have hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  have hμhat_cls : headClassifier θ ϑ μhat = 1 := by
    rw [headClassifier_eq_one_iff]
    have h1 : inner ℝ θ μhat = 1 := by simp [θ, μhat]
    linarith
  have hfeasStar : IsSDPFeasible θ ϑ γ μStar SStar tStar := by
    refine ⟨sStar_fin_two_posSemidef, le_rfl, ?_, ?_⟩
    · rw [sStar_fin_two_mul_e0, norm_zero]
    · simp [μStar, ϑ, tStar]
  have hvalStar : sdpObjective μhat Shat μStar SStar = 2 := by
    rw [sdpObjective_fin_two_eq]
    simp [μStar, SStar]
    norm_num
  have hκ : 1 < ChanceConstrained.gaussianReliabilityIndex γ :=
    one_lt_gaussianReliabilityIndex_one_div_25
  have hbounds : ∀ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ),
      IsSDPFeasible θ ϑ γ μ S t →
        μ 0 ≤ -t ∧ |S 0 0| ≤ t ∧ 2 ≤ (μ 0 - 1) ^ 2 + (S 0 0 - 1) ^ 2 := by
    intro μ S t hfeas
    rcases hfeas with ⟨_, ht_nonneg, hnorm_le, hsoc⟩
    have hθμ : inner ℝ θ μ = μ 0 := by
      dsimp only [θ]
      rw [EuclideanSpace.inner_single_left]
      simp
    have hμ0 : μ 0 ≤ -t := by
      have hkt : t ≤ ChanceConstrained.gaussianReliabilityIndex γ * t := by nlinarith
      dsimp only [ϑ] at hsoc
      linarith
    have hSθ0 : (S.toEuclideanLin θ) 0 = S 0 0 := by
      simp [θ, Matrix.toEuclideanLin, Matrix.mulVec_single]
    have hS00 : |S 0 0| ≤ t := by
      calc |S 0 0| = |(S.toEuclideanLin θ) 0| := by rw [hSθ0]
        _ = ‖(S.toEuclideanLin θ) 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖S.toEuclideanLin θ‖ := PiLp.norm_apply_le _ 0
        _ ≤ t := hnorm_le
    have hS00_le : S 0 0 ≤ t := (abs_le.mp hS00).2
    have hquad : 2 ≤ (μ 0 - 1) ^ 2 + (S 0 0 - 1) ^ 2 := by
      have h1 : (1 + t) ^ 2 ≤ (μ 0 - 1) ^ 2 := by nlinarith
      by_cases ht1 : t ≤ 1
      · have h2 : (1 - t) ^ 2 ≤ (S 0 0 - 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg t]
      · have ht1' : 1 < t := lt_of_not_ge ht1
        nlinarith [sq_nonneg (S 0 0 - 1)]
    exact ⟨hμ0, hS00, hquad⟩
  have hmin : ∀ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ),
      IsSDPFeasible θ ϑ γ μ S t → 2 ≤ sdpObjective μhat Shat μ S := by
    intro μ S t hfeas
    have hquad := (hbounds μ S t hfeas).2.2
    rw [sdpObjective_fin_two_eq]
    nlinarith [sq_nonneg (μ 1), sq_nonneg (S 0 1), sq_nonneg (S 1 0), sq_nonneg (S 1 1 - 1)]
  have huniq : ∀ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ),
      IsSDPFeasible θ ϑ γ μ S t → sdpObjective μhat Shat μ S = 2 →
        μ = μStar ∧ S = SStar ∧ t = tStar := by
    intro μ S t hfeas hval
    obtain ⟨hμ0, hS00, hquad⟩ := hbounds μ S t hfeas
    have ht_nonneg : 0 ≤ t := hfeas.2.1
    rw [sdpObjective_fin_two_eq] at hval
    have hsq1 : μ 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (μ 1), sq_nonneg (S 0 1), sq_nonneg (S 1 0), sq_nonneg (S 1 1 - 1)]
    have hsq01 : S 0 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (μ 1), sq_nonneg (S 0 1), sq_nonneg (S 1 0), sq_nonneg (S 1 1 - 1)]
    have hsq10 : S 1 0 ^ 2 = 0 := by
      nlinarith [sq_nonneg (μ 1), sq_nonneg (S 0 1), sq_nonneg (S 1 0), sq_nonneg (S 1 1 - 1)]
    have hsq11 : (S 1 1 - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (μ 1), sq_nonneg (S 0 1), sq_nonneg (S 1 0), sq_nonneg (S 1 1 - 1)]
    have hμ1 : μ 1 = 0 := sq_eq_zero_iff.mp hsq1
    have hS01 : S 0 1 = 0 := sq_eq_zero_iff.mp hsq01
    have hS10 : S 1 0 = 0 := sq_eq_zero_iff.mp hsq10
    have hS11 : S 1 1 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq11)
    have hmain2 : (μ 0 - 1) ^ 2 + (S 0 0 - 1) ^ 2 = 2 := by linarith
    have ht_zero : t = 0 := by
      by_cases ht1 : t ≤ 1
      · have h1 : (1 + t) ^ 2 ≤ (μ 0 - 1) ^ 2 := by nlinarith
        have hS00_le : S 0 0 ≤ t := (abs_le.mp hS00).2
        have h2 : (1 - t) ^ 2 ≤ (S 0 0 - 1) ^ 2 := by nlinarith
        have htsq : t ^ 2 = 0 := by nlinarith
        exact sq_eq_zero_iff.mp htsq
      · have ht1' : 1 < t := lt_of_not_ge ht1
        have h1 : (1 + t) ^ 2 ≤ (μ 0 - 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (S 0 0 - 1)]
    have hS00_zero : S 0 0 = 0 := by
      rw [ht_zero] at hS00
      exact abs_nonpos_iff.mp hS00
    have hμ0_zero : μ 0 = 0 := by
      rw [ht_zero, neg_zero] at hμ0
      rw [hS00_zero] at hmain2
      have hsq : (μ 0 - 1) ^ 2 = 1 := by linarith
      nlinarith
    refine ⟨?_, ?_, ht_zero⟩
    · ext i
      fin_cases i
      · exact hμ0_zero
      · exact hμ1
    · ext i j
      fin_cases i <;> fin_cases j
      · simpa [SStar] using hS00_zero
      · simpa [SStar] using hS01
      · simpa [SStar] using hS10
      · simpa [SStar] using hS11
  exact ⟨hShat, hγ, hμhat_cls, hfeasStar, hvalStar, hmin, huniq⟩

/-- Strict classifier-event failure of the closed-form solution `(GStar, gStar)` at `γ = 1 / 25`,
together with strict non-attainment of the infimum `2`: `(GStar, gStar)` assigns probability `0`
to `{a | headClassifier θ ϑ a = 0}`, violates `IsInterventionStrictFeasible`, satisfies
`IsInterventionClosedFeasible`, and no strict-feasible affine intervention achieves divergence
`≤ 2`. -/
theorem counterexample_strict_infeasible :
    let μStar : EuclideanSpace ℝ (Fin 2) := 0
    let SStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let θ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ϑ : ℝ := 0
    let γ : ℝ := 1 / 25
    let μhat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Shat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let GStar := optimalInterventionMatrix Shat SStar
    let gStar := optimalInterventionBias Shat SStar μhat μStar
    ((ProbabilityTheory.multivariateGaussian μhat Shat).map
        (affineHeadIntervention GStar gStar)).real {a | headClassifier θ ϑ a = 0} = 0 ∧
      ¬ IsInterventionStrictFeasible θ ϑ γ μhat Shat GStar gStar ∧
      IsInterventionClosedFeasible θ ϑ γ μhat Shat GStar gStar ∧
      ∀ (G : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)),
        IsInterventionStrictFeasible θ ϑ γ μhat Shat G g →
          2 < gaussianMomentDivergence μhat (G.toEuclideanLin μhat + g) Shat (G * Shat * Gᵀ) := by
  intro μStar SStar θ ϑ γ μhat Shat GStar gStar
  obtain ⟨hShat, hγ, _, hfeasStar, hvalStar, hmin, huniq⟩ := counterexample_unique_sdp_minimizer
  have hSS : (SStar * SStar).PosSemidef := by
    rw [sStar_fin_two_mul_self_eq_self]
    exact sStar_fin_two_posSemidef
  have hsqrt : (CFC.sqrt (SStar * SStar)).toEuclideanLin θ = 0 := by
    have hsqrt_eq : CFC.sqrt (SStar * SStar) = SStar :=
      CFC.sqrt_unique rfl sStar_fin_two_posSemidef.nonneg
    rw [hsqrt_eq]
    exact sStar_fin_two_mul_e0
  have hevent_eq :
      {a : EuclideanSpace ℝ (Fin 2) | headClassifier θ ϑ a = 0} =
        {a : EuclideanSpace ℝ (Fin 2) | ϑ + inner ℝ θ a < 0} := by
    ext a
    simp only [Set.mem_ofPred_eq, headClassifier_eq_zero_iff]
  have hprobStar :
      ((ProbabilityTheory.multivariateGaussian μhat Shat).map
          (affineHeadIntervention GStar gStar)).real {a | headClassifier θ ϑ a = 0} = 0 := by
    rw [hevent_eq, map_optimalIntervention_multivariateGaussian hShat sStar_fin_two_posSemidef,
      multivariateGaussian_strict_halfspace_of_sqrt_eq_zero μStar θ ϑ hSS hsqrt]
    have hzero : ϑ + inner ℝ θ μStar = 0 := by simp [ϑ, μStar]
    simp [hzero]
  have hnot_strictStar : ¬ IsInterventionStrictFeasible θ ϑ γ μhat Shat GStar gStar := by
    rw [isInterventionStrictFeasible_def, hprobStar]
    norm_num [γ]
  have hclosedStar : IsInterventionClosedFeasible θ ϑ γ μhat Shat GStar gStar :=
    isInterventionClosedFeasible_of_sdpFeasible hShat hγ hfeasStar
  have hgt2 : ∀ (G : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)),
      IsInterventionStrictFeasible θ ϑ γ μhat Shat G g →
        2 < gaussianMomentDivergence μhat (G.toEuclideanLin μhat + g) Shat (G * Shat * Gᵀ) := by
    intro G g hstrict
    obtain ⟨hfeasGg, hobjGg⟩ :=
      sdpFeasible_of_isInterventionClosedFeasible hShat.posSemidef hγ hstrict.to_closed
    have hle2 : 2 ≤ gaussianMomentDivergence μhat (G.toEuclideanLin μhat + g) Shat
        (G * Shat * Gᵀ) := by
      rw [← hobjGg]
      exact hmin _ _ _ hfeasGg
    refine lt_of_le_of_ne hle2 fun heq ↦ ?_
    have hval2 : sdpObjective μhat Shat (G.toEuclideanLin μhat + g)
        (CFC.sqrt (G * Shat * Gᵀ)) = 2 := by
      rw [hobjGg, ← heq]
    obtain ⟨hμeq, hSeq, _⟩ := huniq _ _ _ hfeasGg hval2
    have hS2 : (G * Shat * Gᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hShat.posSemidef.mul_mul_conjTranspose_same G
    have hsqrt_eq : (CFC.sqrt (G * Shat * Gᵀ)).toEuclideanLin θ = 0 := by
      rw [hSeq]
      exact sStar_fin_two_mul_e0
    have hprobGg :
        ((ProbabilityTheory.multivariateGaussian μhat Shat).map
            (affineHeadIntervention G g)).real {a | headClassifier θ ϑ a = 0} = 0 := by
      rw [hevent_eq, map_affineHeadIntervention_multivariateGaussian μhat hShat.posSemidef G g,
        multivariateGaussian_strict_halfspace_of_sqrt_eq_zero _ θ ϑ hS2 hsqrt_eq, hμeq]
      have hzero : ϑ + inner ℝ θ (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp [ϑ]
      rw [hzero, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl 0)]
    rw [isInterventionStrictFeasible_def, hprobGg] at hstrict
    norm_num [γ] at hstrict
  exact ⟨hprobStar, hnot_strictStar, hclosedStar, hgt2⟩

/-- Unattained infimum `2` of the strict-event intervention program at `γ = 1 / 25`: the explicit
sequence `Gₙ = diag(0, 1)`, `gₙ = -((n + 1)⁻¹) • e₀` is strictly feasible for every `n : ℕ` with
moment divergence converging to `2`. -/
theorem counterexample_strict_program_inf_eq_two :
    let Gₙ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let gₙ : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ (-(((n : ℝ) + 1)⁻¹)) • EuclideanSpace.single 0 1
    let θ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let μhat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Shat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ϑ : ℝ := 0
    let γ : ℝ := 1 / 25
    (∀ n : ℕ, IsInterventionStrictFeasible θ ϑ γ μhat Shat Gₙ (gₙ n)) ∧
      Tendsto (fun n : ℕ ↦
        gaussianMomentDivergence μhat (Gₙ.toEuclideanLin μhat + gₙ n) Shat (Gₙ * Shat * Gₙᵀ))
        atTop (𝓝 2) := by
  intro Gₙ gₙ θ μhat Shat ϑ γ
  have hShat : Shat.PosDef := Matrix.PosDef.one
  have hGₙ_psd : Gₙ.PosSemidef := sStar_fin_two_posSemidef
  have hGₙθ : Gₙ.toEuclideanLin θ = 0 := sStar_fin_two_mul_e0
  have hGₙμhat : Gₙ.toEuclideanLin μhat = 0 := sStar_fin_two_mul_e0
  have hcov : Gₙ * Shat * Gₙᵀ = Gₙ * Gₙ := sStar_fin_two_mul_self
  have hcov_eq : Gₙ * Gₙ = Gₙ := sStar_fin_two_mul_self_eq_self
  have hS2 : (Gₙ * Shat * Gₙᵀ).PosSemidef := by
    rw [hcov, hcov_eq]
    exact hGₙ_psd
  have hsqrt : (CFC.sqrt (Gₙ * Shat * Gₙᵀ)).toEuclideanLin θ = 0 := by
    have hsqrt_eq : CFC.sqrt (Gₙ * Gₙ) = Gₙ := CFC.sqrt_unique rfl hGₙ_psd.nonneg
    rw [hcov, hsqrt_eq]
    exact hGₙθ
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [isInterventionStrictFeasible_iff,
      map_affineHeadIntervention_multivariateGaussian μhat hShat.posSemidef Gₙ (gₙ n),
      multivariateGaussian_strict_halfspace_of_sqrt_eq_zero _ θ ϑ hS2 hsqrt, hGₙμhat,
      zero_add, zero_add]
    have hinner : inner ℝ θ (gₙ n) = -(((n : ℝ) + 1)⁻¹) := by
      dsimp only [θ, gₙ]
      rw [inner_smul_right, EuclideanSpace.inner_single_left]
      simp
    have hneg : inner ℝ θ (gₙ n) < 0 := by
      rw [hinner]
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hneg hnot]
    norm_num [γ]
  · have hformula : ∀ n : ℕ,
        gaussianMomentDivergence μhat (Gₙ.toEuclideanLin μhat + gₙ n) Shat (Gₙ * Shat * Gₙᵀ) =
          (1 + ((n : ℝ) + 1)⁻¹) ^ 2 + 1 := by
      intro n
      rw [hcov, gaussianMomentDivergence_sq_eq_sdpObjective μhat _ Shat hGₙ_psd,
        sdpObjective_fin_two_eq, hGₙμhat, zero_add]
      have hg0 : gₙ n 0 = -(((n : ℝ) + 1)⁻¹) := by simp [gₙ]
      have hg1 : gₙ n 1 = 0 := by simp [gₙ]
      rw [hg0, hg1]
      simp [Gₙ]
      ring
    simp_rw [hformula]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow 2 |>.add
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [show ((1 + (0 : ℝ)) ^ 2 + 1 : ℝ) = 2 by norm_num] at hlim
    exact hlim

end ErrataCounterexample

end Papers.arxiv_2501_15758
