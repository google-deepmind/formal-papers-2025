module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, "Solving a Research Problem
   in Mathematical Statistics with AI Assistance", arXiv:2511.18828v3,
   https://arxiv.org/abs/2511.18828v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18828.OrderKernels
public import Papers.arxiv_2511_18828.ContaminationBias
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Minimax Upper Bounds via Kernel Density Estimation

Pointwise risk analysis and minimax upper bounds for the multivariate kernel density estimator
(KDE) on `EuclideanSpace ℝ (Fin p)` under `W_{q,r}` Wasserstein contamination
(`arXiv:2511.18828`, Section 2.2 and Section 3.3).

## Main definitions and results

* `Papers.arxiv_2511_18828.integral_kdeEstimator`,
  `Papers.arxiv_2511_18828.integrable_sq_kdeEstimator_sub`, and
  `Papers.arxiv_2511_18828.pointwiseSquaredRisk_kdeEstimator_le`: expectation, square
  integrability, and bias–variance decomposition for `kdeEstimator`.
* `Papers.arxiv_2511_18828.kde_variance_le`: variance upper bound `M (∫ K²) / (n h^p)`.
* `Papers.arxiv_2511_18828.kde_smoothness_bias_le`: `s`-Hölder smoothness bias upper bound
  `L (∫ |K(u)| ‖u‖^s du) h^s`.
* `Papers.arxiv_2511_18828.kde_risk_le_of_wassersteinOne`,
  `Papers.arxiv_2511_18828.kde_risk_le_euclidean_quadratic`,
  `Papers.arxiv_2511_18828.kde_risk_le_general_lp`, and
  `Papers.arxiv_2511_18828.kde_risk_le_classical`: unconditional KDE pointwise risk upper
  bounds without extra density, moment, or transport hypotheses.
* `Papers.arxiv_2511_18828.eminimaxRisk_le_classical`,
  `Papers.arxiv_2511_18828.minimaxRisk_le_classical`,
  `Papers.arxiv_2511_18828.eminimaxRisk_le_wassersteinOne`,
  `Papers.arxiv_2511_18828.minimaxRisk_le_wassersteinOne`,
  `Papers.arxiv_2511_18828.eminimaxRisk_le_euclidean_quadratic`,
  `Papers.arxiv_2511_18828.minimaxRisk_le_euclidean_quadratic`,
  `Papers.arxiv_2511_18828.eminimaxRisk_le_general_lp`,
  `Papers.arxiv_2511_18828.minimaxRisk_le_general_lp`,
  `Papers.arxiv_2511_18828.holderMinimaxRisk_le_general_lp`,
  `Papers.arxiv_2511_18828.holderMinimaxRisk_le_euclidean_quadratic`,
  `Papers.arxiv_2511_18828.holderMinimaxRisk_le_wassersteinOne`, and
  `Papers.arxiv_2511_18828.holderMinimaxRisk_le_classical`: unconditional `eminimaxRisk`,
  `minimaxRisk`, and `(s', L')`-Hölder `holderMinimaxRisk` rate upper bounds across all
  contamination regimes.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_18828

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Nat

section KDEEstimator

private lemma memLp_kdeEstimator {p n : ℕ} (h : ℝ)
    {fTilde : EuclideanSpace ℝ (Fin p) → ℝ} (hfTilde : IsProbDensity fTilde)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK_diff : ContDiff ℝ 1 K)
    (hK_supp : HasCompactSupport K) (x₀ : EuclideanSpace ℝ (Fin p)) :
    MemLp (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ kdeEstimator p n K h X x₀) 2
      (Measure.pi fun _ : Fin n ↦ densityMeasure fTilde) := by
  let μ := densityMeasure fTilde
  let μ_pi := Measure.pi (fun _ : Fin n ↦ μ)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_densityMeasure hfTilde
  have : IsProbabilityMeasure μ_pi := Measure.pi.instIsProbabilityMeasure _
  let fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun X ↦ kdeEstimator p n K h X x₀
  have hfHat_meas : Measurable fHat :=
    measurable_kdeEstimator p n hK_diff.continuous.measurable h x₀
  obtain ⟨B, hB⟩ := hK_supp.exists_bound_of_continuous hK_diff.continuous
  let M_hat : ℝ := |(n : ℝ)⁻¹| * ((n : ℝ) * (|h ^ (-(p : ℝ))| * B))
  have hfHat_bdd : ∀ X, ‖fHat X‖ ≤ M_hat := fun X ↦ by
    rw [Real.norm_eq_abs]
    calc |kdeEstimator p n K h X x₀|
        = |(n : ℝ)⁻¹| * |∑ i : Fin n, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - X i))| := by
            rw [kdeEstimator_def, abs_mul]
      _ ≤ |(n : ℝ)⁻¹| * ∑ i : Fin n, |h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - X i))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ |(n : ℝ)⁻¹| * ∑ _i : Fin n, |h ^ (-(p : ℝ))| * B := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (abs_nonneg _)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
      _ = M_hat := by simp [M_hat]
  exact MemLp.of_bound hfHat_meas.aestronglyMeasurable M_hat (ae_of_all _ hfHat_bdd)

/-- Expectation of `kdeEstimator p n K h · x₀` under `n` i.i.d. draws from `fTilde`. -/
lemma integral_kdeEstimator {p n : ℕ} (hn : 1 ≤ n) {h : ℝ}
    {fTilde : EuclideanSpace ℝ (Fin p) → ℝ} (hfTilde : IsProbDensity fTilde)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK_diff : ContDiff ℝ 1 K)
    (hK_supp : HasCompactSupport K) (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∫ X, kdeEstimator p n K h X x₀ ∂(Measure.pi fun _ : Fin n ↦ densityMeasure fTilde) =
      ∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y := by
  let μ := densityMeasure fTilde
  let μ_pi := Measure.pi (fun _ : Fin n ↦ μ)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_densityMeasure hfTilde
  have : IsProbabilityMeasure μ_pi := Measure.pi.instIsProbabilityMeasure _
  let Y : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦ h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y))
  have hY_cont : Continuous Y :=
    continuous_const.mul (hK_diff.continuous.comp
      ((continuous_const.sub continuous_id).const_smul h⁻¹))
  obtain ⟨B, hB⟩ := hK_supp.exists_bound_of_continuous hK_diff.continuous
  have hY_bdd : ∀ y, ‖Y y‖ ≤ |h ^ (-(p : ℝ))| * B := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ Y (X i)) μ_pi := fun i _ ↦
    Integrable.of_bound (hY_cont.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
      (|h ^ (-(p : ℝ))| * B) (ae_of_all _ fun X ↦ hY_bdd (X i))
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn).ne'
  calc ∫ X, kdeEstimator p n K h X x₀ ∂μ_pi
      = (n : ℝ)⁻¹ * ∫ X, ∑ i : Fin n, Y (X i) ∂μ_pi := by
        simp only [kdeEstimator_def, Y, integral_const_mul]
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ X, Y (X i) ∂μ_pi := by
        rw [MeasureTheory.integral_finsetSum _ hint_i]
    _ = (n : ℝ)⁻¹ * ∑ _i : Fin n, ∫ y, Y y ∂μ := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_map (measurable_pi_apply i).aemeasurable hY_cont.aestronglyMeasurable,
          (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq]
    _ = ∫ y, Y y ∂μ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
    _ = ∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y :=
        integral_densityMeasure hfTilde Y

/-- Square integrability of `kdeEstimator p n K h · x₀ - f x₀` under `n` i.i.d. draws from
`fTilde`. -/
lemma integrable_sq_kdeEstimator_sub {p n : ℕ} {h : ℝ}
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ} (hfTilde : IsProbDensity fTilde)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK_diff : ContDiff ℝ 1 K)
    (hK_supp : HasCompactSupport K) (x₀ : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun X ↦ (kdeEstimator p n K h X x₀ - f x₀) ^ 2)
      (Measure.pi fun _ : Fin n ↦ densityMeasure fTilde) := by
  have : IsProbabilityMeasure (densityMeasure fTilde) :=
    isProbabilityMeasure_densityMeasure hfTilde
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ densityMeasure fTilde) :=
    Measure.pi.instIsProbabilityMeasure _
  exact ((memLp_kdeEstimator h hfTilde hK_diff hK_supp x₀).sub (memLp_const (f x₀))).integrable_sq

/-- Bias-variance decomposition of `pointwiseSquaredRisk` for the multivariate KDE. -/
lemma pointwiseSquaredRisk_kdeEstimator_le {p n : ℕ} (hn : 1 ≤ n) {h : ℝ}
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ} (hfTilde : IsProbDensity fTilde)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK_diff : ContDiff ℝ 1 K)
    (hK_supp : HasCompactSupport K) (x₀ : EuclideanSpace ℝ (Fin p)) :
    pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K h X x₀) f fTilde x₀ ≤
      ProbabilityTheory.variance
          (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ kdeEstimator p n K h X x₀)
          (Measure.pi fun _ : Fin n ↦ densityMeasure fTilde) +
        2 * |(∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y) -
              ∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * f y| ^ 2 +
        2 * |(∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * f y) - f x₀| ^ 2 := by
  let μ := densityMeasure fTilde
  let μ_pi := Measure.pi (fun _ : Fin n ↦ μ)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_densityMeasure hfTilde
  have : IsProbabilityMeasure μ_pi := Measure.pi.instIsProbabilityMeasure _
  let fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun X ↦ kdeEstimator p n K h X x₀
  have hfHat_meas : Measurable fHat :=
    measurable_kdeEstimator p n hK_diff.continuous.measurable h x₀
  have hfHat_memLp : MemLp fHat 2 μ_pi := memLp_kdeEstimator h hfTilde hK_diff hK_supp x₀
  set m : ℝ := ∫ X, fHat X ∂μ_pi
  have hm_eq : m = ∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y :=
    integral_kdeEstimator hn hfTilde hK_diff hK_supp x₀
  have hvar_eq : ProbabilityTheory.variance fHat μ_pi = ∫ X, (fHat X - m) ^ 2 ∂μ_pi :=
    variance_eq_integral hfHat_meas.aemeasurable
  have hint_sq1 : Integrable (fun X ↦ (fHat X - m) ^ 2) μ_pi :=
    (hfHat_memLp.sub (memLp_const m)).integrable_sq
  have hint_lin : Integrable (fun X ↦ 2 * (m - f x₀) * (fHat X - m)) μ_pi :=
    (hfHat_memLp.integrable one_le_two |>.sub (integrable_const m)).const_mul _
  have hint_const : Integrable (fun _ : Fin n → EuclideanSpace ℝ (Fin p) ↦ (m - f x₀) ^ 2) μ_pi :=
    integrable_const _
  have hzero_lin : ∫ X, 2 * (m - f x₀) * (fHat X - m) ∂μ_pi = 0 := by
    rw [integral_const_mul,
      integral_sub (hfHat_memLp.integrable one_le_two) (integrable_const m)]
    simp [m]
  have hdecomp : pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K h X x₀) f fTilde x₀ =
      ProbabilityTheory.variance fHat μ_pi + (m - f x₀) ^ 2 := by
    rw [pointwiseSquaredRisk_def, hvar_eq]
    have hpt : (fun X ↦ (fHat X - f x₀) ^ 2) =
        fun X ↦ ((fHat X - m) ^ 2 + 2 * (m - f x₀) * (fHat X - m)) + (m - f x₀) ^ 2 := by
      ext X; ring
    rw [hpt, integral_add (f := fun X ↦ (fHat X - m) ^ 2 + 2 * (m - f x₀) * (fHat X - m))
      (g := fun _ ↦ (m - f x₀) ^ 2) (hint_sq1.add hint_lin) hint_const,
      integral_add hint_sq1 hint_lin, hzero_lin, add_zero, integral_const, probReal_univ, one_smul]
  set μ_f : ℝ := ∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * f y
  have hbias_sq : (m - f x₀) ^ 2 ≤ 2 * |m - μ_f| ^ 2 + 2 * |μ_f - f x₀| ^ 2 := by
    have h1 : m - f x₀ = (m - μ_f) + (μ_f - f x₀) := by ring
    have h2 : ((m - μ_f) + (μ_f - f x₀)) ^ 2 ≤ 2 * (m - μ_f) ^ 2 + 2 * (μ_f - f x₀) ^ 2 := by
      nlinarith [sq_nonneg ((m - μ_f) - (μ_f - f x₀))]
    rw [h1, sq_abs, sq_abs]
    exact h2
  rw [← hm_eq]
  dsimp only [fHat, μ_pi, μ] at hdecomp
  linarith

end KDEEstimator

section KDEVarianceAndBias

/-- **KDE variance upper bound (`arXiv:2511.18828`, Section 3.2).** For `n ≥ 1`, bandwidth `h > 0`,
and contaminated density `fTilde ≤ M`, the variance of `kdeEstimator p n K h · x₀` is at most
`M * (∫ K²) / (n * h ^ p)`. -/
theorem kde_variance_le {p n : ℕ} (hn : 1 ≤ n) {h M : ℝ} (hh : 0 < h)
    {fTilde : EuclideanSpace ℝ (Fin p) → ℝ} (hfTilde : IsProbDensity fTilde)
    (hfTilde_bdd : ∀ x, fTilde x ≤ M)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK_diff : ContDiff ℝ 1 K)
    (hK_supp : HasCompactSupport K) (x₀ : EuclideanSpace ℝ (Fin p)) :
    ProbabilityTheory.variance
        (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ kdeEstimator p n K h X x₀)
        (Measure.pi fun _ : Fin n ↦ densityMeasure fTilde) ≤
      M * (∫ u, K u ^ 2) / ((n : ℝ) * h ^ (p : ℝ)) := by
  let μ := densityMeasure fTilde
  let μ_pi := Measure.pi (fun _ : Fin n ↦ μ)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_densityMeasure hfTilde
  have : IsProbabilityMeasure μ_pi := Measure.pi.instIsProbabilityMeasure _
  let Y : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦ h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y))
  have hY_cont : Continuous Y :=
    continuous_const.mul (hK_diff.continuous.comp
      ((continuous_const.sub continuous_id).const_smul h⁻¹))
  obtain ⟨B, hB⟩ := hK_supp.exists_bound_of_continuous hK_diff.continuous
  have hY_bdd : ∀ y, ‖Y y‖ ≤ h ^ (-(p : ℝ)) * B := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh _)]
    exact mul_le_mul_of_nonneg_left (hB _) (Real.rpow_nonneg hh.le _)
  have hY_memLp : MemLp Y 2 μ :=
    MemLp.of_bound hY_cont.aestronglyMeasurable (h ^ (-(p : ℝ)) * B) (ae_of_all _ hY_bdd)
  have hY_sq_supp : HasCompactSupport (fun y ↦ Y y ^ 2) := by
    obtain ⟨_, hY_supp⟩ := scaledKernel_contDiff_and_hasCompactSupport hh hK_diff hK_supp x₀
    refine HasCompactSupport.of_support_subset_isCompact hY_supp fun y hy ↦ ?_
    refine subset_tsupport _ ?_
    simp only [Function.mem_support, ne_eq, sq_eq_zero_iff] at hy ⊢
    exact hy
  have hY_sq_int : Integrable (fun y ↦ Y y ^ 2) volume :=
    (hY_cont.pow 2).integrable_of_hasCompactSupport hY_sq_supp
  have hY_sq_eval : ∫ y, Y y ^ 2 = h ^ (-(p : ℝ)) * ∫ u, K u ^ 2 := by
    have hrew : (fun y ↦ Y y ^ 2) = fun y ↦ (h ^ (-(p : ℝ))) ^ 2 * K (h⁻¹ • (x₀ - y)) ^ 2 := by
      ext y; dsimp only [Y]; ring
    rw [hrew, integral_const_mul, integral_comp_inv_smul_sub hh x₀ (fun u ↦ K u ^ 2),
      ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast (h ^ (-(p : ℝ))) 2, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
    congr 1
    ring
  have hvar_Y : ProbabilityTheory.variance Y μ ≤ M * (h ^ (-(p : ℝ)) * ∫ u, K u ^ 2) := by
    calc ProbabilityTheory.variance Y μ
        ≤ ∫ y, Y y ^ 2 ∂μ := variance_le_expectation_sq hY_cont.aestronglyMeasurable
      _ = ∫ y, Y y ^ 2 * fTilde y := integral_densityMeasure hfTilde _
      _ ≤ ∫ y, Y y ^ 2 * M := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (hfTilde.1 y))
            (hY_sq_int.mul_const M) (ae_of_all _ fun y ↦ ?_)
          exact mul_le_mul_of_nonneg_left (hfTilde_bdd y) (sq_nonneg _)
      _ = M * (h ^ (-(p : ℝ)) * ∫ u, K u ^ 2) := by
          rw [integral_mul_const, mul_comm, hY_sq_eval]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  calc ProbabilityTheory.variance
          (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ kdeEstimator p n K h X x₀) μ_pi
      = ((n : ℝ)⁻¹) ^ 2 *
          ProbabilityTheory.variance (∑ i : Fin n, fun X ↦ Y (X i)) μ_pi := by
        have hfun : (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ kdeEstimator p n K h X x₀) =
            fun X ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, fun X ↦ Y (X i)) X := by
          ext X; simp [kdeEstimator_def, Y]
        rw [hfun, variance_const_mul]
    _ = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ProbabilityTheory.variance Y μ) := by
        rw [variance_sum_pi (fun _ : Fin n ↦ hY_memLp)]
        simp
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (M * (h ^ (-(p : ℝ)) * ∫ u, K u ^ 2))) := by
        gcongr
    _ = M * (∫ u, K u ^ 2) / ((n : ℝ) * h ^ (p : ℝ)) := by
        rw [Real.rpow_neg hh.le, div_eq_mul_inv, mul_inv]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        calc ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (M * ((h ^ (p : ℝ))⁻¹ * ∫ u, K u ^ 2)))
            = ((n : ℝ)⁻¹ * (n : ℝ)) * (n : ℝ)⁻¹ * M * (h ^ (p : ℝ))⁻¹ * ∫ u, K u ^ 2 := by ring
          _ = 1 * (n : ℝ)⁻¹ * M * (h ^ (p : ℝ))⁻¹ * ∫ u, K u ^ 2 := by
              rw [inv_mul_cancel₀ hn_ne]
          _ = M * (∫ u, K u ^ 2) * ((n : ℝ)⁻¹ * (h ^ (p : ℝ))⁻¹) := by ring

/-- **`s`-Hölder smoothness bias upper bound (`arXiv:2511.18828`, Section 3.2).** For an
`s`-Hölder smooth function `f` with constant `L` and an order-`⌊s⌋` kernel `K`,
`|∫ h^{-p} K((x₀ - y)/h) f(y) dy - f(x₀)| ≤ L * (∫ u, |K u| * ‖u‖ ^ s) * h ^ s`. -/
theorem kde_smoothness_bias_le {p : ℕ} {s L h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : IsHolderSmooth s L f)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK : IsOrderKernel (holderOrder s) K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    |(∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * f y) - f x₀| ≤
      L * (∫ u, |K u| * ‖u‖ ^ s) * h ^ s := by
  obtain ⟨hK_diff, hK_supp, hK_int1, hK_mom⟩ := hK
  have hf_cont : Continuous f := hf.2.2.1.continuous
  have hcov : ∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * f y =
      ∫ u, K u * f (x₀ + (-h) • u) := by
    have hrew : (fun y ↦ h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * f y) =
        fun y ↦ h ^ (-(p : ℝ)) *
          ((fun u ↦ K u * f (x₀ + (-h) • u)) (h⁻¹ • (x₀ - y))) := by
      ext y
      dsimp only
      have harg : x₀ + (-h) • (h⁻¹ • (x₀ - y)) = y := by
        rw [neg_smul, smul_smul, mul_inv_cancel₀ hh.ne', one_smul, ← sub_eq_add_neg,
          sub_sub_cancel]
      rw [harg, mul_assoc]
    rw [hrew, integral_const_mul,
      integral_comp_inv_smul_sub hh x₀ (fun u ↦ K u * f (x₀ + (-h) • u)), ← mul_assoc,
      ← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero, one_mul]
  have hfx₀ : f x₀ = ∫ u, K u * f x₀ := by
    rw [integral_mul_const, hK_int1, one_mul]
  set l : ℕ := holderOrder s
  have hint_u : ∀ g : EuclideanSpace ℝ (Fin p) → ℝ, Continuous g →
      Integrable (fun u ↦ K u * g u) volume := fun g hg ↦
    (hK_diff.continuous.mul hg).integrable_of_hasCompactSupport hK_supp.mul_right
  have hvan_k : ∀ k ∈ Finset.Icc 1 l,
      ∫ u, K u * ((k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ (-h) • u)) = 0 := by
    intro k hk
    obtain ⟨hk1, hkl⟩ := Finset.mem_Icc.mp hk
    have hpull : (fun u ↦ K u * ((k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ (-h) • u))) =
        fun u ↦ ((k ! : ℝ)⁻¹ * (-h) ^ k) * (K u * iteratedFDeriv ℝ k f x₀ (fun _ ↦ u)) := by
      ext u
      rw [(iteratedFDeriv ℝ k f x₀).map_smul_univ (fun _ ↦ (-h)) (fun _ ↦ u)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hpull, integral_const_mul, hK_mom k hk1 hkl (iteratedFDeriv ℝ k f x₀), mul_zero]
  have hvan_sum : ∫ u, K u *
      ∑ k ∈ Finset.Icc 1 l, (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ (-h) • u) = 0 := by
    have hsum_fn : (fun u ↦ K u *
        ∑ k ∈ Finset.Icc 1 l, (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ (-h) • u)) =
        fun u ↦ ∑ k ∈ Finset.Icc 1 l,
          K u * ((k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ (-h) • u)) := by
      ext u; rw [Finset.mul_sum]
    rw [hsum_fn, MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_u _ (by fun_prop)]
    exact Finset.sum_eq_zero hvan_k
  let R : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦
    f (x₀ + (-h) • u) - f x₀ -
      ∑ k ∈ Finset.Icc 1 l, (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ (-h) • u)
  have hsum_cont : Continuous (fun u : EuclideanSpace ℝ (Fin p) ↦
      ∑ k ∈ Finset.Icc 1 l, (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ (-h) • u)) := by
    fun_prop
  have hbias_eq : (∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * f y) - f x₀ =
      ∫ u, K u * R u := by
    have hint1 := hint_u (fun u ↦ f (x₀ + (-h) • u))
      (hf_cont.comp (continuous_const.add (continuous_id.const_smul (-h))))
    have hint2 := hint_u (fun _ ↦ f x₀) continuous_const
    have hint3 := hint_u (fun u ↦ ∑ k ∈ Finset.Icc 1 l,
      (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ (-h) • u)) hsum_cont
    have h1 : (∫ u, K u * f (x₀ + (-h) • u)) - ∫ u, K u * f x₀ =
        ∫ u, (K u * f (x₀ + (-h) • u) - K u * f x₀) :=
      (integral_sub hint1 hint2).symm
    have h2 : (∫ u, (K u * f (x₀ + (-h) • u) - K u * f x₀)) - 0 = ∫ u, K u * R u := by
      conv_lhs => rw [← hvan_sum]
      rw [← integral_sub (f := fun u ↦ K u * f (x₀ + (-h) • u) - K u * f x₀)
        (g := fun u ↦ K u *
          ∑ k ∈ Finset.Icc 1 l, (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ (-h) • u))
        (hint1.sub hint2) hint3]
      congr 1; ext u; dsimp only [R]; ring
    rw [hcov, hfx₀, h1]
    linarith
  have hdom_int : Integrable (fun u ↦ |K u| * ‖u‖ ^ s) volume := by
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin p) ↦ |K u| * ‖u‖ ^ s) :=
      hK_diff.continuous.abs.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hf.1.le)
    have hsupp : HasCompactSupport (fun u : EuclideanSpace ℝ (Fin p) ↦ |K u| * ‖u‖ ^ s) := by
      refine HasCompactSupport.of_support_subset_isCompact hK_supp fun u hu ↦ ?_
      refine subset_tsupport _ ?_
      simp only [Function.mem_support, mul_eq_zero, abs_eq_zero, ne_eq, not_or] at hu ⊢
      exact hu.1
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [hbias_eq]
  calc |∫ u, K u * R u|
      ≤ ∫ u, |K u * R u| := abs_integral_le_integral_abs
    _ ≤ ∫ u, (L * h ^ s) * (|K u| * ‖u‖ ^ s) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun u ↦ abs_nonneg _)
          (hdom_int.const_mul _) (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [abs_mul]
        have hRu : |R u| ≤ L * ‖u‖ ^ s * h ^ s := by
          have h1 := abs_sub_taylorSum_le_of_isHolderSmooth hf x₀ ((-h) • u)
          have hnorm : ‖(-h) • u‖ ^ s = ‖u‖ ^ s * h ^ s := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh,
              Real.mul_rpow hh.le (norm_nonneg u), mul_comm]
          rwa [hnorm, ← mul_assoc] at h1
        calc |K u| * |R u|
            ≤ |K u| * (L * ‖u‖ ^ s * h ^ s) :=
              mul_le_mul_of_nonneg_left hRu (abs_nonneg _)
          _ = (L * h ^ s) * (|K u| * ‖u‖ ^ s) := by ring
    _ = L * (∫ u, |K u| * ‖u‖ ^ s) * h ^ s := by
        rw [integral_const_mul]
        ring

end KDEVarianceAndBias

/-- For `n ≥ 1` and `ε ∈ (0, 1]`, the minimax optimal bandwidth satisfies `h⋆ ≤ 1`. -/
lemma optimalBandwidth_le_one {p n : ℕ} (hn : 1 ≤ n) {s r ε : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) : optimalBandwidth p n s r ε ≤ 1 := by
  rw [optimalBandwidth_def]
  refine max_le ?_ (Real.rpow_le_one hε0.le hε1 (by positivity))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : 0 < 2 * s + (p : ℝ) := by positivity
  exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr (div_nonneg zero_le_one hB.le))

/-- Raising the minimax optimal bandwidth to the `2s`-th power yields the minimax rate. -/
lemma optimalBandwidth_rpow_two_mul_eq_minimaxRate {p n : ℕ} (hn : 1 ≤ n) {s r ε : ℝ}
    (hs : 0 < s) (_hr : 0 < r) (hε : 0 ≤ ε) :
    optimalBandwidth p n s r ε ^ (2 * s) = minimaxRate p n s r ε := by
  rw [optimalBandwidth_def, minimaxRate_def]
  have hn' : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have h1 : 0 < (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ)))) := Real.rpow_pos_of_pos hn' _
  have h2 : 0 ≤ ε ^ (1 / (s + 1 + (p : ℝ) / r)) := Real.rpow_nonneg hε _
  have hmono : MonotoneOn (fun x : ℝ ↦ x ^ (2 * s)) (Ici 0) :=
    Real.monotoneOn_rpow_Ici_of_exponent_nonneg (by positivity)
  rw [hmono.map_max (mem_Ici.mpr h1.le) (mem_Ici.mpr h2),
    ← Real.rpow_mul hn'.le, ← Real.rpow_mul hε]
  congr 2 <;> ring

/-- Classical uncontaminated regime: when `ε ≤ n ^ (-(s + 1 + p / r) / (2 * s + p))`, both the
optimal bandwidth and minimax rate equal their unperturbed values. -/
lemma minimaxRate_eq_classical_of_le {p n : ℕ} (hn : 1 ≤ n) {s r ε : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hε : 0 ≤ ε)
    (hε_le : ε ≤ (n : ℝ) ^ (-((s + 1 + (p : ℝ) / r) / (2 * s + (p : ℝ))))) :
    optimalBandwidth p n s r ε = (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ)))) ∧
      minimaxRate p n s r ε = (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hA : 0 < s + 1 + (p : ℝ) / r := by positivity
  have hB : 0 < 2 * s + (p : ℝ) := by positivity
  have hcontam_le : ε ^ (1 / (s + 1 + (p : ℝ) / r)) ≤ (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ)))) := by
    calc ε ^ (1 / (s + 1 + (p : ℝ) / r))
        ≤ ((n : ℝ) ^ (-((s + 1 + (p : ℝ) / r) / (2 * s + (p : ℝ))))) ^
            (1 / (s + 1 + (p : ℝ) / r)) := Real.rpow_le_rpow hε hε_le (by positivity)
      _ = (n : ℝ) ^ (-((s + 1 + (p : ℝ) / r) / (2 * s + (p : ℝ))) *
            (1 / (s + 1 + (p : ℝ) / r))) := (Real.rpow_mul hn'.le _ _).symm
      _ = (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ)))) := by congr 1; field_simp [hA.ne', hB.ne']
  have hh : optimalBandwidth p n s r ε = (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ)))) := by
    rw [optimalBandwidth_def, max_eq_left hcontam_le]
  refine ⟨hh, ?_⟩
  calc minimaxRate p n s r ε
      = optimalBandwidth p n s r ε ^ (2 * s) :=
          (optimalBandwidth_rpow_two_mul_eq_minimaxRate hn hs hr hε).symm
    _ = ((n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))) ^ (2 * s) := by rw [hh]
    _ = (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))) * (2 * s)) := (Real.rpow_mul hn'.le _ _).symm
    _ = (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) := by congr 1; ring

section MinimaxUpperBounds

private lemma one_div_mul_optimalBandwidth_rpow_le_minimaxRate {p n : ℕ} (hn : 1 ≤ n)
    {s r ε : ℝ} (hs : 0 < s) :
    ((n : ℝ) * optimalBandwidth p n s r ε ^ (p : ℝ))⁻¹ ≤ minimaxRate p n s r ε := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hdenom : 0 < 2 * s + (p : ℝ) := by positivity
  set h₁ : ℝ := (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))
  have hh₁_pos : 0 < h₁ := Real.rpow_pos_of_pos hn_pos _
  have hh₁_le : h₁ ≤ optimalBandwidth p n s r ε := le_max_left _ _
  have hp_le : h₁ ^ (p : ℝ) ≤ optimalBandwidth p n s r ε ^ (p : ℝ) :=
    Real.rpow_le_rpow hh₁_pos.le hh₁_le (Nat.cast_nonneg p)
  have hprod_ge : (n : ℝ) ^ (2 * s / (2 * s + (p : ℝ))) ≤
      (n : ℝ) * optimalBandwidth p n s r ε ^ (p : ℝ) := by
    calc (n : ℝ) ^ (2 * s / (2 * s + (p : ℝ)))
        = (n : ℝ) * h₁ ^ (p : ℝ) := by
          dsimp only [h₁]
          rw [← Real.rpow_mul hn_pos.le,
            show (n : ℝ) * (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))) * (p : ℝ)) =
              (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))) * (p : ℝ)) by simp,
            ← Real.rpow_add hn_pos]
          congr 1
          field_simp
          ring
      _ ≤ (n : ℝ) * optimalBandwidth p n s r ε ^ (p : ℝ) :=
          mul_le_mul_of_nonneg_left hp_le hn_pos.le
  calc ((n : ℝ) * optimalBandwidth p n s r ε ^ (p : ℝ))⁻¹
      ≤ ((n : ℝ) ^ (2 * s / (2 * s + (p : ℝ))))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hprod_ge
    _ = (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) :=
        (Real.rpow_neg hn_pos.le _).symm
    _ ≤ minimaxRate p n s r ε := le_max_left _ _

private lemma eps_mul_optimalBandwidth_rpow_sq_le_minimaxRate {p n : ℕ} (hn : 1 ≤ n)
    {s r ε : ℝ} (hs : 0 < s) (hr : 0 < r) (hε : 0 ≤ ε) :
    (ε * optimalBandwidth p n s r ε ^ (-(1 + (p : ℝ) / r))) ^ 2 ≤ minimaxRate p n s r ε := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [zero_mul, sq, mul_zero]
    exact (minimaxRate_pos hn s r 0).le
  have hdenom : 0 < s + 1 + (p : ℝ) / r := by positivity
  set h₂ : ℝ := ε ^ (1 / (s + 1 + (p : ℝ) / r))
  have hh₂_pos : 0 < h₂ := Real.rpow_pos_of_pos hε_pos _
  have hh₂_le : h₂ ≤ optimalBandwidth p n s r ε := le_max_right _ _
  have hexp_neg : -(1 + (p : ℝ) / r) ≤ 0 := by
    have : 0 ≤ 1 + (p : ℝ) / r := by positivity
    linarith
  have hrpow_le : optimalBandwidth p n s r ε ^ (-(1 + (p : ℝ) / r)) ≤
      h₂ ^ (-(1 + (p : ℝ) / r)) :=
    Real.rpow_le_rpow_of_nonpos hh₂_pos hh₂_le hexp_neg
  have hmul_le : ε * optimalBandwidth p n s r ε ^ (-(1 + (p : ℝ) / r)) ≤
      ε ^ (s / (s + 1 + (p : ℝ) / r)) := by
    calc ε * optimalBandwidth p n s r ε ^ (-(1 + (p : ℝ) / r))
        ≤ ε * h₂ ^ (-(1 + (p : ℝ) / r)) :=
          mul_le_mul_of_nonneg_left hrpow_le hε_pos.le
      _ = ε ^ (s / (s + 1 + (p : ℝ) / r)) := by
          dsimp only [h₂]
          rw [← Real.rpow_mul hε_pos.le,
            show ε * ε ^ (1 / (s + 1 + (p : ℝ) / r) * -(1 + (p : ℝ) / r)) =
              ε ^ (1 : ℝ) * ε ^ (1 / (s + 1 + (p : ℝ) / r) * -(1 + (p : ℝ) / r)) by simp,
            ← Real.rpow_add hε_pos]
          congr 1
          field_simp
          ring
  calc (ε * optimalBandwidth p n s r ε ^ (-(1 + (p : ℝ) / r))) ^ 2
      ≤ (ε ^ (s / (s + 1 + (p : ℝ) / r))) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg hε_pos.le (Real.rpow_nonneg (optimalBandwidth_pos hn s r ε).le _)) hmul_le 2
    _ = ε ^ (2 * s / (s + 1 + (p : ℝ) / r)) := by
        rw [← Real.rpow_natCast (ε ^ _) 2, ← Real.rpow_mul hε_pos.le]
        congr 1; ring
    _ ≤ minimaxRate p n s r ε := le_max_right _ _

private lemma kde_risk_le_of_contam_bias {p n : ℕ} (hn : 1 ≤ n)
    {s L M r ε C_c : ℝ} (hs : 0 < s) (hr : 0 < r) (hε : 0 ≤ ε)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hfTilde : IsProbDensity fTilde)
    (hf_hol : IsHolderSmooth s L f) (hfTilde_bdd : ∀ x, fTilde x ≤ M)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK : IsOrderKernel (holderOrder s) K)
    (x₀ : EuclideanSpace ℝ (Fin p))
    (hbias_contam :
      |(∫ y, optimalBandwidth p n s r ε ^ (-(p : ℝ)) *
            K ((optimalBandwidth p n s r ε)⁻¹ • (x₀ - y)) * fTilde y) -
          ∫ y, optimalBandwidth p n s r ε ^ (-(p : ℝ)) *
            K ((optimalBandwidth p n s r ε)⁻¹ • (x₀ - y)) * f y| ≤
        C_c * ε * optimalBandwidth p n s r ε ^ (-(1 + (p : ℝ) / r))) :
    pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s r ε) X x₀)
        f fTilde x₀ ≤
      (M * (∫ u, K u ^ 2) + 2 * C_c ^ 2 + 2 * (L * ∫ u, |K u| * ‖u‖ ^ s) ^ 2) *
        minimaxRate p n s r ε := by
  set hStar : ℝ := optimalBandwidth p n s r ε
  have hhStar : 0 < hStar := optimalBandwidth_pos hn s r ε
  have hdecomp :=
    pointwiseSquaredRisk_kdeEstimator_le hn (h := hStar) (f := f) hfTilde hK.1 hK.2.1 x₀
  have hvar := kde_variance_le hn hhStar hfTilde hfTilde_bdd hK.1 hK.2.1 x₀
  have hvar_rate : M * (∫ u, K u ^ 2) / ((n : ℝ) * hStar ^ (p : ℝ)) ≤
      (M * ∫ u, K u ^ 2) * minimaxRate p n s r ε := by
    rw [div_eq_mul_inv]
    have hint_nonneg : 0 ≤ ∫ u, K u ^ 2 := integral_nonneg fun u ↦ sq_nonneg _
    have hM_nonneg : 0 ≤ M := (hfTilde.1 x₀).trans (hfTilde_bdd x₀)
    exact mul_le_mul_of_nonneg_left
      (one_div_mul_optimalBandwidth_rpow_le_minimaxRate hn hs)
      (mul_nonneg hM_nonneg hint_nonneg)
  have hcontam_sq : |(∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * fTilde y) -
      ∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * f y| ^ 2 ≤
      C_c ^ 2 * minimaxRate p n s r ε := by
    have h1 : |(∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * fTilde y) -
        ∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * f y| ≤
        C_c * (ε * hStar ^ (-(1 + (p : ℝ) / r))) := by
      linarith [show C_c * ε * hStar ^ (-(1 + (p : ℝ) / r)) =
        C_c * (ε * hStar ^ (-(1 + (p : ℝ) / r))) by ring]
    calc |(∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * fTilde y) -
          ∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * f y| ^ 2
        ≤ (C_c * (ε * hStar ^ (-(1 + (p : ℝ) / r)))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = C_c ^ 2 * (ε * hStar ^ (-(1 + (p : ℝ) / r))) ^ 2 := by ring
      _ ≤ C_c ^ 2 * minimaxRate p n s r ε :=
          mul_le_mul_of_nonneg_left
            (eps_mul_optimalBandwidth_rpow_sq_le_minimaxRate hn hs hr hε) (sq_nonneg _)
  have hsmooth := kde_smoothness_bias_le hhStar hf_hol hK x₀
  have hsmooth_sq : |(∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * f y) - f x₀| ^ 2 ≤
      (L * ∫ u, |K u| * ‖u‖ ^ s) ^ 2 * minimaxRate p n s r ε := by
    set C_s : ℝ := L * ∫ u, |K u| * ‖u‖ ^ s
    calc |(∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * f y) - f x₀| ^ 2
        ≤ (C_s * hStar ^ s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsmooth 2
      _ = C_s ^ 2 * hStar ^ (2 * s) := by
          rw [mul_pow, ← Real.rpow_natCast (hStar ^ s) 2, ← Real.rpow_mul hhStar.le]
          congr 2; ring
      _ = C_s ^ 2 * minimaxRate p n s r ε := by
          rw [optimalBandwidth_rpow_two_mul_eq_minimaxRate hn hs hr hε]
  calc pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K hStar X x₀) f fTilde x₀
      ≤ ProbabilityTheory.variance
            (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ kdeEstimator p n K hStar X x₀)
            (Measure.pi fun _ : Fin n ↦ densityMeasure fTilde) +
          2 * |(∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * fTilde y) -
                ∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * f y| ^ 2 +
          2 * |(∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * f y) - f x₀| ^ 2 := hdecomp
    _ ≤ (M * ∫ u, K u ^ 2) * minimaxRate p n s r ε +
          2 * (C_c ^ 2 * minimaxRate p n s r ε) +
          2 * ((L * ∫ u, |K u| * ‖u‖ ^ s) ^ 2 * minimaxRate p n s r ε) := by
        linarith
    _ = (M * (∫ u, K u ^ 2) + 2 * C_c ^ 2 + 2 * (L * ∫ u, |K u| * ‖u‖ ^ s) ^ 2) *
          minimaxRate p n s r ε := by
        ring

/-- Norm equivalence between `ℓ_q` and Euclidean norms on `ℝ^p`:
`‖toLpVec q v‖ ≤ max p 1 * ‖v‖` for all `p : ℕ` and `q ∈ [1, ∞]`. -/
lemma norm_toLpVec_le_max_one_mul_norm {p : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (v : EuclideanSpace ℝ (Fin p)) :
    ‖toLpVec q v‖ ≤ max (p : ℝ) 1 * ‖v‖ := by
  by_cases hq_top : q = ∞
  · subst hq_top
    have hciSup : ‖toLpVec ∞ v‖ ≤ ‖v‖ := by
      rw [PiLp.norm_eq_ciSup]
      exact Real.iSup_le (fun i ↦ PiLp.norm_apply_le v i) (norm_nonneg v)
    exact hciSup.trans <| by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right (p : ℝ) 1) (norm_nonneg v)
  · have hq_ge : 1 ≤ q := Fact.out
    have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le hq_ge).ne' hq_top
    have hq_ge_one : 1 ≤ q.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq_top).2 hq_ge
    have hinv_nonneg : 0 ≤ 1 / q.toReal := one_div_nonneg.2 hq_pos.le
    have hinv_le_one : 1 / q.toReal ≤ 1 := div_le_one_of_le₀ hq_ge_one hq_pos.le
    have hsum_le : ∑ i : Fin p, ‖(toLpVec q v) i‖ ^ q.toReal ≤ (p : ℝ) * ‖v‖ ^ q.toReal := by
      calc ∑ i : Fin p, ‖(toLpVec q v) i‖ ^ q.toReal
          ≤ ∑ _i : Fin p, ‖v‖ ^ q.toReal :=
            Finset.sum_le_sum fun i _ ↦
              Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le v i) hq_pos.le
        _ = (p : ℝ) * ‖v‖ ^ q.toReal := by simp
    have hp_pow : (p : ℝ) ^ (1 / q.toReal) ≤ max (p : ℝ) 1 := by
      calc (p : ℝ) ^ (1 / q.toReal)
          ≤ (max (p : ℝ) 1) ^ (1 / q.toReal) :=
            Real.rpow_le_rpow (Nat.cast_nonneg p) (le_max_left _ _) hinv_nonneg
        _ ≤ (max (p : ℝ) 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hinv_le_one
        _ = max (p : ℝ) 1 := Real.rpow_one _
    rw [PiLp.norm_eq_sum hq_pos]
    calc (∑ i : Fin p, ‖(toLpVec q v) i‖ ^ q.toReal) ^ (1 / q.toReal)
        ≤ ((p : ℝ) * ‖v‖ ^ q.toReal) ^ (1 / q.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum_le hinv_nonneg
      _ = (p : ℝ) ^ (1 / q.toReal) * (‖v‖ ^ q.toReal) ^ (1 / q.toReal) :=
          Real.mul_rpow (Nat.cast_nonneg p) (Real.rpow_nonneg (norm_nonneg v) _)
      _ = (p : ℝ) ^ (1 / q.toReal) * ‖v‖ := by
          rw [← Real.rpow_mul (norm_nonneg v), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ ≤ max (p : ℝ) 1 * ‖v‖ :=
          mul_le_mul_of_nonneg_right hp_pow (norm_nonneg v)

/-- Risk constant for the KDE under bounded displacement-interpolant density (`1 < r`). -/
noncomputable def kdeBoundedInterpConst (p : ℕ) (s L M : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (r M_ρ : ℝ) (K : EuclideanSpace ℝ (Fin p) → ℝ) : ℝ :=
  M * (∫ u, K u ^ 2) +
    2 * (kernelGradLpNorm q r K * M_ρ ^ (1 - 1 / r)) ^ 2 +
    2 * (L * ∫ u, |K u| * ‖u‖ ^ s) ^ 2

lemma kdeBoundedInterpConst_def (p : ℕ) (s L M : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (r M_ρ : ℝ) (K : EuclideanSpace ℝ (Fin p) → ℝ) :
    kdeBoundedInterpConst p s L M q r M_ρ K =
      M * (∫ u, K u ^ 2) +
        2 * (kernelGradLpNorm q r K * M_ρ ^ (1 - 1 / r)) ^ 2 +
        2 * (L * ∫ u, |K u| * ‖u‖ ^ s) ^ 2 := by rfl

lemma kdeBoundedInterpConst_nonneg {p : ℕ} {s L M : ℝ} (hM : 0 ≤ M)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (r M_ρ : ℝ) (K : EuclideanSpace ℝ (Fin p) → ℝ) :
    0 ≤ kdeBoundedInterpConst p s L M q r M_ρ K := by
  rw [kdeBoundedInterpConst_def]
  have h1 : 0 ≤ M * ∫ u, K u ^ 2 := mul_nonneg hM (integral_nonneg fun _ ↦ sq_nonneg _)
  positivity

/-- **Minimax rate KDE upper bound under bounded displacement-interpolant density (`1 < r`,
`arXiv:2511.18828`, Section 2.2 & Section 3.3).** -/
theorem kde_risk_le_of_bounded_interp {p n : ℕ} (hn : 1 ≤ n)
    {s L M : ℝ} (hs : 0 < s) (_hL : 0 < L)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {r ε M_ρ : ℝ} (hr : 1 < r) (hε : 0 ≤ ε)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (hfTilde : IsProbDensity fTilde)
    (hf_hol : IsHolderSmooth s L f) (hfTilde_bdd : ∀ x, fTilde x ≤ M)
    {T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hT_meas : Measurable T) (hT_map : (densityMeasure f).map T = densityMeasure fTilde)
    (hT_mom : Integrable (fun y ↦ ‖toLpVec q (T y - y)‖ ^ r * f y))
    (hT_cost : (∫ y, ‖toLpVec q (T y - y)‖ ^ r * f y) ^ (1 / r) ≤ ε)
    (hinterp : ∀ t ∈ Ioo (0 : ℝ) 1,
      (densityMeasure f).map (fun y ↦ (1 - t) • y + t • T y) ≤ ENNReal.ofReal M_ρ • volume)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK : IsOrderKernel (holderOrder s) K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s r ε) X x₀)
        f fTilde x₀ ≤
      kdeBoundedInterpConst p s L M q r M_ρ K * minimaxRate p n s r ε := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  set hStar : ℝ := optimalBandwidth p n s r ε
  have hhStar : 0 < hStar := optimalBandwidth_pos hn s r ε
  have hM_ρ_nonneg : 0 ≤ M_ρ := by
    by_contra hlt
    push Not at hlt
    have : IsProbabilityMeasure (densityMeasure f) := isProbabilityMeasure_densityMeasure hf
    have hmap_prob : ((densityMeasure f).map
        (fun y ↦ (1 - (1 / 2 : ℝ)) • y + (1 / 2 : ℝ) • T y)) univ = 1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
    have hle := hinterp (1 / 2) ⟨by norm_num, by norm_num⟩ univ
    rw [hmap_prob, smul_apply, ENNReal.ofReal_of_nonpos hlt.le, smul_eq_mul, zero_mul] at hle
    exact one_ne_zero (le_antisymm hle zero_le_one)
  have hCc_nonneg : 0 ≤ kernelGradLpNorm q r K * M_ρ ^ (1 - 1 / r) :=
    mul_nonneg (kernelGradLpNorm_nonneg q r K) (Real.rpow_nonneg hM_ρ_nonneg _)
  have hcontam := abs_kernel_contamination_bias_le_of_bounded_interp hr hhStar hf hfTilde
    hT_meas hT_map hT_mom hinterp hK.1 hK.2.1 x₀
  have hbias : |(∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * fTilde y) -
      ∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * f y| ≤
      (kernelGradLpNorm q r K * M_ρ ^ (1 - 1 / r)) * ε * hStar ^ (-(1 + (p : ℝ) / r)) := by
    calc |(∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * fTilde y) -
          ∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * f y|
        ≤ kernelGradLpNorm q r K * M_ρ ^ (1 - 1 / r) *
            (∫ y, ‖toLpVec q (T y - y)‖ ^ r * f y) ^ (1 / r) * hStar ^ (-(1 + (p : ℝ) / r)) :=
          hcontam
      _ ≤ (kernelGradLpNorm q r K * M_ρ ^ (1 - 1 / r)) * ε * hStar ^ (-(1 + (p : ℝ) / r)) := by
          gcongr
  exact (kde_risk_le_of_contam_bias hn hs hr0 hε hfTilde hf_hol hfTilde_bdd hK x₀
    hbias).trans_eq (by rw [kdeBoundedInterpConst_def])

/-- Risk constant for the KDE under `r = 1` Wasserstein contamination. -/
noncomputable def kdeLipschitzConst (p : ℕ) (s L M : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (K : EuclideanSpace ℝ (Fin p) → ℝ) : ℝ :=
  M * (∫ u, K u ^ 2) + 2 * kernelGradLipschitzConst q K ^ 2 +
    2 * (L * ∫ u, |K u| * ‖u‖ ^ s) ^ 2

lemma kdeLipschitzConst_def (p : ℕ) (s L M : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (K : EuclideanSpace ℝ (Fin p) → ℝ) :
    kdeLipschitzConst p s L M q K =
      M * (∫ u, K u ^ 2) + 2 * kernelGradLipschitzConst q K ^ 2 +
        2 * (L * ∫ u, |K u| * ‖u‖ ^ s) ^ 2 := by rfl

lemma kdeLipschitzConst_nonneg {p : ℕ} {s L M : ℝ} (hM : 0 ≤ M)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (K : EuclideanSpace ℝ (Fin p) → ℝ) :
    0 ≤ kdeLipschitzConst p s L M q K := by
  rw [kdeLipschitzConst_def]
  have h1 : 0 ≤ M * ∫ u, K u ^ 2 := mul_nonneg hM (integral_nonneg fun _ ↦ sq_nonneg _)
  positivity

/-- **Unconditional `r = 1` KDE pointwise risk upper bound (`arXiv:2511.18828`, Section 2.2 &
Section 3.3).** Uses Kantorovich–Rubinstein duality
(`abs_kernel_contamination_bias_le_wassersteinOne`) with no transport-map hypothesis under
standard Lean axioms. -/
theorem kde_risk_le_of_wassersteinOne {p n : ℕ} (hn : 1 ≤ n)
    {s L M : ℝ} (hs : 0 < s) (_hL : 0 < L)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {ε : ℝ} (hε : 0 ≤ ε)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (hfTilde : IsProbDensity fTilde)
    (hf_hol : IsHolderSmooth s L f) (hfTilde_bdd : ∀ x, fTilde x ≤ M)
    (hW : TauCeti.wassersteinEDist 1 (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤
      ENNReal.ofReal ε)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK : IsOrderKernel (holderOrder s) K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 1 ε) X x₀)
        f fTilde x₀ ≤
      kdeLipschitzConst p s L M q K * minimaxRate p n s 1 ε := by
  set hStar : ℝ := optimalBandwidth p n s 1 ε
  have hhStar : 0 < hStar := optimalBandwidth_pos hn s 1 ε
  have hbias := abs_kernel_contamination_bias_le_wassersteinOne hhStar hε hf hfTilde hW
    hK.1 hK.2.1 x₀
  rw [show -(1 + (p : ℝ)) = -(1 + (p : ℝ) / 1) by ring] at hbias
  exact (kde_risk_le_of_contam_bias hn hs zero_lt_one hε hfTilde hf_hol hfTilde_bdd hK x₀
    hbias).trans_eq (by rw [kdeLipschitzConst_def])

/-- **Unconditional `(q, r) = (2, 2)` KDE pointwise risk upper bound (`arXiv:2511.18828`,
Section 2.2 & Section 3.3).** Combines `isHolderSmooth_density_le_holderDensityBound` and
`exists_brenier_transport_bounded_interp_density` with `kde_risk_le_of_bounded_interp` under
standard Lean axioms. -/
theorem kde_risk_le_euclidean_quadratic {p n : ℕ} (hn : 1 ≤ n)
    {s L M ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hε : 0 ≤ ε)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hcontam : IsWassersteinContaminated s L M 2 2 ε f fTilde)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK : IsOrderKernel (holderOrder s) K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 2 ε) X x₀)
        f fTilde x₀ ≤
      kdeBoundedInterpConst p s L M 2 2 (max (holderDensityBound p s L) M) K *
        minimaxRate p n s 2 ε := by
  obtain ⟨_, _, hf, hfTilde, hf_hol, hfTilde_bdd, hW⟩ := hcontam
  have hf_bdd : ∀ x, f x ≤ holderDensityBound p s L :=
    fun x ↦ isHolderSmooth_density_le_holderDensityBound hf hf_hol x
  have hlp2 : ∀ g : EuclideanSpace ℝ (Fin p) → ℝ, lpDensityMeasure 2 g = densityMeasure g := by
    intro g
    rw [lpDensityMeasure_def]
    exact Measure.map_id
  have hW' : TauCeti.wassersteinEDist 2 (densityMeasure f) (densityMeasure fTilde) ≤
      ENNReal.ofReal ε := by
    rw [hlp2 f, hlp2 fTilde, ENNReal.ofReal_ofNat] at hW
    exact hW
  have hfin : TauCeti.wassersteinEDist 2 (densityMeasure f) (densityMeasure fTilde) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW'
  obtain ⟨T, hT_meas, hT_map, hT_int, hT_cost, hinterp⟩ :=
    exists_brenier_transport_bounded_interp_density hf hfTilde hf_bdd hfTilde_bdd hfin
  have hW_toReal :
      (TauCeti.wassersteinEDist 2 (densityMeasure f) (densityMeasure fTilde)).toReal ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hW').trans_eq (ENNReal.toReal_ofReal hε)
  have hT_cost2 : (∫ y, ‖toLpVec 2 (T y - y)‖ ^ (2 : ℝ) * f y) ^ (1 / (2 : ℝ)) ≤ ε := by
    have hnorm2 : ∀ y, ‖toLpVec 2 (T y - y)‖ ^ (2 : ℝ) = ‖T y - y‖ ^ 2 := fun y ↦ by
      rw [Real.rpow_two]; rfl
    simp_rw [hnorm2]
    exact hT_cost.trans hW_toReal
  have hT_mom2 : Integrable (fun y ↦ ‖toLpVec 2 (T y - y)‖ ^ (2 : ℝ) * f y) := by
    have hnorm2 : (fun y ↦ ‖toLpVec 2 (T y - y)‖ ^ (2 : ℝ) * f y) =
        fun y ↦ ‖T y - y‖ ^ 2 * f y := by
      ext y; rw [Real.rpow_two]; rfl
    rwa [hnorm2]
  exact kde_risk_le_of_bounded_interp hn hs hL one_lt_two hε hf hfTilde hf_hol hfTilde_bdd
    hT_meas hT_map hT_mom2 hT_cost2 hinterp hK x₀

/-- Risk constant for the KDE under general `W_{q,r}` power-cost contamination (`1 < r`). -/
noncomputable def kdePowerCostConst (p : ℕ) (s L M : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (r : ℝ) (K : EuclideanSpace ℝ (Fin p) → ℝ) : ℝ :=
  M * (∫ u, K u ^ 2) +
    2 * (kernelGradLpNorm q r K * (max (holderDensityBound p s L) M) ^ (1 - 1 / r) *
      (max (p : ℝ) 1 * Real.sqrt p)) ^ 2 +
    2 * (L * ∫ u, |K u| * ‖u‖ ^ s) ^ 2

lemma kdePowerCostConst_def (p : ℕ) (s L M : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (r : ℝ) (K : EuclideanSpace ℝ (Fin p) → ℝ) :
    kdePowerCostConst p s L M q r K =
      M * (∫ u, K u ^ 2) +
        2 * (kernelGradLpNorm q r K * (max (holderDensityBound p s L) M) ^ (1 - 1 / r) *
          (max (p : ℝ) 1 * Real.sqrt p)) ^ 2 +
        2 * (L * ∫ u, |K u| * ‖u‖ ^ s) ^ 2 := by rfl

lemma kdePowerCostConst_nonneg {p : ℕ} {s L M : ℝ} (hM : 0 ≤ M)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (r : ℝ) (K : EuclideanSpace ℝ (Fin p) → ℝ) :
    0 ≤ kdePowerCostConst p s L M q r K := by
  rw [kdePowerCostConst_def]
  have h1 : 0 ≤ M * ∫ u, K u ^ 2 := mul_nonneg hM (integral_nonneg fun _ ↦ sq_nonneg _)
  positivity

/-- Risk constant for the KDE under general `W_{q,r}` contamination (`1 ≤ r`). -/
noncomputable def kdeGeneralLpConst (p : ℕ) (s L M : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (r : ℝ) (K : EuclideanSpace ℝ (Fin p) → ℝ) : ℝ :=
  if r = 1 then kdeLipschitzConst p s L M q K else kdePowerCostConst p s L M q r K

lemma kdeGeneralLpConst_def (p : ℕ) (s L M : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (r : ℝ) (K : EuclideanSpace ℝ (Fin p) → ℝ) :
    kdeGeneralLpConst p s L M q r K =
      if r = 1 then kdeLipschitzConst p s L M q K else kdePowerCostConst p s L M q r K := by rfl

@[simp] lemma kdeGeneralLpConst_one (p : ℕ) (s L M : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (K : EuclideanSpace ℝ (Fin p) → ℝ) :
    kdeGeneralLpConst p s L M q 1 K = kdeLipschitzConst p s L M q K :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

lemma kdeGeneralLpConst_of_one_lt {p : ℕ} {s L M : ℝ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {r : ℝ} (hr : 1 < r) (K : EuclideanSpace ℝ (Fin p) → ℝ) :
    kdeGeneralLpConst p s L M q r K = kdePowerCostConst p s L M q r K :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne'

lemma kdeGeneralLpConst_nonneg {p : ℕ} {s L M : ℝ} (hM : 0 ≤ M)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (r : ℝ) (K : EuclideanSpace ℝ (Fin p) → ℝ) :
    0 ≤ kdeGeneralLpConst p s L M q r K := by
  rw [kdeGeneralLpConst_def]
  split_ifs
  · exact kdeLipschitzConst_nonneg hM q K
  · exact kdePowerCostConst_nonneg hM q r K

private lemma kde_risk_le_powerCost {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L M : ℝ} (hs : 0 < s) (hL : 0 < L)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {r ε : ℝ} (hr : 1 < r) (hε : 0 ≤ ε)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hcontam : IsWassersteinContaminated s L M q r ε f fTilde)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK : IsOrderKernel (holderOrder s) K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s r ε) X x₀)
        f fTilde x₀ ≤
      kdePowerCostConst p s L M q r K * minimaxRate p n s r ε := by
  obtain ⟨_, _, hf, hfTilde, hf_hol, hfTilde_bdd, hW⟩ := hcontam
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hf_bdd : ∀ x, f x ≤ holderDensityBound p s L :=
    fun x ↦ isHolderSmooth_density_le_holderDensityBound hf hf_hol x
  obtain ⟨T, hT_meas, hT_map, hT_int, hT_cost, hinterp⟩ :=
    exists_powerCost_transport_bounded_interp_density hp q hr hε hf hfTilde hf_bdd hfTilde_bdd hW
  set c_q : ℝ := max (p : ℝ) 1
  have hc_q_nonneg : 0 ≤ c_q := by positivity
  have hT_mom : Integrable (fun y ↦ ‖toLpVec q (T y - y)‖ ^ r * f y) := by
    have hmeas : AEStronglyMeasurable (fun y ↦ ‖toLpVec q (T y - y)‖ ^ r * f y) volume :=
      (((measurable_toLpVec q p).comp
        (hT_meas.sub measurable_id)).norm.pow_const r).aestronglyMeasurable.mul
        hf.2.1.aestronglyMeasurable
    refine (hT_int.const_mul (c_q ^ r)).mono' hmeas (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (hf.1 y)]
    have hnorm_pow : ‖toLpVec q (T y - y)‖ ^ r ≤ c_q ^ r * ‖T y - y‖ ^ r := by
      rw [← Real.mul_rpow hc_q_nonneg (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_toLpVec_le_max_one_mul_norm q (T y - y))
        hr0.le
    exact (mul_le_mul_of_nonneg_right hnorm_pow (hf.1 y)).trans_eq (by ring)
  have hT_cost_q : (∫ y, ‖toLpVec q (T y - y)‖ ^ r * f y) ^ (1 / r) ≤
      (c_q * Real.sqrt p) * ε := by
    have hint_nonneg : 0 ≤ ∫ y, ‖toLpVec q (T y - y)‖ ^ r * f y :=
      integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.1 y)
    have hint_euc_nonneg : 0 ≤ ∫ y, ‖T y - y‖ ^ r * f y :=
      integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.1 y)
    have hint_le : ∫ y, ‖toLpVec q (T y - y)‖ ^ r * f y ≤
        c_q ^ r * ∫ y, ‖T y - y‖ ^ r * f y := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg
        (ae_of_all _ fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.1 y))
        (hT_int.const_mul _) (ae_of_all _ fun y ↦ ?_)
      have hnorm_pow : ‖toLpVec q (T y - y)‖ ^ r ≤ c_q ^ r * ‖T y - y‖ ^ r := by
        rw [← Real.mul_rpow hc_q_nonneg (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_toLpVec_le_max_one_mul_norm q (T y - y))
          hr0.le
      exact (mul_le_mul_of_nonneg_right hnorm_pow (hf.1 y)).trans_eq (by ring)
    calc (∫ y, ‖toLpVec q (T y - y)‖ ^ r * f y) ^ (1 / r)
        ≤ (c_q ^ r * ∫ y, ‖T y - y‖ ^ r * f y) ^ (1 / r) :=
          Real.rpow_le_rpow hint_nonneg hint_le (one_div_nonneg.2 hr0.le)
      _ = (c_q ^ r) ^ (1 / r) * (∫ y, ‖T y - y‖ ^ r * f y) ^ (1 / r) :=
          Real.mul_rpow (Real.rpow_nonneg hc_q_nonneg _) hint_euc_nonneg
      _ = c_q * (∫ y, ‖T y - y‖ ^ r * f y) ^ (1 / r) := by
          rw [← Real.rpow_mul hc_q_nonneg, mul_one_div_cancel hr0.ne', Real.rpow_one]
      _ ≤ c_q * (Real.sqrt p * ε) :=
          mul_le_mul_of_nonneg_left hT_cost hc_q_nonneg
      _ = (c_q * Real.sqrt p) * ε := by ring
  set hStar : ℝ := optimalBandwidth p n s r ε
  have hhStar : 0 < hStar := optimalBandwidth_pos hn s r ε
  have hM_max_nonneg : 0 ≤ max (holderDensityBound p s L) M :=
    (holderDensityBound_pos p hs hL).le.trans (le_max_left _ _)
  have hK_nonneg : 0 ≤ kernelGradLpNorm q r K * (max (holderDensityBound p s L) M) ^ (1 - 1 / r) :=
    mul_nonneg (kernelGradLpNorm_nonneg q r K) (Real.rpow_nonneg hM_max_nonneg _)
  set C_c : ℝ := kernelGradLpNorm q r K * (max (holderDensityBound p s L) M) ^ (1 - 1 / r) *
    (c_q * Real.sqrt p)
  have hcontam := abs_kernel_contamination_bias_le_of_bounded_interp hr hhStar hf hfTilde
    hT_meas hT_map hT_mom hinterp hK.1 hK.2.1 x₀
  have hbias : |(∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * fTilde y) -
      ∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * f y| ≤
      C_c * ε * hStar ^ (-(1 + (p : ℝ) / r)) := by
    calc |(∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * fTilde y) -
          ∫ y, hStar ^ (-(p : ℝ)) * K (hStar⁻¹ • (x₀ - y)) * f y|
        ≤ kernelGradLpNorm q r K * (max (holderDensityBound p s L) M) ^ (1 - 1 / r) *
            (∫ y, ‖toLpVec q (T y - y)‖ ^ r * f y) ^ (1 / r) * hStar ^ (-(1 + (p : ℝ) / r)) :=
          hcontam
      _ ≤ kernelGradLpNorm q r K * (max (holderDensityBound p s L) M) ^ (1 - 1 / r) *
            ((c_q * Real.sqrt p) * ε) * hStar ^ (-(1 + (p : ℝ) / r)) := by
          gcongr
      _ = C_c * ε * hStar ^ (-(1 + (p : ℝ) / r)) := by
          dsimp only [C_c]; ring
  exact (kde_risk_le_of_contam_bias hn hs hr0 hε hfTilde hf_hol hfTilde_bdd hK x₀
    hbias).trans_eq (by rw [kdePowerCostConst_def])

/-- **Unconditional general `ℓ_q^r` KDE pointwise risk upper bound (`arXiv:2511.18828`,
Section 2.2 & Section 3.3).** Covers all `1 ≤ p`, `q ∈ [1, ∞]`, `1 ≤ r`, and `0 ≤ ε`. -/
theorem kde_risk_le_general_lp {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L M : ℝ} (hs : 0 < s) (hL : 0 < L)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 ≤ ε)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hcontam : IsWassersteinContaminated s L M q r ε f fTilde)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK : IsOrderKernel (holderOrder s) K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s r ε) X x₀)
        f fTilde x₀ ≤
      kdeGeneralLpConst p s L M q r K * minimaxRate p n s r ε := by
  rcases eq_or_lt_of_le hr with rfl | hr1
  · obtain ⟨_, _, hf, hfTilde, hf_hol, hfTilde_bdd, hW⟩ := hcontam
    have hW1 : TauCeti.wassersteinEDist 1 (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤
        ENNReal.ofReal ε := by
      simpa only [ENNReal.ofReal_one] using hW
    rw [kdeGeneralLpConst_one]
    exact kde_risk_le_of_wassersteinOne hn hs hL hε hf hfTilde hf_hol hfTilde_bdd hW1 hK x₀
  · rw [kdeGeneralLpConst_of_one_lt q hr1 K]
    exact kde_risk_le_powerCost hp hn hs hL hr1 hε hcontam hK x₀

/-- **Unconditional classical (`ε = 0`) KDE pointwise risk upper bound (`arXiv:2511.18828`,
Section 2.2).** Reduces `W_{q,r} ≤ 0` to `W_{q,1} ≤ 0` via `TauCeti.wassersteinEDist_mono_exponent`
and applies `kde_risk_le_of_wassersteinOne` under standard Lean axioms. -/
theorem kde_risk_le_classical {p n : ℕ} (hn : 1 ≤ n)
    {s L M : ℝ} (hs : 0 < s) (hL : 0 < L)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {r : ℝ} (hr : 1 ≤ r)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hcontam : IsWassersteinContaminated s L M q r 0 f fTilde)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK : IsOrderKernel (holderOrder s) K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    pointwiseSquaredRisk
        (fun X ↦ kdeEstimator p n K ((n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))) X x₀)
        f fTilde x₀ ≤
      kdeLipschitzConst p s L M q K * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) := by
  obtain ⟨_, _, hf, hfTilde, hf_hol, hfTilde_bdd, hW⟩ := hcontam
  have : IsProbabilityMeasure (lpDensityMeasure q f) := isProbabilityMeasure_lpDensityMeasure q hf
  have h1r : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hW1 : TauCeti.wassersteinEDist 1 (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤
      ENNReal.ofReal 0 :=
    (TauCeti.wassersteinEDist_mono_exponent h1r
      (lpDensityMeasure q f) (lpDensityMeasure q fTilde)).trans hW
  obtain ⟨hh0, hrate0⟩ := minimaxRate_eq_classical_of_le hn hs zero_lt_one le_rfl
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hbase := kde_risk_le_of_wassersteinOne hn hs hL le_rfl hf hfTilde hf_hol hfTilde_bdd
    hW1 hK x₀
  rwa [hh0, hrate0] at hbase

/-- **Unconditional classical (`ε = 0`) `eminimaxRisk` upper bound (`arXiv:2511.18828`).** -/
theorem eminimaxRisk_le_classical (p : ℕ) {s L M r : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hr : 1 ≤ r) {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n →
        eminimaxRisk p n s L M q r 0 x₀ ≤
          ENNReal.ofReal (C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ))))) ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r 0 f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K ((n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))) X x₀)
              f fTilde x₀ ≤
            C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) := by
  obtain ⟨K, hK⟩ := exists_isOrderKernel p (holderOrder s)
  set C : ℝ := max (kdeLipschitzConst p s L M q K) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_ge : kdeLipschitzConst p s L M q K ≤ C := le_max_left _ _
  refine ⟨C, hC_pos, K, hK, fun n hn ↦ ?_⟩
  set h₀ : ℝ := (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))
  set rate₀ : ℝ := (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ))))
  have hrate₀_nonneg : 0 ≤ rate₀ := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hpt : ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
      IsWassersteinContaminated s L M q r 0 f fTilde →
      pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K h₀ X x₀) f fTilde x₀ ≤ C * rate₀ :=
    fun f fTilde hcontam ↦
      (kde_risk_le_classical hn hs hL hr hcontam hK x₀).trans
        (mul_le_mul_of_nonneg_right hC_ge hrate₀_nonneg)
  refine ⟨?_, hpt⟩
  refine eminimaxRisk_le_of_estimator (fHat := fun X ↦ kdeEstimator p n K h₀ X x₀)
    (measurable_kdeEstimator p n hK.1.continuous.measurable h₀ x₀)
    (mul_nonneg hC_pos.le hrate₀_nonneg) ?_
  rintro ⟨⟨f, fTilde⟩, hcontam⟩
  exact ⟨integrable_sq_kdeEstimator_sub hcontam.2.2.2.1 hK.1 hK.2.1 x₀, hpt f fTilde hcontam⟩

/-- **Unconditional classical (`ε = 0`) `minimaxRisk` upper bound (`arXiv:2511.18828`).** -/
theorem minimaxRisk_le_classical (p : ℕ) {s L M r : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hr : 1 ≤ r) {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n →
        minimaxRisk p n s L M q r 0 x₀ ≤
          C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r 0 f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K ((n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))) X x₀)
              f fTilde x₀ ≤
            C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) := by
  obtain ⟨C, hC, K, hK, hbound⟩ := eminimaxRisk_le_classical p (M := M) (q := q) hs hL hr x₀
  refine ⟨C, hC, K, hK, fun n hn ↦ ⟨?_, (hbound n hn).2⟩⟩
  rw [minimaxRisk_def,
    ← ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound n hn).1

private lemma eminimaxRisk_le_of_kde_bound {p : ℕ} {s L M : ℝ}
    {q : ℝ≥0∞} {r : ℝ} (x₀ : EuclideanSpace ℝ (Fin p))
    (h : ℕ → ℝ → ℝ) (rate : ℕ → ℝ → ℝ)
    (hrate_nonneg : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε → 0 ≤ rate n ε)
    (C₀ : (EuclideanSpace ℝ (Fin p) → ℝ) → ℝ)
    (hkde : ∀ (K : EuclideanSpace ℝ (Fin p) → ℝ), IsOrderKernel (holderOrder s) K →
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r ε f fTilde →
          pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K (h n ε) X x₀) f fTilde x₀ ≤
            C₀ K * rate n ε) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        eminimaxRisk p n s L M q r ε x₀ ≤ ENNReal.ofReal (C * rate n ε) ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r ε f fTilde →
          pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K (h n ε) X x₀) f fTilde x₀ ≤
            C * rate n ε := by
  obtain ⟨K, hK⟩ := exists_isOrderKernel p (holderOrder s)
  set C : ℝ := max (C₀ K) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_ge : C₀ K ≤ C := le_max_left _ _
  refine ⟨C, hC_pos, K, hK, fun n hn ε hε ↦ ?_⟩
  have hr_nn : 0 ≤ rate n ε := hrate_nonneg n hn ε hε
  have hpt : ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
      IsWassersteinContaminated s L M q r ε f fTilde →
      pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K (h n ε) X x₀) f fTilde x₀ ≤
        C * rate n ε :=
    fun f fTilde hcontam ↦
      (hkde K hK n hn ε hε f fTilde hcontam).trans (mul_le_mul_of_nonneg_right hC_ge hr_nn)
  refine ⟨?_, hpt⟩
  refine eminimaxRisk_le_of_estimator (fHat := fun X ↦ kdeEstimator p n K (h n ε) X x₀)
    (measurable_kdeEstimator p n hK.1.continuous.measurable (h n ε) x₀)
    (mul_nonneg hC_pos.le hr_nn) ?_
  rintro ⟨⟨f, fTilde⟩, hcontam⟩
  exact ⟨integrable_sq_kdeEstimator_sub hcontam.2.2.2.1 hK.1 hK.2.1 x₀, hpt f fTilde hcontam⟩

private lemma minimaxRisk_le_of_kde_bound {p : ℕ} {s L M : ℝ}
    {q : ℝ≥0∞} {r : ℝ} (x₀ : EuclideanSpace ℝ (Fin p))
    (h : ℕ → ℝ → ℝ) (rate : ℕ → ℝ → ℝ)
    (hrate_nonneg : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε → 0 ≤ rate n ε)
    (C₀ : (EuclideanSpace ℝ (Fin p) → ℝ) → ℝ)
    (hkde : ∀ (K : EuclideanSpace ℝ (Fin p) → ℝ), IsOrderKernel (holderOrder s) K →
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r ε f fTilde →
          pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K (h n ε) X x₀) f fTilde x₀ ≤
            C₀ K * rate n ε) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        minimaxRisk p n s L M q r ε x₀ ≤ C * rate n ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r ε f fTilde →
          pointwiseSquaredRisk (fun X ↦ kdeEstimator p n K (h n ε) X x₀) f fTilde x₀ ≤
            C * rate n ε := by
  obtain ⟨C, hC, K, hK, hbound⟩ :=
    eminimaxRisk_le_of_kde_bound x₀ h rate hrate_nonneg C₀ hkde
  refine ⟨C, hC, K, hK, fun n hn ε hε ↦ ⟨?_, (hbound n hn ε hε).2⟩⟩
  rw [minimaxRisk_def,
    ← ENNReal.toReal_ofReal (mul_nonneg hC.le (hrate_nonneg n hn ε hε))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound n hn ε hε).1

/-- **Unconditional `r = 1` `eminimaxRisk` upper bound (`arXiv:2511.18828`).** -/
theorem eminimaxRisk_le_wassersteinOne (p : ℕ) {s L M : ℝ} (hs : 0 < s) (hL : 0 < L)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        eminimaxRisk p n s L M q 1 ε x₀ ≤ ENNReal.ofReal (C * minimaxRate p n s 1 ε) ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q 1 ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 1 ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s 1 ε := by
  refine eminimaxRisk_le_of_kde_bound x₀ (fun n ε ↦ optimalBandwidth p n s 1 ε)
    (fun n ε ↦ minimaxRate p n s 1 ε) (fun _ hn ε _ ↦ (minimaxRate_pos hn s 1 ε).le)
    (kdeLipschitzConst p s L M q) fun _ hK _ hn ε hε f fTilde hcontam ↦ ?_
  obtain ⟨_, _, hf, hfTilde, hf_hol, hfTilde_bdd, hW⟩ := hcontam
  have hW1 : TauCeti.wassersteinEDist 1 (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤
      ENNReal.ofReal ε := by
    simpa only [ENNReal.ofReal_one] using hW
  exact kde_risk_le_of_wassersteinOne hn hs hL hε hf hfTilde hf_hol hfTilde_bdd hW1 hK x₀

/-- **Unconditional `r = 1` `minimaxRisk` upper bound (`arXiv:2511.18828`).** -/
theorem minimaxRisk_le_wassersteinOne (p : ℕ) {s L M : ℝ} (hs : 0 < s) (hL : 0 < L)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        minimaxRisk p n s L M q 1 ε x₀ ≤ C * minimaxRate p n s 1 ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q 1 ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 1 ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s 1 ε := by
  refine minimaxRisk_le_of_kde_bound x₀ (fun n ε ↦ optimalBandwidth p n s 1 ε)
    (fun n ε ↦ minimaxRate p n s 1 ε) (fun _ hn ε _ ↦ (minimaxRate_pos hn s 1 ε).le)
    (kdeLipschitzConst p s L M q) fun _ hK _ hn ε hε f fTilde hcontam ↦ ?_
  obtain ⟨_, _, hf, hfTilde, hf_hol, hfTilde_bdd, hW⟩ := hcontam
  have hW1 : TauCeti.wassersteinEDist 1 (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤
      ENNReal.ofReal ε := by
    simpa only [ENNReal.ofReal_one] using hW
  exact kde_risk_le_of_wassersteinOne hn hs hL hε hf hfTilde hf_hol hfTilde_bdd hW1 hK x₀

/-- **Unconditional `(q, r) = (2, 2)` `eminimaxRisk` upper bound (`arXiv:2511.18828v3`,
Theorem 2.1).** Eliminates all auxiliary density, moment, and transport hypotheses under standard
Lean axioms. -/
theorem eminimaxRisk_le_euclidean_quadratic (p : ℕ) {s L M : ℝ} (hs : 0 < s) (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        eminimaxRisk p n s L M 2 2 ε x₀ ≤ ENNReal.ofReal (C * minimaxRate p n s 2 ε) ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M 2 2 ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 2 ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s 2 ε :=
  eminimaxRisk_le_of_kde_bound x₀ (fun n ε ↦ optimalBandwidth p n s 2 ε)
    (fun n ε ↦ minimaxRate p n s 2 ε) (fun _ hn ε _ ↦ (minimaxRate_pos hn s 2 ε).le)
    (kdeBoundedInterpConst p s L M 2 2 (max (holderDensityBound p s L) M))
    fun _ hK _ hn _ hε _ _ hcontam ↦
      kde_risk_le_euclidean_quadratic hn hs hL hε hcontam hK x₀

/-- **Unconditional `(q, r) = (2, 2)` `minimaxRisk` upper bound (`arXiv:2511.18828v3`,
Theorem 2.1).** Eliminates all auxiliary density, moment, and transport hypotheses under standard
Lean axioms. -/
theorem minimaxRisk_le_euclidean_quadratic (p : ℕ) {s L M : ℝ} (hs : 0 < s) (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        minimaxRisk p n s L M 2 2 ε x₀ ≤ C * minimaxRate p n s 2 ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M 2 2 ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 2 ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s 2 ε :=
  minimaxRisk_le_of_kde_bound x₀ (fun n ε ↦ optimalBandwidth p n s 2 ε)
    (fun n ε ↦ minimaxRate p n s 2 ε) (fun _ hn ε _ ↦ (minimaxRate_pos hn s 2 ε).le)
    (kdeBoundedInterpConst p s L M 2 2 (max (holderDensityBound p s L) M))
    fun _ hK _ hn _ hε _ _ hcontam ↦
      kde_risk_le_euclidean_quadratic hn hs hL hε hcontam hK x₀

/-- **Unconditional general `ℓ_q^r` `eminimaxRisk` upper bound (`arXiv:2511.18828v3`,
Theorem 2.1).** Covers all `1 ≤ p`, `q ∈ [1, ∞]`, and `1 ≤ r` without auxiliary density, moment, or
transport hypotheses. -/
theorem eminimaxRisk_le_general_lp {p : ℕ} (hp : 1 ≤ p) {s L M r : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        eminimaxRisk p n s L M q r ε x₀ ≤ ENNReal.ofReal (C * minimaxRate p n s r ε) ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s r ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s r ε :=
  eminimaxRisk_le_of_kde_bound x₀ (fun n ε ↦ optimalBandwidth p n s r ε)
    (fun n ε ↦ minimaxRate p n s r ε) (fun _ hn ε _ ↦ (minimaxRate_pos hn s r ε).le)
    (kdeGeneralLpConst p s L M q r) fun _ hK _ hn _ hε _ _ hcontam ↦
      kde_risk_le_general_lp hp hn hs hL hr hε hcontam hK x₀

/-- **Unconditional general `ℓ_q^r` `minimaxRisk` upper bound (`arXiv:2511.18828v3`, Theorem 2.1).**
Covers all `1 ≤ p`, `q ∈ [1, ∞]`, and `1 ≤ r` without auxiliary density, moment, or transport
hypotheses. -/
theorem minimaxRisk_le_general_lp {p : ℕ} (hp : 1 ≤ p) {s L M r : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        minimaxRisk p n s L M q r ε x₀ ≤ C * minimaxRate p n s r ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s r ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s r ε :=
  minimaxRisk_le_of_kde_bound x₀ (fun n ε ↦ optimalBandwidth p n s r ε)
    (fun n ε ↦ minimaxRate p n s r ε) (fun _ hn ε _ ↦ (minimaxRate_pos hn s r ε).le)
    (kdeGeneralLpConst p s L M q r) fun _ hK _ hn _ hε _ _ hcontam ↦
      kde_risk_le_general_lp hp hn hs hL hr hε hcontam hK x₀

private lemma isHolderWassersteinContaminated_to_bounded {p : ℕ} {s L s' L' : ℝ}
    {q : ℝ≥0∞} {r ε : ℝ} {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (h : IsHolderWassersteinContaminated s L s' L' q r ε f fTilde) :
    IsWassersteinContaminated s L (holderDensityBound p s' L') q r ε f fTilde :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun x ↦ isHolderSmooth_density_le_holderDensityBound h.2.2.2.1 h.2.2.2.2.2.1 x,
    h.2.2.2.2.2.2⟩

private lemma holderMinimaxRisk_le_minimaxRisk {p n : ℕ} {s L s' L' : ℝ}
    (hs : 0 < s) (hL : 0 < L) {q : ℝ≥0∞} {r ε : ℝ} (x₀ : EuclideanSpace ℝ (Fin p)) :
    holderMinimaxRisk p n s L s' L' q r ε x₀ ≤
      minimaxRisk p n s L (holderDensityBound p s' L') q r ε x₀ := by
  rw [holderMinimaxRisk_def, minimaxRisk_def]
  exact ENNReal.toReal_mono (eminimaxRisk_ne_top hs hL q r ε x₀)
    (holderEminimaxRisk_le_eminimaxRisk fun _ hf_dens hf_hol x ↦
      isHolderSmooth_density_le_holderDensityBound hf_dens hf_hol x)

/-- **Unconditional general `ℓ_q^r` `(s', L')`-Hölder `holderMinimaxRisk` upper bound
(`arXiv:2511.18828v3`, Theorem 2.1).** Reduces `(s', L')`-Hölder perturbations to bounded densities
via `isHolderSmooth_density_le_holderDensityBound`. -/
theorem holderMinimaxRisk_le_general_lp {p : ℕ} (hp : 1 ≤ p) {s L s' L' r : ℝ}
    (hs : 0 < s) (hL : 0 < L) (_hs' : 0 < s') (_hL' : 0 < L') (hr : 1 ≤ r)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        holderMinimaxRisk p n s L s' L' q r ε x₀ ≤ C * minimaxRate p n s r ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsHolderWassersteinContaminated s L s' L' q r ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s r ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s r ε := by
  obtain ⟨C, hC, K, hK, hbound⟩ :=
    minimaxRisk_le_general_lp hp (M := holderDensityBound p s' L') hs hL hr (q := q) x₀
  exact ⟨C, hC, K, hK, fun n hn ε hε ↦
    ⟨(holderMinimaxRisk_le_minimaxRisk hs hL x₀).trans (hbound n hn ε hε).1,
      fun f fTilde h ↦ (hbound n hn ε hε).2 f fTilde
        (isHolderWassersteinContaminated_to_bounded h)⟩⟩

/-- **Unconditional `(q, r) = (2, 2)` `(s', L')`-Hölder `holderMinimaxRisk` upper bound
(`arXiv:2511.18828v3`, Theorem 2.1).** Holds under standard Lean axioms via
`minimaxRisk_le_euclidean_quadratic`. -/
theorem holderMinimaxRisk_le_euclidean_quadratic (p : ℕ) {s L s' L' : ℝ}
    (hs : 0 < s) (hL : 0 < L) (_hs' : 0 < s') (_hL' : 0 < L')
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        holderMinimaxRisk p n s L s' L' 2 2 ε x₀ ≤ C * minimaxRate p n s 2 ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsHolderWassersteinContaminated s L s' L' 2 2 ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 2 ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s 2 ε := by
  obtain ⟨C, hC, K, hK, hbound⟩ :=
    minimaxRisk_le_euclidean_quadratic p (M := holderDensityBound p s' L') hs hL x₀
  exact ⟨C, hC, K, hK, fun n hn ε hε ↦
    ⟨(holderMinimaxRisk_le_minimaxRisk hs hL x₀).trans (hbound n hn ε hε).1,
      fun f fTilde h ↦ (hbound n hn ε hε).2 f fTilde
        (isHolderWassersteinContaminated_to_bounded h)⟩⟩

/-- **Unconditional `r = 1` `(s', L')`-Hölder `holderMinimaxRisk` upper bound
(`arXiv:2511.18828`).** Holds under standard Lean axioms via `minimaxRisk_le_wassersteinOne`. -/
theorem holderMinimaxRisk_le_wassersteinOne (p : ℕ) {s L s' L' : ℝ}
    (hs : 0 < s) (hL : 0 < L) (_hs' : 0 < s') (_hL' : 0 < L')
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        holderMinimaxRisk p n s L s' L' q 1 ε x₀ ≤ C * minimaxRate p n s 1 ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsHolderWassersteinContaminated s L s' L' q 1 ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 1 ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s 1 ε := by
  obtain ⟨C, hC, K, hK, hbound⟩ :=
    minimaxRisk_le_wassersteinOne p (M := holderDensityBound p s' L') hs hL (q := q) x₀
  exact ⟨C, hC, K, hK, fun n hn ε hε ↦
    ⟨(holderMinimaxRisk_le_minimaxRisk hs hL x₀).trans (hbound n hn ε hε).1,
      fun f fTilde h ↦ (hbound n hn ε hε).2 f fTilde
        (isHolderWassersteinContaminated_to_bounded h)⟩⟩

/-- **Unconditional classical (`ε = 0`) `(s', L')`-Hölder `holderMinimaxRisk` upper bound
(`arXiv:2511.18828`).** Holds under standard Lean axioms via `minimaxRisk_le_classical`. -/
theorem holderMinimaxRisk_le_classical (p : ℕ) {s L s' L' r : ℝ}
    (hs : 0 < s) (hL : 0 < L) (_hs' : 0 < s') (_hL' : 0 < L')
    (hr : 1 ≤ r) {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n →
        holderMinimaxRisk p n s L s' L' q r 0 x₀ ≤
          C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsHolderWassersteinContaminated s L s' L' q r 0 f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K ((n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))) X x₀)
              f fTilde x₀ ≤
            C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) := by
  obtain ⟨C, hC, K, hK, hbound⟩ :=
    minimaxRisk_le_classical p (M := holderDensityBound p s' L') hs hL hr (q := q) x₀
  exact ⟨C, hC, K, hK, fun n hn ↦
    ⟨(holderMinimaxRisk_le_minimaxRisk hs hL x₀).trans (hbound n hn).1,
      fun f fTilde h ↦ (hbound n hn).2 f fTilde
        (isHolderWassersteinContaminated_to_bounded h)⟩⟩

end MinimaxUpperBounds

end Papers.arxiv_2511_18828
